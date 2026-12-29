module

public import RapidDecay.CompactType

/-!
# Consequences of the Hadamard factorization for exponential type

Let `F` be an entire function of exponential type with `F(-conj k) = conj F(k)` whose zeros satisfy
the Blaschke condition. We find `log |F(-k)| - log |F(k)|` and `log |F(iy)|` in terms of the zeros.
The same real number `κ` appears in both formulas.
-/

@[expose] public section

noncomputable section

open Filter Topology Complex Set
open scoped ComplexConjugate

namespace RapidDecay

variable {F : ℂ → ℂ} {S : ℂ → ℕ}

theorem hasSum_log_of_hasProd {ι : Type*} {f : ι → ℂ} {a : ℂ} (h : HasProd f a) (ha : a ≠ 0)
    (hf : ∀ i, f i ≠ 0) : HasSum (fun i => Real.log ‖f i‖) (Real.log ‖a‖) := by
  have h1 : Tendsto (fun s : Finset ι => Real.log ‖∏ i ∈ s, f i‖) atTop (𝓝 (Real.log ‖a‖)) :=
    (Tendsto.norm h).log (norm_ne_zero_iff.2 ha)
  refine h1.congr fun s => ?_
  rw [norm_prod, Real.log_prod fun i _ => norm_ne_zero_iff.2 (hf i)]

theorem norm_genFac_one (z k : ℂ) :
    Real.log ‖genFac 1 1 S z k‖ = S z * (Real.log ‖(1 - k / z) * cexp (k / z)‖) := by
  rw [genFac, norm_pow, Real.log_pow]; simp [primE]

/-- The logarithm of the product. -/
theorem hasSum_log_factor (hF : ∀ z, z ≠ 0 → S z = (analyticOrderAt F z).toNat) (h0 : S 0 = 0)
    (dF : Differentiable ℂ F) (ord : ∀ z, analyticOrderAt F z ≠ ⊤) (hg : ExpGrowth F 1) :
    ∃ (m : ℕ) (a b : ℂ), m = (analyticOrderAt F 0).toNat ∧ ∀ k, F k ≠ 0 →
      HasSum (fun z : ℂ => (S z : ℝ) * (Real.log ‖1 - k / z‖ + (k / z).re))
        (Real.log ‖F k‖ - m * Real.log ‖k‖ - (a + b * k).re) := by
  obtain ⟨P, hP, h⟩ := hadamard dF ord zero_le_one hg h0 hF
  have hD : DiscGrowth S 1 := discGrowth_of_expGrowth dF ord zero_le_one hg h0 fun z hz => (hF z hz).le
  simp only [Nat.floor_one] at hP h
  have hs : GenSum 1 1 S := hD.genSum zero_le_one (by norm_num)
  refine ⟨_, P.coeff 0, P.coeff 1, rfl, fun k hk => ?_⟩
  set m := (analyticOrderAt F 0).toNat
  have hk' := hk
  rw [h k] at hk'
  have h1 := right_ne_zero_of_mul hk'
  have h2 := left_ne_zero_of_mul (left_ne_zero_of_mul hk')
  have hfac : ∀ z, genFac 1 1 S z k ≠ 0 := fun z h3 => by
    refine hk ?_
    rw [h k, hs.split {z} k, Finset.prod_singleton, h3]; ring
  have hz1 : ∀ z, S z ≠ 0 → 1 - k / z ≠ 0 := fun z hz h3 => hfac z (by
    simp [genFac, primE, h3, hz])
  have h4 := hasSum_log_of_hasProd (hs.multipliable k).hasProd h1 hfac
  have e : P.eval k = P.coeff 0 + P.coeff 1 * k := by
    rw [Polynomial.eq_X_add_C_of_natDegree_le_one hP]; simp; ring
  have h5 : Real.log ‖F k‖ - m * Real.log ‖k‖ - (P.coeff 0 + P.coeff 1 * k).re =
      Real.log ‖genProd 1 1 S k‖ := by
    have h6 := norm_ne_zero_iff.2 h1
    have h7 : ‖k‖ ^ m ≠ 0 := by rw [← norm_pow]; exact norm_ne_zero_iff.2 h2
    have h8 := norm_ne_zero_iff.2 (Complex.exp_ne_zero (P.eval k))
    rw [h k, norm_mul, norm_mul, norm_pow, Real.log_mul (mul_ne_zero h7 h8) h6, Real.log_mul h7 h8,
      Real.log_pow, Complex.norm_exp, Real.log_exp, e]
    ring
  rw [h5]
  refine h4.congr_fun fun z => ?_
  rw [norm_genFac_one]
  by_cases hz : S z = 0
  · simp [hz]
  rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 (hz1 z hz)) (norm_ne_zero_iff.2
    (Complex.exp_ne_zero _)), Complex.norm_exp, Real.log_exp]

/-- **The two formulas.** -/
theorem hadamard_axis (hF : ∀ z, z ≠ 0 → S z = (analyticOrderAt F z).toNat) (h0 : S 0 = 0)
    (dF : Differentiable ℂ F) (ord : ∀ z, analyticOrderAt F z ≠ ⊤) (hg : ExpGrowth F 1)
    (hsym : ∀ k, F (-conj k) = conj (F k))
    (hB : Summable fun z : ℂ => (S z : ℝ) * (|z.im| / ‖z‖ ^ 2)) :
    ∃ κ : ℝ, (∀ k, F k ≠ 0 → F (-k) ≠ 0 →
        HasSum (fun z : ℂ => (S z : ℝ) * (Real.log ‖1 - conj k / z‖ - Real.log ‖1 - k / z‖))
          (Real.log ‖F (-k)‖ - Real.log ‖F k‖ - 2 * κ * k.im)) ∧
      ∃ (m : ℕ) (c : ℝ), ∀ y : ℝ, 0 < y → F (y * I) ≠ 0 →
        HasSum (fun z : ℂ => (S z : ℝ) * Real.log (1 + y ^ 2 / ‖z‖ ^ 2 - 2 * y * z.im / ‖z‖ ^ 2))
          (2 * κ * y + 2 * Real.log ‖F (y * I)‖ - m * Real.log y - c) := by
  obtain ⟨m, a, b, -, h⟩ := hasSum_log_factor hF h0 dF ord hg
  have hB' : Summable fun z : ℂ => (S z : ℝ) * (-z.im / ‖z‖ ^ 2) := by
    refine Summable.of_norm_bounded hB fun z => le_of_eq ?_
    rw [norm_mul, norm_div, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (show (0 : ℝ) ≤ S z from Nat.cast_nonneg _), abs_of_nonneg (sq_nonneg ‖z‖)]
  set B := ∑' z : ℂ, (S z : ℝ) * (-z.im / ‖z‖ ^ 2)
  have hB0 : HasSum (fun z : ℂ => (S z : ℝ) * (-z.im / ‖z‖ ^ 2)) B := hB'.hasSum
  have hre : ∀ (t : ℝ) (z : ℂ), ((t : ℂ) * I / z).re = -(t * (-z.im / ‖z‖ ^ 2)) := fun t z => by
    rw [div_re, ← normSq_eq_norm_sq]; simp; ring
  refine ⟨b.im + B, fun k hk hk' => ?_, 2 * m, 2 * a.re, fun y hy hk => ?_⟩
  · have e1 : F (-k) = conj (F (conj k)) := by rw [← hsym]; simp
    have h1 : F (conj k) ≠ 0 := fun h2 => hk' (by rw [e1, h2, map_zero])
    have h2 := ((h _ h1).sub (h _ hk)).sub (hB0.mul_left (2 * k.im))
    have e2 : Real.log ‖F (-k)‖ - Real.log ‖F k‖ - 2 * (b.im + B) * k.im =
        Real.log ‖F (conj k)‖ - m * Real.log ‖conj k‖ - (a + b * conj k).re -
          (Real.log ‖F k‖ - m * Real.log ‖k‖ - (a + b * k).re) - 2 * k.im * B := by
      rw [e1, RCLike.norm_conj, RCLike.norm_conj]; simp; ring
    rw [e2]
    refine h2.congr_fun fun z => ?_
    have h3 : (conj k / z).re - (k / z).re = 2 * k.im * (-z.im / ‖z‖ ^ 2) := by
      have h4 := hre (-2 * k.im) z
      have h5 : ((-2 * k.im : ℝ) : ℂ) * I / z = conj k / z - k / z := by
        rw [← sub_div]; congr 1
        apply Complex.ext <;> simp; ring
      rw [h5, sub_re] at h4
      rw [h4]; ring
    linear_combination -(S z : ℝ) * h3
  · have h2 := ((h _ hk).mul_left 2).add (hB0.mul_left (2 * y))
    have hn : ‖(y : ℂ) * I‖ = y := by simp [abs_of_pos hy]
    have e2 : 2 * (b.im + B) * y + 2 * Real.log ‖F (y * I)‖ - (2 * m : ℕ) * Real.log y - 2 * a.re =
        2 * (Real.log ‖F (y * I)‖ - m * Real.log ‖(y : ℂ) * I‖ - (a + b * (y * I)).re) +
          2 * y * B := by
      rw [hn]; push_cast; simp; ring
    rw [e2]
    refine h2.congr_fun fun z => ?_
    by_cases hz : z = 0
    · simp [hz, h0]
    have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
    have h3 : 1 + y ^ 2 / ‖z‖ ^ 2 - 2 * y * z.im / ‖z‖ ^ 2 = ‖1 - (y : ℂ) * I / z‖ ^ 2 := by
      have h4 : 1 - (y : ℂ) * I / z = (z - y * I) / z := by field_simp
      have h5 : ‖z - y * I‖ ^ 2 = ‖z‖ ^ 2 + y ^ 2 - 2 * y * z.im := by
        rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]; simp; ring
      rw [h4, norm_div, div_pow, h5]; field_simp
    rw [h3, Real.log_pow, hre]; push_cast; ring

end RapidDecay
