module

public import RapidDecay.LocalMain

/-!
# The local form of `𝒰`: the polynomial part

The local form of `log |e^{Q(k²)} ∏ E_q(k²/λ²)|` in the discs with centers on the real line.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

variable {S : ℂ → ℕ} {σ A : ℝ} {q p : ℕ}

theorem neg_sub_real_norm (a : ℂ) (x : ℝ) : ‖-a - x‖ = ‖a - ((-x : ℝ) : ℂ)‖ := by
  rw [← norm_neg]; congr 1; push_cast; ring

theorem nearW_neg (x R : ℝ) (a : ℂ) : nearW x R (-a) = nearW (-x) R a := by
  rw [nearW, nearW, neg_sub_real_norm]

theorem farW_neg (p : ℕ) (x R : ℝ) (a : ℂ) : farW p x R (-a) = farW p (-x) R a := by
  rw [farW, farW, neg_sub_real_norm]

/-- The polynomials in `k²` are polynomials of degree less than `p` in the local variable. -/
theorem sq_poly_local (hq : 2 * q < p) (Q : Polynomial ℂ) (hQ : Q.natDegree ≤ q) (x R : ℝ) :
    ∃ P : Polynomial ℂ, P.natDegree < p ∧ ∀ z : ℂ, P.eval z = Q.eval ((x + R * z) ^ 2) := by
  refine ⟨Q.comp ((Polynomial.C (x : ℂ) + Polynomial.C (R : ℂ) * Polynomial.X) ^ 2), ?_, fun z => by
    simp⟩
  refine lt_of_le_of_lt (Polynomial.natDegree_comp_le) ?_
  have h1 : ((Polynomial.C (x : ℂ) + Polynomial.C (R : ℂ) * Polynomial.X) ^ 2).natDegree ≤ 2 := by
    refine (Polynomial.natDegree_pow_le).trans ?_
    have : (Polynomial.C (x : ℂ) + Polynomial.C (R : ℂ) * Polynomial.X).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
    omega
  calc _ ≤ q * 2 := Nat.mul_le_mul hQ h1
    _ < p := by omega

/-- One factor of the product, which has the two zeros `±a`. -/
theorem local_term (hq : 2 * q < p) {R : ℝ} (hR : 0 < R) (x : ℝ) {a : ℂ} (ha : a ≠ 0) :
    ∃ P : Polynomial ℂ, P.natDegree < p ∧ ∀ z : ℂ, ‖z‖ ≤ 1 →
      primE q (((x + R * z) / a) ^ 2) ≠ 0 →
      |Real.log ‖primE q (((x + R * z) / a) ^ 2)‖ - (P.eval z).re -
        (nearW x R a * Real.log ‖z - (a - x) / R‖ +
          nearW x R (-a) * Real.log ‖z - (-a - x) / R‖)| ≤ 2 * (farW p x R a + farW p x R (-a)) := by
  have hp : 0 < p := by omega
  obtain ⟨P₁, d₁, h₁⟩ := local_factor hp hR x ha
  obtain ⟨P₂, d₂, h₂⟩ := local_factor hp hR x (neg_ne_zero.2 ha)
  obtain ⟨P₃, d₃, h₃⟩ := sq_poly_local hq (∑ j ∈ Finset.Icc 1 q,
    Polynomial.monomial j ((a ^ 2)⁻¹ ^ j / j)) (Polynomial.natDegree_sum_le_of_forall_le _ _
      fun j hj => (Polynomial.natDegree_monomial_le _).trans (Finset.mem_Icc.1 hj).2) x R
  refine ⟨P₁ + P₂ + P₃, ?_, fun z hz hne => ?_⟩
  · exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt
      ((Polynomial.natDegree_add_le _ _).trans_lt (max_lt d₁ d₂)) d₃)
  · set k : ℂ := x + R * z
    have e1 : 1 - (k / a) ^ 2 = (1 - k / a) * (1 - k / -a) := by rw [div_neg]; ring
    have e2 : ∑ j ∈ Finset.Icc 1 q, ((k / a) ^ 2) ^ j / j = P₃.eval z := by
      rw [h₃, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.eval_monomial, div_pow, div_pow, inv_pow]; ring
    have hn : (1 - k / a) * (1 - k / -a) ≠ 0 := fun h0 => hne (by rw [primE, e1, h0, zero_mul])
    have n1 := left_ne_zero_of_mul hn
    have n2 := right_ne_zero_of_mul hn
    have b1 := h₁ z hz n1
    have b2 := h₂ z hz n2
    rw [primE, e1, e2, norm_mul, norm_mul, Real.log_mul (mul_ne_zero (norm_ne_zero_iff.2 n1)
      (norm_ne_zero_iff.2 n2)) (norm_ne_zero_iff.2 (Complex.exp_ne_zero _)),
      Real.log_mul (norm_ne_zero_iff.2 n1) (norm_ne_zero_iff.2 n2), Complex.norm_exp, Real.log_exp]
    simp only [Polynomial.eval_add, add_re]
    have := abs_le.1 b1
    have := abs_le.1 b2
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **The local form.** -/
theorem local_form (h : GenSum 2 q S) (h0 : S 0 = 0) (hq : 2 * q < p) (hσ : σ < p) (hσ0 : 0 ≤ σ)
    (hA : 0 ≤ A) (hN : DiscCount S σ A) (Q : Polynomial ℂ) (hQ : Q.natDegree ≤ q) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x R : ℝ, 1 ≤ R → ∃ (P : Polynomial ℂ) (ν : ℂ → ℝ), P.natDegree < p ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → ν z ≤ B * R ^ σ) ∧
      IntervalIntegrable (fun t : ℝ => ν t) volume (-1) 1 ∧
      ∫ t in (-1 : ℝ)..1, |ν t| ≤ B * R ^ σ ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 → genProd 2 q S (x + R * z) ≠ 0 →
        |Real.log ‖cexp (Q.eval ((x + R * z) ^ 2)) * genProd 2 q S (x + R * z)‖ -
          (P.eval z).re - ν z| ≤ B * R ^ σ := by
  obtain ⟨B₁, b1, H₁⟩ := hN.far hA hσ
  obtain ⟨B₂, b2, H₂⟩ := hN.nearLog_integral hA
  set D := A * 2 ^ σ
  have hD : 0 ≤ D := by positivity
  refine ⟨4 * D + 2 * B₂ + (4 * B₁ + 1), by positivity, fun x R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  have hRσ : 1 ≤ R ^ σ := Real.one_le_rpow hR hσ0
  have hp : 0 < p := by omega
  obtain ⟨F₀, hF₀⟩ := genProd_log_tail h (|x| + R)
  set F := F₀.filter fun a => S a ≠ 0
  have hFa : ∀ a ∈ F, a ≠ 0 := fun a ha h1 => (Finset.mem_filter.1 ha).2 (h1 ▸ h0)
  choose! T dT hT using fun a (ha : a ∈ F) => local_term hq hR0 x (hFa a ha)
  obtain ⟨P₁, d₁, h₁⟩ := local_sum (f := fun a z => ((T a).eval z).re) hp F (fun a => (S a : ℝ))
    fun a ha => ⟨T a, dT a ha, fun z => rfl⟩
  obtain ⟨P₂, d₂, h₂⟩ := sq_poly_local hq Q hQ x R
  set ν : ℂ → ℝ := fun z => nearLog S F x R z +
    ∑ a ∈ F, (S a : ℝ) * (nearW x R (-a) * Real.log ‖z - (-a - x) / R‖)
  -- the reflected sum is a sum of the same form
  have hrefl : ∀ z, ∑ a ∈ F, (S a : ℝ) * (nearW x R (-a) * Real.log ‖z - (-a - x) / R‖) =
      nearLog S F (-x) R (-z) := fun z => by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [nearW_neg]
    congr 3
    rw [← norm_neg]; congr 1; push_cast; ring
  have hν : ∀ z, ν z = nearLog S F x R z + nearLog S F (-x) R (-z) := fun z => by
    simp only [ν, hrefl]
  obtain ⟨i1, i2⟩ := H₂ x R hR F
  obtain ⟨i3, i4⟩ := H₂ (-x) R hR F
  have i5 : IntervalIntegrable (fun t : ℝ => nearLog S F (-x) R (-t)) volume (-1) 1 := by
    have := ((IntervalIntegrable.iff_comp_neg (f := fun t : ℝ => nearLog S F (-x) R t)).1 i3).symm
    simpa using this
  have i6 : ∫ t in (-1 : ℝ)..1, |nearLog S F (-x) R (-(t : ℂ))| =
      ∫ t in (-1 : ℝ)..1, |nearLog S F (-x) R t| := by
    have := intervalIntegral.integral_comp_neg (a := -1) (b := 1)
      (fun t : ℝ => |nearLog S F (-x) R t|)
    simpa using this
  refine ⟨P₁ + P₂, ν, (Polynomial.natDegree_add_le _ _).trans_lt (max_lt d₁ d₂), fun z hz => ?_, ?_,
    ?_, fun z hz hne => ?_⟩
  · have j1 := hN.nearLog_le x hR F hz
    have j2 := hN.nearLog_le (-x) hR F (z := -z) (by rwa [norm_neg])
    rw [hν]
    calc _ ≤ 4 * D * R ^ σ := by simp only [D]; linarith
      _ ≤ _ := by gcongr; linarith
  · simp only [hν]; exact i1.add i5
  · simp only [hν]
    calc _ ≤ ∫ t in (-1 : ℝ)..1, (|nearLog S F x R t| + |nearLog S F (-x) R (-(t : ℂ))|) :=
          intervalIntegral.integral_mono_on (by norm_num) (i1.add i5).abs (i1.abs.add i5.abs)
            fun t _ => abs_add_le _ _
      _ ≤ 2 * B₂ * R ^ σ := by
          rw [intervalIntegral.integral_add i1.abs i5.abs, i6]; linarith
      _ ≤ _ := by gcongr; linarith
  · set k : ℂ := x + R * z
    have hk : ‖k‖ ≤ |x| + R := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_of_nonneg hR0.le]
      gcongr; exact mul_le_of_le_one_right hR0.le hz
    have t1 := hF₀ k hk hne
    have e1 : ∑ a ∈ F₀, Real.log ‖genFac 2 q S a k‖ =
        ∑ a ∈ F, (S a : ℝ) * Real.log ‖primE q ((k / a) ^ 2)‖ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs with hs
      · rw [genFac, norm_pow, Real.log_pow]
      · rw [genFac_eq_one (not_not.1 hs) k]; simp
    have hfn : ∀ a ∈ F, primE q ((k / a) ^ 2) ≠ 0 := fun a ha h1 => hne (by
      rw [h.split {a}, Finset.prod_singleton, genFac, h1,
        zero_pow (Finset.mem_filter.1 ha).2, zero_mul])
    have t2 : |∑ a ∈ F, (S a : ℝ) * Real.log ‖primE q ((k / a) ^ 2)‖ - (P₁.eval z).re - ν z| ≤
        4 * B₁ * R ^ σ := by
      rw [← h₁]
      simp only [ν, nearLog, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ a ∈ F, (S a : ℝ) * (2 * (farW p x R a + farW p x R (-a))) := by
            refine Finset.sum_le_sum fun a ha => ?_
            rw [← mul_add, ← mul_sub, ← mul_sub, abs_mul, Nat.abs_cast]
            exact mul_le_mul_of_nonneg_left (hT a ha z hz (hfn a ha)) (Nat.cast_nonneg _)
        _ = 2 * (∑ a ∈ F, (S a : ℝ) * farW p x R a + ∑ a ∈ F, (S a : ℝ) * farW p (-x) R a) := by
            rw [← Finset.sum_add_distrib, Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ => by rw [farW_neg]; ring
        _ ≤ _ := by linarith [H₁ x R hR F, H₁ (-x) R hR F]
    rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 (Complex.exp_ne_zero _)) (norm_ne_zero_iff.2 hne),
      Complex.norm_exp, Real.log_exp, ← h₂, Polynomial.eval_add, add_re]
    rw [e1] at t1
    have t3 := abs_le.1 t1
    have t4 := abs_le.1 t2
    have t5 : 4 * B₁ * R ^ σ + 1 ≤ (4 * D + 2 * B₂ + (4 * B₁ + 1)) * R ^ σ := by
      have : 0 ≤ (4 * D + 2 * B₂) * R ^ σ := by positivity
      nlinarith
    exact abs_le.2 ⟨by linarith, by linarith⟩

end RapidDecay
