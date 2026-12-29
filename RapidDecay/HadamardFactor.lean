module

public import RapidDecay.CalU
public import RapidDecay.CountSum
public import RapidDecay.LogQuotient
public import RapidDecay.CanonicalProduct

/-!
# Hadamard factorization

An entire function of growth `exp(C(1+|k|)^σ)` is `k^m e^P` times the canonical product of genus `⌊σ⌋`
over its zeros, with a polynomial `P` of degree at most `⌊σ⌋`. For even functions the product is taken
in the variable `k²`, which gives the representation (8.1).
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open Filter Topology Complex Set

namespace RapidDecay

variable {S : ℂ → ℕ} {σ : ℝ}

theorem DiscGrowth.genSum (h : DiscGrowth S σ) (hσ : 0 ≤ σ) {d p : ℕ} (hp : σ < d * (p + 1)) :
    GenSum d p S :=
  (h.summable hσ hp).congr fun z => by
    rw [Real.rpow_neg (norm_nonneg _)]
    congr 2
    exact_mod_cast Real.rpow_natCast ‖z‖ (d * (p + 1))

/-- A function with the zeros of a canonical product is this product times `e^P`. -/
theorem hadamard_aux {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : ExpGrowth f σ) (hσ : 0 ≤ σ)
    (hS : DiscGrowth S σ) {d p : ℕ} (hd : d ≠ 0) (hp1 : d * p ≤ σ) (hp : σ < d * (p + 1)) (m : ℕ)
    (hord : ∀ z, analyticOrderAt f z = analyticOrderAt (fun k => k ^ m * genProd d p S k) z) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ ⌊σ⌋₊ ∧
      ∀ k, f k = k ^ m * cexp (P.eval k) * genProd d p S k := by
  have hs := hS.genSum hσ hp
  -- an exponent between `σ` and the next integer
  obtain ⟨b, hb1, hb2⟩ := exists_between (lt_min hp (Nat.lt_floor_add_one σ))
  have hb3 : b < d * (p + 1) := hb2.trans_le (min_le_left _ _)
  have hb4 : b < ⌊σ⌋₊ + 1 := hb2.trans_le (min_le_right _ _)
  have hb0 : 0 < b := by linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  obtain ⟨C₁, hC₁, h1⟩ := hs.norm_le (a := b / d) (by positivity)
    (by rw [le_div_iff₀ hd0]; linarith) (by rw [div_le_iff₀ hd0]; linarith)
    ((hS.summable hσ hb1).congr fun z => by rw [mul_div_cancel₀ _ hd0.ne'])
  rw [mul_div_cancel₀ _ hd0.ne'] at h1
  obtain ⟨C₂, hC₂, h2⟩ := hg.mono hb1.le
  set G : ℂ → ℂ := fun k => k ^ m * genProd d p S k with hG
  have dG : Differentiable ℂ G := (differentiable_id.pow m).mul hs.differentiable
  have hG0 : ∀ z, analyticOrderAt G z ≠ ⊤ := fun z hz => by
    have h3 : AnalyticOnNhd ℂ G univ := dG.differentiableOn.analyticOnNhd isOpen_univ
    have h4 := h3.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ z)
      (analyticOrderAt_eq_top.1 hz)
    -- the product is not zero near the origin
    have h5 : genProd d p S 0 ≠ 0 := by rw [genProd_zero hd]; exact one_ne_zero
    have h6 : ∀ᶠ k in 𝓝[≠] (0 : ℂ), k ^ m * genProd d p S k ≠ 0 := by
      filter_upwards [(hs.differentiable.continuous.continuousAt.eventually_ne h5).filter_mono
        nhdsWithin_le_nhds, self_mem_nhdsWithin] with k h7 h8
      exact mul_ne_zero (pow_ne_zero _ h8) h7
    obtain ⟨k, hk⟩ := h6.exists
    exact hk (h4 (mem_univ k))
  obtain ⟨g, dg, hg0, hfg⟩ := exists_quotient hf dG hG0 hord
  obtain ⟨φ, dφ, hφ⟩ := exists_entire_log dg hg0
  have hle : ∀ k : ℂ, 1 ≤ (1 + ‖k‖) ^ b := fun k =>
    Real.one_le_rpow (by linarith [norm_nonneg k]) hb0.le
  obtain ⟨P, hP, hPφ⟩ := log_quotient_poly_rpow hf dG dφ hG0 (fun k => by rw [hfg, hφ]) hb0.le
    (C := C₁ + C₂ + m * ⌈b⁻¹⌉₊ + m) (by positivity) (fun k => (h2 k).trans (Real.exp_le_exp.2 (by
      gcongr
      have : (0 : ℝ) ≤ m * ⌈b⁻¹⌉₊ + m := by positivity
      linarith))) fun k => by
      have h3 : 1 + ‖k‖ ≤ Real.exp (b⁻¹ * (1 + ‖k‖) ^ b) := by
        have h4 : 0 < 1 + ‖k‖ := by linarith [norm_nonneg k]
        rw [← Real.log_le_iff_le_exp h4]
        calc Real.log (1 + ‖k‖) = b⁻¹ * Real.log ((1 + ‖k‖) ^ b) := by
              rw [Real.log_rpow h4]; field_simp
          _ ≤ _ := by gcongr; linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h4 b)]
      rw [hG, norm_mul, norm_pow]
      calc _ ≤ Real.exp (b⁻¹ * (1 + ‖k‖) ^ b) ^ m * Real.exp (C₁ * (1 + ‖k‖) ^ b) := by
            gcongr
            · linarith
            · exact (h1 k).trans (Real.exp_le_exp.2 (by gcongr; linarith))
        _ = Real.exp ((m * b⁻¹ + C₁) * (1 + ‖k‖) ^ b) := by
            rw [← Real.exp_natCast_mul, ← Real.exp_add]; ring_nf
        _ ≤ _ := by
            refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (by linarith [hle k]))
            have h5 := Nat.le_ceil b⁻¹
            have h6 : (m : ℝ) * b⁻¹ ≤ m * ⌈b⁻¹⌉₊ := by gcongr
            have h7 : (0 : ℝ) ≤ m := m.cast_nonneg
            linarith
  refine ⟨P, hP.trans ?_, fun k => ?_⟩
  · exact Nat.le_of_lt_succ ((Nat.floor_lt hb0.le).2 (by push_cast; exact hb4))
  · rw [hfg, hφ, ← hPφ, hG]; ring

/-- **Hadamard's theorem.** -/
theorem hadamard {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h : ∀ z, analyticOrderAt f z ≠ ⊤)
    (hσ : 0 ≤ σ) (hg : ExpGrowth f σ) (hS0 : S 0 = 0)
    (hS : ∀ z, z ≠ 0 → S z = (analyticOrderAt f z).toNat) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ ⌊σ⌋₊ ∧ ∀ k, f k =
      k ^ (analyticOrderAt f 0).toNat * cexp (P.eval k) * genProd 1 ⌊σ⌋₊ S k := by
  have hD := discGrowth_of_expGrowth hf h hσ hg hS0 fun z hz => (hS z hz).le
  have hp : σ < (1 : ℕ) * (⌊σ⌋₊ + 1) := by simpa using Nat.lt_floor_add_one σ
  have hs := hD.genSum hσ hp
  refine hadamard_aux hf hg hσ hD one_ne_zero (by simpa using Nat.floor_le hσ) hp _ fun z => ?_
  have e : (fun k => k ^ (analyticOrderAt f 0).toNat * genProd 1 ⌊σ⌋₊ S k) =
    (fun k : ℂ => k ^ (analyticOrderAt f 0).toNat) * genProd 1 ⌊σ⌋₊ S := rfl
  rw [e, analyticOrderAt_mul (by fun_prop) (hs.differentiable.analyticAt z)]
  rcases eq_or_ne z 0 with rfl | hz
  · rw [(hs.differentiable.analyticAt 0).analyticOrderAt_eq_zero.2 (by
      rw [genProd_zero one_ne_zero]; exact one_ne_zero), add_zero]
    have h1 : analyticOrderAt (fun k : ℂ => k ^ (analyticOrderAt f 0).toNat) 0 =
        (analyticOrderAt f 0).toNat := by
      have h2 := analyticOrderAt_pow (f := fun k : ℂ => k - 0) (z₀ := 0) (by fun_prop)
        (analyticOrderAt f 0).toNat
      rw [analyticOrderAt_id_sub_const_self] at h2
      simpa [Pi.pow_def] using h2
    rw [h1, ENat.natCast_toNat (h 0)]
  · have h1 : analyticOrderAt (fun k : ℂ => k ^ (analyticOrderAt f 0).toNat) z = 0 :=
      AnalyticAt.analyticOrderAt_eq_zero (by fun_prop) |>.2 (pow_ne_zero _ hz)
    rw [h1, zero_add, hs.order one_ne_zero z {z} (by simp [hz]) (fun y _ hy => by
      have hy0 : y ≠ 0 := by rintro rfl; simp at hy
      rw [pow_one, div_eq_one_iff_eq hy0] at hy
      simp [hy]), Finset.sum_singleton, hS z hz, ENat.natCast_toNat (h z)]

end RapidDecay
