module

public import RapidDecay.HadamardFactor
public import RapidDecay.OrderBounds
public import RapidDecay.Pairing
public import RapidDecay.Necessity

/-!
# The representation of `w(k) w(-k)` by the function `𝒰` of the resonance set

If the Jost function has growth `exp(C(1+|k|)^σ)`, then `w(k)w(-k) = 𝒰(k)`, (8.1), where the parameter
`m` is `ord₀ w`, the genus is `⌊σ/2⌋` and `Q` is a real polynomial of degree at most `⌊σ/2⌋`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

variable {S : ℂ → ℕ} {σ : ℝ} {q m : ℕ} {V : ℝ → ℝ}

/-- The even part of the real part of a polynomial on the real axis. -/
theorem exists_evenPart (P : Polynomial ℂ) : ∃ Q : Polynomial ℝ, Q.natDegree ≤ P.natDegree / 2 ∧
    ∀ x : ℝ, 2 * Q.eval (x ^ 2) = (P.eval (x : ℂ)).re + (P.eval (-(x : ℂ))).re := by
  refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), if Even i then
    Polynomial.monomial (i / 2) (P.coeff i).re else 0, ?_, fun x => ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    split_ifs
    · exact (Polynomial.natDegree_monomial_le _).trans
        (Nat.div_le_div_right (by simpa [Nat.lt_succ_iff] using hi))
    · simp
  · rw [Polynomial.eval_finsetSum, Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range,
      re_sum, re_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : ((x : ℂ) ^ i) = ((x ^ i : ℝ) : ℂ) := by push_cast; rfl
    split_ifs with h
    · rw [h.neg_pow, e, re_mul_ofReal, Polynomial.eval_monomial, ← pow_mul,
        Nat.two_mul_div_two_of_even h]; ring
    · rw [(Nat.not_even_iff_odd.1 h).neg_pow, e, mul_neg, neg_re, re_mul_ofReal]; simp

theorem genProd_ne_zero_real (h : GenSum 2 q S) (hS : ∀ z, S z ≠ 0 → z.im ≠ 0) (x : ℝ) :
    genProd 2 q S x ≠ 0 :=
  h.ne_zero fun z hz h1 => by
    have hz0 : z ≠ 0 := by rintro rfl; exact hS 0 hz rfl
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hz0), sq_eq_sq_iff_eq_or_eq_neg] at h1
    rcases h1 with h1 | h1
    · exact hS z hz (by rw [← h1, ofReal_im])
    · exact hS z hz (by rw [← neg_neg z, ← h1]; simp)

/-- On the real axis the product over a symmetric multiset is positive. -/
theorem genProd_pos (h : GenSum 2 q S) (hS : ∀ z, S z ≠ 0 → z.im ≠ 0) (hsymm : IsSymmetric S)
    (x : ℝ) : genProd 2 q S x = ‖genProd 2 q S x‖ := by
  have hr : ∀ y : ℝ, (genProd 2 q S y).im = 0 := fun y => by
    rw [← conj_eq_iff_im, ← genProd_two_conj hsymm, conj_ofReal]
  have hc : Continuous fun y : ℝ => (genProd 2 q S y).re :=
    continuous_re.comp (h.differentiable.continuous.comp continuous_ofReal)
  have h0 : ∀ y : ℝ, (genProd 2 q S y).re ≠ 0 := fun y h1 =>
    genProd_ne_zero_real h hS y (Complex.ext h1 (hr y))
  have h1 : 0 < (genProd 2 q S x).re := by
    by_contra! h2
    have h3 : (genProd 2 q S (0 : ℝ)).re = 1 := by rw [ofReal_zero, genProd_zero two_ne_zero, one_re]
    obtain ⟨y, hy⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨x, h2⟩ ⟨0, by rw [h3]; exact zero_le_one⟩
    exact h0 y hy
  have e : genProd 2 q S x = ((genProd 2 q S x).re : ℂ) := Complex.ext rfl (by simp [hr x])
  rw [e, norm_real, Real.norm_of_nonneg h1.le]

/-- On the real axis `𝒰 ≥ 0`. -/
theorem calU_pos (h : GenSum 2 q S) (hS : ∀ z, S z ≠ 0 → z.im ≠ 0) (hsymm : IsSymmetric S)
    (m : ℕ) (Q : Polynomial ℝ) (x : ℝ) : calU S q m Q x = ‖calU S q m Q x‖ := by
  have hQ : Polynomial.aeval ((x : ℂ) ^ 2) Q = ((Q.eval (x ^ 2) : ℝ) : ℂ) := by
    rw [← ofReal_pow]; exact Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) (x ^ 2) Q
  rw [calU_eq, genProd_pos h hS hsymm, hQ, ← ofReal_exp]
  simp only [norm_mul, norm_pow, norm_real, norm_ofNat, Real.norm_eq_abs, abs_norm, Real.abs_exp,
    pow_mul, sq_abs]
  push_cast; ring

/-- **Hadamard's theorem** for even functions that are positive on the real axis. -/
theorem hadamard_calU {U : ℂ → ℂ} (hU : Differentiable ℂ U) (heven : ∀ k, U (-k) = U k)
    (hσ : 0 ≤ σ) (hg : ExpGrowth U σ) (hS : ∀ z, S z ≠ 0 → z.im ≠ 0) (hsymm : IsSymmetric S)
    (hD : DiscGrowth S σ) (hpos : ∀ x : ℝ, U x = ‖U x‖)
    (h0 : analyticOrderAt U 0 = (2 * m : ℕ)) (h1 : ∀ k, k ≠ 0 →
      analyticOrderAt U k = (S k + S (-k) : ℕ)) :
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ ⌊σ / 2⌋₊ ∧ U = calU S ⌊σ / 2⌋₊ m Q := by
  have hp : σ < (2 : ℕ) * (⌊σ / 2⌋₊ + 1) := by
    have := Nat.lt_floor_add_one (σ / 2); push_cast; linarith
  have hs := hD.genSum hσ hp
  have hp1 : (2 : ℕ) * (⌊σ / 2⌋₊ : ℝ) ≤ σ := by
    have := Nat.floor_le (show 0 ≤ σ / 2 by positivity); push_cast; linarith
  obtain ⟨P, hP, hf⟩ := hadamard_aux hU hg hσ hD two_ne_zero hp1 hp (2 * m) fun z => by
    have e : (fun k => k ^ (2 * m) * genProd 2 ⌊σ / 2⌋₊ S k) =
      (fun k => 4⁻¹ * calU S ⌊σ / 2⌋₊ m 0 k) := by
      funext k; rw [calU_eq, map_zero, Complex.exp_zero]; ring
    rcases eq_or_ne z 0 with rfl | hz
    · have e' : (fun k => k ^ (2 * m) * genProd 2 ⌊σ / 2⌋₊ S k) =
        (fun k : ℂ => k ^ (2 * m)) * genProd 2 ⌊σ / 2⌋₊ S := rfl
      rw [e', analyticOrderAt_mul (by fun_prop) (hs.differentiable.analyticAt 0),
        (hs.differentiable.analyticAt 0).analyticOrderAt_eq_zero.2 (by
          rw [genProd_zero two_ne_zero]; exact one_ne_zero), add_zero, h0]
      have h2 := analyticOrderAt_pow (f := fun k : ℂ => k - 0) (z₀ := 0) (by fun_prop) (2 * m)
      rw [analyticOrderAt_id_sub_const_self] at h2
      simpa [Pi.pow_def] using h2.symm
    · have e' : (fun k => 4⁻¹ * calU S ⌊σ / 2⌋₊ m 0 k) =
        (fun _ : ℂ => (4⁻¹ : ℂ)) * calU S ⌊σ / 2⌋₊ m 0 := rfl
      rw [e, e', analyticOrderAt_mul analyticAt_const
        ((differentiable_calU hs m 0).analyticAt z), calU_order hs m 0 hz,
        analyticAt_const.analyticOrderAt_eq_zero.2 (by norm_num), zero_add, h1 z hz]
  obtain ⟨Q, hQ, hQP⟩ := exists_evenPart P
  refine ⟨Q - Polynomial.C (Real.log 4), ?_, ?_⟩
  · rw [Polynomial.natDegree_sub_C, show σ / 2 = σ / (2 : ℕ) by norm_num, Nat.floor_div_natCast]
    exact hQ.trans (Nat.div_le_div_right hP)
  refine eq_of_eq_real hU (differentiable_calU hs m _) fun x hx => ?_
  rw [hpos, calU_pos hs hS hsymm]
  congr 1
  have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx
  have hG := genProd_ne_zero_real hs hS x
  have hGn : genProd 2 ⌊σ / 2⌋₊ S (-x) = genProd 2 ⌊σ / 2⌋₊ S x := by
    simp [genProd, genFac, neg_div, even_two.neg_pow]
  have h3 : (P.eval (x : ℂ)).re = (P.eval (-(x : ℂ))).re := by
    have h4 : ‖U x‖ = ‖U (-x)‖ := by rw [heven]
    rw [hf, hf, hGn, norm_mul, norm_mul, norm_mul, norm_mul, pow_mul (-(x : ℂ)), neg_sq,
      ← pow_mul] at h4
    have h5 := mul_left_cancel₀ (norm_ne_zero_iff.2 (pow_ne_zero (2 * m) hxc))
      (mul_right_cancel₀ (norm_ne_zero_iff.2 hG) h4)
    rwa [Complex.norm_exp, Complex.norm_exp, Real.exp_eq_exp] at h5
  have hQ' : Polynomial.aeval ((x : ℂ) ^ 2) (Q - Polynomial.C (Real.log 4)) =
      (((P.eval (x : ℂ)).re - Real.log 4 : ℝ) : ℂ) := by
    rw [← ofReal_pow]
    refine (Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) (x ^ 2) _).trans ?_
    have h6 : Q.eval (x ^ 2) = (P.eval (x : ℂ)).re := by linarith [hQP x]
    rw [Polynomial.eval_sub, Polynomial.eval_C, h6]; rfl
  rw [hf, calU_eq, hQ', norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_exp,
    Complex.norm_exp, ofReal_re, Real.exp_sub, Real.exp_log (by norm_num), norm_ofNat]
  field_simp

/-- The function `w(k) w(-k)`. -/
def wU (V : ℝ → ℝ) (k : ℂ) : ℂ := wJ (cpx V) k * wJ (cpx V) (-k)

theorem differentiable_wU (hV : EM V) : Differentiable ℂ (wU V) :=
  (differentiable_wJ hV.ofReal).mul ((differentiable_wJ hV.ofReal).comp differentiable_neg)

theorem wU_neg (k : ℂ) : wU V (-k) = wU V k := by rw [wU, wU, neg_neg, mul_comm]

theorem wU_real (V : ℝ → ℝ) (x : ℝ) : wU V x = (‖wJ (cpx V) x‖ ^ 2 : ℝ) := by
  have h := wJ_conj V x
  rw [conj_ofReal] at h
  rw [wU, h, mul_conj, normSq_eq_norm_sq]

theorem res_symm (hV : EM V) : IsSymmetric (res V) := fun z => by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hz' : -conj z ≠ 0 := by simpa using hz
  rw [res_eq hV hz, res_eq hV hz']
  rw [analyticOrderAt_symm (differentiable_wJ hV.ofReal) (wJ_conj V)]

theorem res_im_ne_zero (hV : EM V) {z : ℂ} (hz : res V z ≠ 0) : z.im ≠ 0 := fun h => by
  have hz0 : z ≠ 0 := by rintro rfl; exact hz (res_zero V)
  have e : z = (z.re : ℂ) := Complex.ext rfl (by simp [h])
  refine hz ((res_eq_zero_iff hV hz0).2 ?_)
  rw [e]
  exact wJ_ne_zero hV fun h3 => hz0 (by rw [e, h3]; simp)

theorem analyticOrderAt_comp_neg (f : ℂ → ℂ) (z : ℂ) :
    analyticOrderAt (fun k => f (-k)) z = analyticOrderAt f (-z) := by
  have h := analyticOrderAt_comp_of_deriv_ne_zero (f := f) (g := fun k : ℂ => -k) (z₀ := z)
    (by fun_prop) (by simp)
  exact h

theorem wU_order (hV : EM V) (k : ℂ) : analyticOrderAt (wU V) k =
    ((analyticOrderAt (wJ (cpx V)) k).toNat + (analyticOrderAt (wJ (cpx V)) (-k)).toNat : ℕ) := by
  have hw : Differentiable ℂ (wJ (cpx V)) := differentiable_wJ hV.ofReal
  have e : wU V = wJ (cpx V) * fun k => wJ (cpx V) (-k) := rfl
  rw [e, analyticOrderAt_mul (hw.analyticAt k) ((show Differentiable ℂ fun k => wJ (cpx V) (-k) from
      hw.comp differentiable_neg).analyticAt k),
    analyticOrderAt_comp_neg, Nat.cast_add, ENat.natCast_toNat (analyticOrderAt_wJ_ne_top hV _),
    ENat.natCast_toNat (analyticOrderAt_wJ_ne_top hV _)]

/-- (8.1) for the resonance set of a potential. -/
theorem wU_eq_calU (hV : EM V) (hσ : 0 ≤ σ) (hg : ExpGrowth (wJ (cpx V)) σ) :
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ ⌊σ / 2⌋₊ ∧
      wU V = calU (res V) ⌊σ / 2⌋₊ (ordZero V) Q := by
  obtain ⟨C, hC, h⟩ := hg
  refine hadamard_calU (differentiable_wU hV) wU_neg hσ ⟨2 * C, by positivity, fun k => ?_⟩
    (fun z => res_im_ne_zero hV) (res_symm hV) (discGrowth_res hV hσ ⟨C, hC, h⟩) (fun x => ?_) ?_
    fun k hk => ?_
  · have h1 := h (-k)
    rw [norm_neg] at h1
    rw [wU, norm_mul]
    calc _ ≤ _ := mul_le_mul (h k) h1 (norm_nonneg _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; ring_nf
  · rw [wU_real, norm_real, Real.norm_of_nonneg (by positivity)]
  · rw [wU_order hV, neg_zero, ordZero, jostFunction_eq hV, two_mul]
  · rw [wU_order hV, res_eq hV hk, res_eq hV (neg_ne_zero.2 hk)]

/-- The function `g` of the resonance set and the transmission coefficient. -/
theorem exp_logPot_res (hV : EM V) (hσ : 0 ≤ σ) (hg : ExpGrowth (wJ (cpx V)) σ) {Q : Polynomial ℝ}
    (h : wU V = calU (res V) ⌊σ / 2⌋₊ (ordZero V) Q) {x : ℝ} (hx : 0 < x) :
    Real.exp (logPot (res V) ⌊σ / 2⌋₊ (ordZero V) Q x) = ‖wJ (cpx V) x‖ ^ 2 / (4 * x ^ 2) := by
  have hp : σ < (2 : ℕ) * (⌊σ / 2⌋₊ + 1) := by
    have := Nat.lt_floor_add_one (σ / 2); push_cast; linarith
  have h1 := exp_logPot ((discGrowth_res hV hσ hg).genSum hσ hp) (fun z => res_im_ne_zero hV)
    (ordZero_le_one hV) Q hx
  rw [← h, wU_real, norm_real, Real.norm_of_nonneg (by positivity)] at h1
  rw [← h1]; field_simp

theorem logPot_transmission' {δ : ℝ} (hδ : 0 < δ) (hV : DecayClass δ V) :
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ ⌊rho δ / 2⌋₊ ∧ ∀ x : ℝ, 0 < x →
      Real.exp (logPot (res V) ⌊rho δ / 2⌋₊ (ordZero V) Q x) =
        ‖jostFunction V x‖ ^ 2 / (4 * x ^ 2) := by
  have hE := hV.em hδ
  have h0 : 0 ≤ rho δ := by linarith [one_lt_rho hδ]
  obtain ⟨Q, h1, h2⟩ := wU_eq_calU hE h0 (hV.expGrowth_wJ hδ)
  exact ⟨Q, h1, fun x hx => by
    rw [jostFunction_eq hE]; exact exp_logPot_res hE h0 (hV.expGrowth_wJ hδ) h2 hx⟩

end RapidDecay
