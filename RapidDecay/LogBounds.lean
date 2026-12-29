module

public import RapidDecay.PowerBounds
public import RapidDecay.LowCoeff

/-!
# Uniform and integral bounds for all coefficients of `g`

The bounds (9.11): from the bounds for the high coefficients and the integrability of `x² g`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate ENNReal
open MeasureTheory Filter Topology Complex Set Metric

namespace RapidDecay

variable {S : ℂ → ℕ} {q m n : ℕ} {Q : Polynomial ℝ} {δ σ : ℝ}

theorem hasDerivAt_iter {F : ℂ → ℂ} {x : ℝ} (hF : AnalyticAt ℂ F x) (j : ℕ) :
    HasDerivAt (fun x : ℝ => iteratedDeriv j F x) (iteratedDeriv (j + 1) F x) x := by
  have h1 : AnalyticAt ℂ (iteratedDeriv j F) x := by
    rw [iteratedDeriv_eq_iterate]; exact hF.iterated_deriv j
  rw [iteratedDeriv_succ]
  exact h1.differentiableAt.hasDerivAt.comp_ofReal

theorem im_iter {F : ℂ → ℂ} (hF : ∀ x : ℝ, 0 < x → AnalyticAt ℂ F x)
    (h0 : ∀ x : ℝ, 0 < x → (F x).im = 0) (j : ℕ) : ∀ x : ℝ, 0 < x → (iteratedDeriv j F x).im = 0 := by
  induction j with
  | zero => simpa using h0
  | succ j ih =>
    intro x hx
    have h1 : HasDerivAt (fun x : ℝ => (iteratedDeriv j F x).im) (iteratedDeriv (j + 1) F x).im x :=
      imCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_iter (hF x hx) j)
    have h2 : (fun x : ℝ => (iteratedDeriv j F x).im) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds hx] with y hy using ih y hy
    exact h1.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h2)

/-- `g` and its derivatives. -/
def gfam (S : ℂ → ℕ) (δ : ℝ) (m : ℕ) (Q : Polynomial ℝ) : ℕ → ℝ → ℝ
  | 0 => logPot S ⌊rho δ / 2⌋₊ m Q
  | j + 1 => fun x => (iteratedDeriv j (Lm S δ m Q) x).re

theorem FullData.analytic (h : FullData S δ m Q) {x : ℝ} (hx : 0 < x) :
    AnalyticAt ℂ (Lm S δ m Q) x := analyticAt_lamU h.gen h.im h.mle Q hx

theorem FullData.U_im (h : FullData S δ m Q) (x : ℝ) : (calU S ⌊rho δ / 2⌋₊ m Q x).im = 0 := by
  rw [calU_pos h.gen h.im h.symm m Q x, ofReal_im]

theorem FullData.L_im (h : FullData S δ m Q) {x : ℝ} (hx : 0 < x) : (Lm S δ m Q x).im = 0 := by
  have h1 := im_iter (F := calU S ⌊rho δ / 2⌋₊ m Q) (fun x _ => (differentiable_calU h.gen m Q).analyticAt _)
    (fun x _ => h.U_im x) 1 x hx
  rw [iteratedDeriv_one] at h1
  have e1 : deriv (calU S ⌊rho δ / 2⌋₊ m Q) x = ((deriv (calU S ⌊rho δ / 2⌋₊ m Q) x).re : ℂ) :=
    Complex.ext rfl (by rw [h1, ofReal_im])
  rw [Lm, lamU, logDeriv_apply, e1, calU_pos h.gen h.im h.symm m Q x]
  have : ∀ a b x : ℝ, ((a : ℂ) / (b : ℂ) - 2 / (x : ℂ)).im = 0 := fun a b x => by
    have : (a : ℂ) / (b : ℂ) - 2 / (x : ℂ) = ((a / b - 2 / x : ℝ) : ℂ) := by push_cast; ring
    rw [this, ofReal_im]
  exact this _ _ _

theorem FullData.gfam_deriv (h : FullData S δ m Q) (j : ℕ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (gfam S δ m Q j) (gfam S δ m Q (j + 1) x) x := by
  rcases j with _ | j
  · have hU := differentiable_calU h.gen m Q
    set U := calU S ⌊rho δ / 2⌋₊ m Q
    have hne : ∀ x : ℝ, 0 < x → (U x).re ≠ 0 := fun x hx h0 =>
      calU_ne_zero h.gen h.im h.mle Q hx (Complex.ext h0 (h.U_im x))
    have h1 : HasDerivAt (fun x : ℝ => (U x).re) (deriv U x).re x :=
      reCLM.hasFDerivAt.comp_hasDerivAt x (hU x).hasDerivAt.comp_ofReal
    have h2 : HasDerivAt (fun x : ℝ => Real.log (U x).re - 2 * Real.log x - Real.log 4)
        ((deriv U x).re / (U x).re - 2 * x⁻¹) x :=
      ((h1.log (hne x hx)).sub ((Real.hasDerivAt_log hx.ne').const_mul 2)).sub_const _
    have h3 : gfam S δ m Q 1 x = (deriv U x).re / (U x).re - 2 * x⁻¹ := by
      have e : U x = ((U x).re : ℂ) := Complex.ext rfl (by rw [ofReal_im]; exact h.U_im x)
      simp only [gfam, iteratedDeriv_zero, Lm, lamU, logDeriv_apply]
      change (deriv U x / U x - 2 / x).re = _
      rw [e, sub_re, div_ofReal_re, ofReal_re, div_ofReal_re]
      norm_num [div_eq_mul_inv]
    rw [h3]
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    have hy0 : 0 < y := hy
    have h4 := exp_logPot h.gen h.im h.mle Q hy0
    have h5 : (U y).re = ‖U y‖ := by
      conv_lhs => rw [show U y = _ from calU_pos h.gen h.im h.symm m Q y]
      rw [ofReal_re]
    rw [h5, ← h4, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
      Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    simp only [gfam]; push_cast; ring
  · exact reCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_iter (h.analytic hx) j)

theorem FullData.norm_iter (h : FullData S δ m Q) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    |gfam S δ m Q (j + 1) x| = j.factorial * ‖tc (Lm S δ m Q) j x‖ := by
  have h1 := im_iter (fun x hx => h.analytic hx) (fun x hx => h.L_im hx) j x hx
  have e : iteratedDeriv j (Lm S δ m Q) x = ((iteratedDeriv j (Lm S δ m Q) x).re : ℂ) :=
    Complex.ext rfl (by rw [h1, ofReal_im])
  rw [tc, norm_div, norm_natCast, mul_div_cancel₀ _ (by exact_mod_cast j.factorial_ne_zero), e, norm_real]
  rfl

theorem pow_eq_bw (C : ℝ) (n : ℕ) : (C / (n : ℝ) ^ (1 / σ)) ^ n = C ^ n * bw σ n := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [div_pow, bw, Real.rpow_neg hn, div_eq_mul_inv, ← Real.rpow_natCast (_ ^ (1 / σ)), ← Real.rpow_mul hn]
  congr 3; ring

theorem bw_anti (hσ : 0 < σ) {i j : ℕ} (h : i ≤ j) : bw σ j ≤ bw σ i := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [Nat.le_zero.1 h]
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [bw_zero, bw]; exact Real.rpow_le_one_of_one_le_of_nonpos hj' (by
      have : 0 ≤ (j : ℝ) / σ := by positivity
      linarith)
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hij : (i : ℝ) ≤ j := by exact_mod_cast h
  unfold bw
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
  gcongr
  calc (i : ℝ) ^ (i / σ) ≤ (i : ℝ) ^ (j / σ) := Real.rpow_le_rpow_of_exponent_le hi' (by gcongr)
    _ ≤ _ := by gcongr

theorem FullData.gfam_cont (h : FullData S δ m Q) (j : ℕ) : ContinuousOn (gfam S δ m Q j) (Ioi 0) :=
  fun x hx => (h.gfam_deriv j x hx).continuousAt.continuousWithinAt

/-- The weighted integrals of the coefficients. -/
theorem FullData.high (h : FullData S δ m Q) {C : ℝ} (hC : 0 < C)
    (hc : ∀ n : ℕ, 3 < n → rho δ < n →
      ∫⁻ x in Ioi (Real.exp n), ENNReal.ofReal (x ^ 2 * ‖tc (Lm S δ m Q) (n - 1) x‖) ≤
        ENNReal.ofReal ((C / (n : ℝ) ^ (1 / rho δ)) ^ n)) {j : ℕ} (hj : 3 < j + 1)
    (hj' : rho δ < (j + 1 : ℕ)) :
    IntegrableOn (fun x => x ^ 2 * |gfam S δ m Q (j + 1) x|) (Ioi (Real.exp (j + 1 : ℕ))) ∧
      ∫ x in Ioi (Real.exp (j + 1 : ℕ)), x ^ 2 * |gfam S δ m Q (j + 1) x| ≤
        j.factorial * (C ^ (j + 1) * bw (rho δ) (j + 1)) := by
  have h1 := hc (j + 1) hj hj'
  rw [pow_eq_bw, Nat.add_sub_cancel] at h1
  have hb := bw_pos (rho δ) (j + 1)
  have hE := Real.exp_pos ((j + 1 : ℕ) : ℝ)
  have h2 : ∫⁻ x in Ioi (Real.exp (j + 1 : ℕ)), ENNReal.ofReal (x ^ 2 * |gfam S δ m Q (j + 1) x|) ≤
      ENNReal.ofReal (j.factorial * (C ^ (j + 1) * bw (rho δ) (j + 1))) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    refine le_trans ?_ (mul_le_mul_right h1 _)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun x hx => ?_)
    rw [h.norm_iter j (hE.trans hx), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  have hcont : ContinuousOn (fun x => x ^ 2 * |gfam S δ m Q (j + 1) x|) (Ioi (Real.exp (j + 1 : ℕ))) :=
    (continuous_pow 2).continuousOn.mul ((h.gfam_cont (j + 1)).mono (Ioi_subset_Ioi hE.le)).abs
  have hi : IntegrableOn (fun x => x ^ 2 * |gfam S δ m Q (j + 1) x|) (Ioi (Real.exp (j + 1 : ℕ))) := by
    refine ⟨hcont.aestronglyMeasurable measurableSet_Ioi, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => by positivity)]
    exact h2.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => by positivity)] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2

/-- **The bounds (9.11).** -/
theorem FullData.coeff_bounds (h : FullData S δ m Q) (hc : CoeffBounds δ (Lm S δ m Q))
    (hi : IntegrableOn (fun x => x ^ 2 * logPot S ⌊rho δ / 2⌋₊ m Q x) (Ioi 1)) :
    ∃ (N : ℕ) (D : ℝ), 3 < N ∧ rho δ < N ∧ 1 ≤ D ∧ ∀ n, N ≤ n → ∀ j < n,
      (∀ x : ℝ, Real.exp (n + 1) < x →
        x ^ 2 * ‖tc (Lm S δ m Q) j x‖ ≤ D ^ (j + 2) * bw (rho δ) (j + 1)) ∧
      ∫⁻ x in Ioi (Real.exp (n + 1)), ENNReal.ofReal (x ^ 2 * ‖tc (Lm S δ m Q) j x‖) ≤
        ENNReal.ofReal (D ^ (j + 2) * bw (rho δ) (j + 1)) := by
  obtain ⟨C, hC, hc⟩ := hc
  have hρ := one_le_rho h.pos
  obtain ⟨N, hN⟩ : ∃ N : ℕ, max 3 (rho δ) < N := exists_nat_gt _
  have hN3 : 3 < N := by exact_mod_cast (le_max_left _ _).trans_lt hN
  have hNr : rho δ < N := (le_max_right _ _).trans_lt hN
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  obtain ⟨κ, hκ, hlow⟩ := low_coeff_weighted N'
  -- the low coefficients
  obtain ⟨hi1, -⟩ := h.high hC hc hN3 hNr
  have he1 : 1 ≤ Real.exp (N' + 1 : ℕ) := Real.one_le_exp (by positivity)
  set a := Real.exp (N' + 1 : ℕ)
  have ha0 : 0 < a := by linarith
  have hi2 : IntegrableOn (fun s => s ^ 2 * (|gfam S δ m Q 0 s| + |gfam S δ m Q (N' + 1) s|)) (Ioi a) := by
    have h1 : IntegrableOn (fun s => s ^ 2 * |gfam S δ m Q 0 s|) (Ioi a) := by
      refine (hi.mono_set (Ioi_subset_Ioi he1)).abs.congr (Eventually.of_forall fun s => ?_)
      simp only [gfam]; rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
    refine (h1.add hi1).congr (Eventually.of_forall fun s => ?_)
    simp only [Pi.add_apply]; ring
  set A := ∫ s in Ioi a, s ^ 2 * (|gfam S δ m Q 0 s| + |gfam S δ m Q (N' + 1) s|)
  have hA : 0 ≤ A := setIntegral_nonneg measurableSet_Ioi fun s _ => by positivity
  have hlow' := hlow (gfam S δ m Q) h.gfam_deriv a A he1 hA
    (ofReal_integral_eq_lintegral_ofReal hi2 (Eventually.of_forall fun x => by positivity)).ge
  set D0 := ∑ j ∈ Finset.range (N' + 1), κ * A / bw (rho δ) j
  have hbw := bw_pos (rho δ)
  have hD0 : ∀ j ≤ N', κ * A ≤ D0 * bw (rho δ) j := fun j hj => by
    rw [← div_le_iff₀ (hbw j)]
    exact Finset.single_le_sum (f := fun j => κ * A / bw (rho δ) j)
      (fun i _ => div_nonneg (by positivity) (hbw i).le) (Finset.mem_range.2 (by omega))
  have hD0' : 0 ≤ D0 := Finset.sum_nonneg fun i _ => div_nonneg (by positivity) (hbw i).le
  set D := 1 + D0 + 2 * C
  have hD : 1 ≤ D := by simp only [D]; linarith
  refine ⟨N' + 1, D, hN3, hNr, hD, fun n hn j hj => ?_⟩
  have hX : ∀ i : ℕ, i ≤ n + 1 → Real.exp i ≤ Real.exp (n + 1) := fun i hi =>
    Real.exp_le_exp.2 (by exact_mod_cast hi)
  have hX0 := Real.exp_pos ((n : ℝ) + 1)
  have hfac : ∀ x : ℝ, 0 < x → ‖tc (Lm S δ m Q) j x‖ = |gfam S δ m Q (j + 1) x| / j.factorial :=
    fun x hx => by
      rw [h.norm_iter j hx, mul_div_cancel_left₀]; exact_mod_cast j.factorial_ne_zero
  have hf1 : (1 : ℝ) ≤ j.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 j.factorial_ne_zero
  have hf0 : (0 : ℝ) < j.factorial := by linarith
  rcases Nat.lt_or_ge j N' with hjN | hjN
  · -- low coefficients
    obtain ⟨l1, l2⟩ := hlow' (j + 1) (by omega)
    have hsub : a + 1 ≤ Real.exp (n + 1) := by
      have e : a * 2 ≤ Real.exp (n + 1) := by
        have h1 : Real.exp (n + 1) = Real.exp n * Real.exp 1 := Real.exp_add _ _
        have h2 : a ≤ Real.exp n := Real.exp_le_exp.2 (by exact_mod_cast hn)
        have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
        rw [h1]; gcongr
      linarith
    have hle : κ * A ≤ D ^ (j + 2) * bw (rho δ) (j + 1) := by
      refine (hD0 (j + 1) (by omega)).trans (mul_le_mul_of_nonneg_right ?_ (hbw _).le)
      calc D0 ≤ D := by simp only [D]; linarith
        _ ≤ _ := le_self_pow₀ hD (by omega)
    have hpt : ∀ x : ℝ, 0 < x → x ^ 2 * ‖tc (Lm S δ m Q) j x‖ ≤ x ^ 2 * |gfam S δ m Q (j + 1) x| :=
      fun x hx => by
        rw [hfac x hx]; gcongr; exact div_le_self (abs_nonneg _) hf1
    refine ⟨fun x hx => (hpt x (hX0.trans hx)).trans ((l1 x (hsub.trans_lt hx)).trans hle), ?_⟩
    refine le_trans ?_ (l2.trans (ENNReal.ofReal_le_ofReal hle))
    refine le_trans ?_ (lintegral_mono_set (Ioi_subset_Ioi hsub))
    exact setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun x hx =>
      ENNReal.ofReal_le_ofReal (hpt x (hX0.trans hx)))
  · -- high coefficients
    have c1 : 3 < j + 1 := by omega
    have c2 : rho δ < (j + 1 : ℕ) := hNr.trans_le (by exact_mod_cast (by omega : N' + 1 ≤ j + 1))
    have c3 : rho δ < (j + 1 + 1 : ℕ) := c2.trans (by push_cast; linarith)
    obtain ⟨i1, i2⟩ := h.high hC hc c1 c2
    obtain ⟨i3, i4⟩ := h.high hC hc (j := j + 1) (by omega) c3
    have hCD : C ^ (j + 1) ≤ D ^ (j + 2) := by
      calc C ^ (j + 1) ≤ D ^ (j + 1) := by gcongr; simp only [D]; linarith
        _ ≤ _ := pow_le_pow_right₀ hD (by omega)
    constructor
    · intro x hx
      have hx' : Real.exp (j + 1 + 1 : ℕ) < x := (hX _ (by omega)).trans_lt hx
      have hle : Real.exp (j + 1 : ℕ) ≤ Real.exp (j + 1 + 1 : ℕ) :=
        Real.exp_le_exp.2 (by push_cast; linarith)
      have hp0 := Real.exp_pos ((j + 1 + 1 : ℕ) : ℝ)
      have i5 : IntegrableOn (gfam S δ m Q (j + 1)) (Ioi (Real.exp (j + 1 + 1 : ℕ))) := by
        refine (i1.mono_set (Ioi_subset_Ioi hle)).mono' (((h.gfam_cont (j + 1)).mono
          (Ioi_subset_Ioi hp0.le)).aestronglyMeasurable measurableSet_Ioi) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have h1 : 1 ≤ t := (Real.one_le_exp (by positivity)).trans (le_of_lt ht)
        exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ h1)
      have h2 := (sup_of_integral hp0 (fun t ht => h.gfam_deriv (j + 1) t (hp0.trans ht))
        ((h.gfam_cont (j + 1 + 1)).mono (Ioi_subset_Ioi hp0.le)) i5 i3 hx').trans i4
      rw [hfac x (hp0.trans hx'), ← mul_div_assoc, div_le_iff₀ hf0]
      refine h2.trans ?_
      have h3 : ((j + 1 : ℕ) : ℝ) ≤ 2 ^ (j + 2) := by
        have := (Nat.lt_two_pow_self (n := j + 2)).le
        calc ((j + 1 : ℕ) : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by push_cast; linarith
          _ ≤ _ := by exact_mod_cast this
      have h4 := bw_anti (σ := rho δ) (by linarith) (Nat.le_succ (j + 1))
      rw [Nat.factorial_succ, Nat.cast_mul]
      calc _ ≤ (2 ^ (j + 2) * (j.factorial : ℝ)) * (C ^ (j + 2) * bw (rho δ) (j + 1)) := by
            have := hbw (j + 1 + 1)
            gcongr
        _ = (2 * C) ^ (j + 2) * bw (rho δ) (j + 1) * j.factorial := by rw [mul_pow]; ring
        _ ≤ _ := by
            have := hbw (j + 1)
            gcongr; simp only [D]; linarith
    · have h1 := hc (j + 1) c1 c2
      rw [pow_eq_bw, Nat.add_sub_cancel] at h1
      refine (lintegral_mono_set (Ioi_subset_Ioi ?_)).trans (h1.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hCD (hbw _).le)))
      exact hX _ (by omega)

end RapidDecay
