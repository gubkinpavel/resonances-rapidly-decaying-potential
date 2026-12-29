module

public import RapidDecay.Realize
public import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Bounds on the derivatives and bounds on the lines

Lemma 8.4: for an entire function `F` the bounds `∫ |F⁽ⁿ⁾| ≤ C^{n+1} n^{n/(1+δ)}` on the real line are
equivalent to `∫ |F(x+iy)| dx ≤ exp(C(1+|y|)^ρ)`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal
open MeasureTheory Filter Topology Complex Set Metric

namespace RapidDecay

variable {F : ℂ → ℂ} {δ C : ℝ}

theorem iteratedDeriv_ofReal (dF : Differentiable ℂ F) (n : ℕ) :
    iteratedDeriv n (fun x : ℝ => F x) = fun x : ℝ => iteratedDeriv n F x := by
  induction n with
  | zero => simp
  | succ n ih =>
    funext x
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    exact ((dF.contDiff.differentiable_iteratedDeriv n (WithTop.coe_lt_top _)) x).hasDerivAt.comp_ofReal.deriv

theorem differentiable_iteratedDeriv (dF : Differentiable ℂ F) (n : ℕ) :
    Differentiable ℂ (iteratedDeriv n F) :=
  dF.contDiff.differentiable_iteratedDeriv n (WithTop.coe_lt_top _)

theorem one_div_rho (hδ : 0 < δ) : 1 / (1 + δ) = 1 - 1 / rho δ := by
  unfold rho; field_simp; ring

/-- Cauchy's formula for the derivatives at one point. -/
theorem eNorm_iteratedDeriv_le (n : ℕ) {r : ℝ} (hr : 0 < r) {x : ℂ} (dF : DiffContOnCl ℂ F (ball x r)) :
    ‖iteratedDeriv n F x‖ₑ ≤ ENNReal.ofReal (n.factorial / (2 * Real.pi * r ^ n)) *
      ∫⁻ θ in Ioc 0 (2 * Real.pi), ‖F (circleMap x r θ)‖ₑ := by
  have hp := Real.pi_pos
  have h2 := DiffContOnCl.circleIntegral_one_div_sub_center_pow_smul hr n dF
  have h3 : iteratedDeriv n F x = (n.factorial / (2 * Real.pi * I) : ℂ) *
      ∮ z in C(x, r), (1 / (z - x) ^ (n + 1)) • F z := by
    rw [h2, smul_eq_mul, ← mul_assoc]
    have : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [hp.ne']
    have : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    field_simp
  have h4 : ‖∮ z in C(x, r), (1 / (z - x) ^ (n + 1)) • F z‖ₑ ≤
      ENNReal.ofReal ((r ^ n)⁻¹) * ∫⁻ θ in Ioc 0 (2 * Real.pi), ‖F (circleMap x r θ)‖ₑ := by
    rw [circleIntegral, intervalIntegral.integral_of_le (by positivity),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun θ => ?_)
    rw [deriv_circleMap, circleMap_sub_center, smul_smul, eNorm_smul, ← ofReal_norm]
    gcongr
    rw [norm_mul, norm_mul, norm_I, mul_one, norm_div, norm_one, norm_pow]
    simp only [circleMap_zero, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hr,
      norm_exp_ofReal_mul_I, mul_one]
    apply le_of_eq
    field_simp
    ring
  rw [h3, eNorm_mul]
  calc _ ≤ ENNReal.ofReal (n.factorial / (2 * Real.pi)) * (ENNReal.ofReal ((r ^ n)⁻¹) *
        ∫⁻ θ in Ioc 0 (2 * Real.pi), ‖F (circleMap x r θ)‖ₑ) := by
        gcongr
        rw [← ofReal_norm]
        simp [abs_of_pos hp]
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2; field_simp

/-- The means over circles, integrated over the line. -/
theorem lintegral_circle_le (dF : Differentiable ℂ F) (n : ℕ) {r : ℝ} (hr : 0 < r)
    {M : ℝ≥0∞} (hM : ∀ y : ℝ, |y| ≤ r → ∫⁻ u, ‖F (ln y u)‖ₑ ≤ M) :
    ∫⁻ x : ℝ, ENNReal.ofReal (n.factorial / (2 * Real.pi * r ^ n)) *
      ∫⁻ θ in Ioc 0 (2 * Real.pi), ‖F (circleMap x r θ)‖ₑ ≤ ENNReal.ofReal (n.factorial / r ^ n) * M := by
  have hp := Real.pi_pos
  have hc : Continuous fun p : ℝ × ℝ => F (circleMap p.1 r p.2) := by
    refine dF.continuous.comp ?_
    simp only [circleMap]; fun_prop
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_lintegral_swap hc.eNorm.measurable.aemeasurable]
  calc _ ≤ ENNReal.ofReal (n.factorial / (2 * Real.pi * r ^ n)) *
        ∫⁻ _θ in Ioc 0 (2 * Real.pi), M := by
        gcongr with θ
        have e : ∀ x : ℝ, circleMap x r θ = ln (r * Real.sin θ) (x + r * Real.cos θ) := fun x => by
          simp only [circleMap, ln, Complex.exp_mul_I]; push_cast; ring
        simp only [e]
        rw [lintegral_add_right_eq_self (fun u => ‖F (ln (r * Real.sin θ) u)‖ₑ)]
        refine hM _ ?_
        rw [abs_mul, abs_of_pos hr]
        exact mul_le_of_le_one_right hr.le (Real.abs_sin_le_one θ)
    _ = _ := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm M, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2; field_simp

/-- Cauchy's formula for the derivatives, integrated over the line. -/
theorem lintegral_iteratedDeriv_le (dF : Differentiable ℂ F) (n : ℕ) {r : ℝ} (hr : 0 < r)
    {M : ℝ≥0∞} (hM : ∀ y : ℝ, |y| ≤ r → ∫⁻ u, ‖F (ln y u)‖ₑ ≤ M) :
    ∫⁻ x : ℝ, ‖iteratedDeriv n F x‖ₑ ≤ ENNReal.ofReal (n.factorial / r ^ n) * M :=
  (lintegral_mono fun _ => eNorm_iteratedDeriv_le n hr dF.diffContOnCl).trans
    (lintegral_circle_le dF n hr hM)

theorem integral_norm_le_of_lintegral {f : ℝ → ℂ} (hf : Continuous f) {M : ℝ} (hM : 0 ≤ M)
    (h : ∫⁻ x, ‖f x‖ₑ ≤ ENNReal.ofReal M) : Integrable f ∧ ∫ x, ‖f x‖ ≤ M := by
  have hi : Integrable f := ⟨hf.aestronglyMeasurable, h.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hi, ?_⟩
  rwa [← ofReal_integral_norm_eq_lintegral_eNorm hi, ENNReal.ofReal_le_ofReal_iff hM] at h

/-- From the lines to the derivatives. -/
theorem LineL1.deriv_bounds (hδ : 0 < δ) (dF : Differentiable ℂ F) (hC : 0 ≤ C) (h : LineL1 F δ C) :
    ∃ C' : ℝ, ∀ n : ℕ, Integrable (iteratedDeriv n fun x : ℝ => F x) ∧
      ∫ x : ℝ, ‖iteratedDeriv n (fun x : ℝ => F x) x‖ ≤
        C' ^ (n + 1) * (n : ℝ) ^ ((n : ℝ) / (1 + δ)) := by
  have hσ := one_le_rho hδ
  set E := Real.exp (C * 2 ^ rho δ)
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  refine ⟨E, fun n => ?_⟩
  rw [iteratedDeriv_ofReal dF]
  refine integral_norm_le_of_lintegral ((differentiable_iteratedDeriv dF n).continuous.comp
    continuous_ofReal) (by positivity) ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [iteratedDeriv_zero, zero_add, pow_one, CharP.cast_eq_zero, zero_div, Real.rpow_zero,
      mul_one]
    have h1 := h.lintegral_le 0
    simp only [ln, ofReal_zero, zero_mul, add_zero, abs_zero, Real.one_rpow, mul_one] at h1
    refine h1.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    exact le_mul_of_one_le_right hC (Real.one_le_rpow (by norm_num) (by linarith))
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set r := (n : ℝ) ^ (1 / rho δ)
  have hr : 1 ≤ r := Real.one_le_rpow hn1 (by positivity)
  have hrσ : r ^ rho δ = n := by
    rw [← Real.rpow_mul hn0.le, one_div_mul_cancel (by linarith), Real.rpow_one]
  have key := lintegral_iteratedDeriv_le dF n (r := r) (by linarith)
    (M := ENNReal.ofReal (E ^ n)) fun y hy => by
      refine (h.lintegral_le y).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [← Real.exp_natCast_mul]
      refine Real.exp_le_exp.2 ?_
      have h1 : (1 + |y|) ^ rho δ ≤ 2 ^ rho δ * n := by
        rw [← hrσ, ← Real.mul_rpow (by norm_num) (by linarith)]
        exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
      calc _ ≤ C * (2 ^ rho δ * n) := by gcongr
        _ = _ := by ring
  refine key.trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : (n.factorial : ℝ) / r ^ n ≤ (n : ℝ) ^ ((n : ℝ) / (1 + δ)) := by
    rw [div_le_iff₀ (by positivity)]
    calc (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast n.factorial_le_pow
      _ = _ := by
          rw [← Real.rpow_natCast r n, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0,
            ← Real.rpow_natCast]
          congr 1
          rw [div_eq_mul_one_div (n : ℝ) (1 + δ), one_div_rho hδ]; ring
  calc _ ≤ (n : ℝ) ^ ((n : ℝ) / (1 + δ)) * E ^ (n + 1) := by
        gcongr; exact Nat.le_succ n
    _ = _ := mul_comm _ _

/-- The terms of the Taylor series. -/
theorem taylor_term_le (hδ : 0 < δ) {A t : ℝ} (hA : 0 ≤ A) (ht : 0 ≤ t) (n : ℕ) :
    A ^ n * (n : ℝ) ^ ((n : ℝ) / (1 + δ)) * t ^ n / n.factorial ≤
      (1 / 2) ^ n * Real.exp ((2 * (Real.exp 1 * A * t)) ^ rho δ) := by
  have hσ := one_le_rho hδ
  have hσ0 : 0 < rho δ := by linarith
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  set s := 1 / (1 + δ)
  have hs : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := by
    simp only [s]; rw [div_le_one (by linarith)]; linarith
  set a := Real.exp 1 * A * t
  have ha : 0 ≤ a := by positivity
  -- `n^{n/s} ≤ e^n (n!)^{1/s}`
  have h1 : (n : ℝ) ^ ((n : ℝ) / (1 + δ)) ≤ Real.exp 1 ^ n * (n.factorial : ℝ) ^ s := by
    have h2 := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
    rw [div_le_iff₀ hf] at h2
    have h3 : (n : ℝ) ^ ((n : ℝ) / (1 + δ)) = ((n : ℝ) ^ n) ^ s := by
      rw [← Real.rpow_natCast (n : ℝ) n, ← Real.rpow_mul (Nat.cast_nonneg n)]
      congr 1; simp only [s]; ring
    rw [h3]
    calc _ ≤ (Real.exp n * n.factorial) ^ s := Real.rpow_le_rpow (by positivity) h2 hs
      _ = Real.exp n ^ s * (n.factorial : ℝ) ^ s :=
          Real.mul_rpow (Real.exp_pos _).le hf.le
      _ ≤ Real.exp n * (n.factorial : ℝ) ^ s := by
          gcongr
          exact Real.rpow_le_self_of_one_le (Real.one_le_exp (Nat.cast_nonneg n)) hs1
      _ = _ := by rw [← Real.exp_natCast_mul, mul_one]
  -- `(2a)^n (n!)^{-1/ρ} ≤ exp((2a)^ρ)`
  have h4 : (2 * a) ^ n * (n.factorial : ℝ) ^ (s - 1) ≤ Real.exp ((2 * a) ^ rho δ) := by
    have h5 := Real.pow_div_factorial_le_exp ((2 * a) ^ rho δ) (by positivity) n
    have h6 : (2 * a) ^ n * (n.factorial : ℝ) ^ (s - 1) =
        (((2 * a) ^ rho δ) ^ n / n.factorial) ^ (1 / rho δ) := by
      rw [Real.div_rpow (by positivity) hf.le, ← Real.rpow_natCast ((2 * a) ^ rho δ) n,
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
      have e1 : rho δ * (n * (1 / rho δ)) = n := by field_simp
      have e2 : s - 1 = -(1 / rho δ) := by simp only [s]; rw [one_div_rho hδ]; ring
      rw [e1, e2, Real.rpow_neg hf.le, Real.rpow_natCast, ← div_eq_mul_inv]
    rw [h6]
    refine (Real.rpow_le_rpow (by positivity) h5 (by positivity)).trans ?_
    exact Real.rpow_le_self_of_one_le (Real.one_le_exp (by positivity))
      (by rw [div_le_one hσ0]; exact hσ)
  calc _ ≤ A ^ n * (Real.exp 1 ^ n * (n.factorial : ℝ) ^ s) * t ^ n / n.factorial := by gcongr
    _ = (1 / 2) ^ n * ((2 * a) ^ n * (n.factorial : ℝ) ^ (s - 1)) := by
        rw [Real.rpow_sub_one hf.ne']
        simp only [a, mul_pow, div_pow, one_pow]
        field_simp
    _ ≤ _ := by gcongr

/-- From the derivatives to the lines. -/
theorem lineL1_of_deriv (hδ : 0 < δ) (dF : Differentiable ℂ F)
    (h : ∀ n : ℕ, Integrable (iteratedDeriv n fun x : ℝ => F x) ∧
      ∫ x : ℝ, ‖iteratedDeriv n (fun x : ℝ => F x) x‖ ≤
        C ^ (n + 1) * (n : ℝ) ^ ((n : ℝ) / (1 + δ))) : ∃ C' : ℝ, 0 ≤ C' ∧ LineL1 F δ C' := by
  have hσ := one_le_rho hδ
  set A := |C|
  have hA : 0 ≤ A := abs_nonneg C
  refine ⟨2 * A + (2 * (Real.exp 1 * A)) ^ rho δ, by positivity, fun y => ?_⟩
  have hX := one_le_rpow_rho hδ y
  set X := (1 + |y|) ^ rho δ
  have h1 : ∀ n : ℕ, ∫⁻ x : ℝ, ‖(n.factorial : ℂ)⁻¹ * iteratedDeriv n F x * (y * I) ^ n‖ₑ ≤
      ENNReal.ofReal (A * Real.exp ((2 * (Real.exp 1 * A * |y|)) ^ rho δ) * (1 / 2) ^ n) := fun n => by
    obtain ⟨i1, i2⟩ := h n
    rw [iteratedDeriv_ofReal dF] at i1 i2
    have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    have e : ∀ x : ℝ, ‖(n.factorial : ℂ)⁻¹ * iteratedDeriv n F x * (y * I) ^ n‖ₑ =
        ENNReal.ofReal (|y| ^ n / n.factorial) * ‖iteratedDeriv n F x‖ₑ := fun x => by
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      simp only [norm_mul, norm_inv, norm_natCast, norm_pow, norm_real, norm_I, mul_one,
        Real.norm_eq_abs]
      field_simp
    simp only [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ofReal_integral_norm_eq_lintegral_eNorm i1,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 := taylor_term_le hδ hA (abs_nonneg y) n
    have h4 : C ^ (n + 1) ≤ A ^ (n + 1) := (le_abs_self _).trans_eq (abs_pow C _)
    calc _ ≤ |y| ^ n / n.factorial * (A ^ (n + 1) * (n : ℝ) ^ ((n : ℝ) / (1 + δ))) := by
          gcongr; exact i2.trans (by gcongr)
      _ = A * (A ^ n * (n : ℝ) ^ ((n : ℝ) / (1 + δ)) * |y| ^ n / n.factorial) := by
          rw [pow_succ]; ring
      _ ≤ A * ((1 / 2) ^ n * Real.exp ((2 * (Real.exp 1 * A * |y|)) ^ rho δ)) := by gcongr
      _ = _ := by ring
  have h2 : ∫⁻ u, ‖F (ln y u)‖ₑ ≤
      ENNReal.ofReal (2 * A * Real.exp ((2 * (Real.exp 1 * A * |y|)) ^ rho δ)) := by
    have e : ∀ u, F (ln y u) = ∑' n : ℕ, (n.factorial : ℂ)⁻¹ * iteratedDeriv n F u * (y * I) ^ n :=
      fun u => by
        rw [← taylorSeries_eq_of_entire' (u : ℂ) (ln y u) dF]
        simp only [ln, add_sub_cancel_left]
    calc _ ≤ ∫⁻ u : ℝ, ∑' n : ℕ, ‖(n.factorial : ℂ)⁻¹ * iteratedDeriv n F u * (y * I) ^ n‖ₑ :=
          lintegral_mono fun u => by rw [e]; exact eNorm_tsum_le_tsum_eNorm
      _ = ∑' n : ℕ, ∫⁻ u : ℝ, ‖(n.factorial : ℂ)⁻¹ * iteratedDeriv n F u * (y * I) ^ n‖ₑ := by
          refine lintegral_tsum fun n => Continuous.aemeasurable ?_
          exact ((continuous_const.mul ((differentiable_iteratedDeriv dF n).continuous.comp
            continuous_ofReal)).mul continuous_const).eNorm
      _ ≤ ∑' n : ℕ, ENNReal.ofReal
          (A * Real.exp ((2 * (Real.exp 1 * A * |y|)) ^ rho δ) * (1 / 2) ^ n) := tsum_le_tsum h1
      _ = _ := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
            (summable_geometric_two.mul_left _), tsum_mul_left, tsum_geometric_two]
          congr 1; ring
  obtain ⟨i1, i2⟩ := integral_norm_le_of_lintegral (dF.continuous.comp (continuous_ln y))
    (by positivity) h2
  refine ⟨i1, i2.trans ?_⟩
  refine le_trans ?_ (mul_exp_le (by positivity) hX)
  gcongr
  rw [← mul_assoc 2, Real.mul_rpow (by positivity) (abs_nonneg y)]
  gcongr
  exact Real.rpow_le_rpow (abs_nonneg y) (by linarith) (by linarith)

end RapidDecay
