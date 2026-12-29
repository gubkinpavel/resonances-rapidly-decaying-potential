module

public import RapidDecay.InterpCut

/-!
# The target function of the interpolation problem
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Complex Set Topology Metric
open scoped ComplexConjugate

namespace RapidDecay

variable {η a r : ℝ}

/-- The quotient `Im k / h(Re k)`. -/
def quo (η a : ℝ) (k : ℂ) : ℝ := k.im / hgt η a k.re

theorem hgt_pos (hη : 0 < η) (ha : 0 ≤ a) (u : ℝ) : 0 < hgt η a u := hη.trans_le (le_hgt hη.le ha u)

theorem quo_contDiff (hη : 0 < η) (ha : 0 ≤ a) : ContDiff ℝ 2 (quo η a) :=
  imCLM.contDiff.div ((hgt_contDiff η a).comp reCLM.contDiff) fun k => (hgt_pos hη ha _).ne'

/-- The target function. -/
def tgt (η a r : ℝ) (k : ℂ) : ℂ := -(2 * I * k) * (osgn (quo η a k) : ℂ) - (bmp r k : ℂ)

theorem tgt_contDiff (hη : 0 < η) (ha : 0 ≤ a) (r : ℝ) : ContDiff ℝ 2 (tgt η a r) :=
  ((contDiff_const.mul contDiff_id).neg.mul
    (ofRealCLM.contDiff.comp (osgn_contDiff.comp (quo_contDiff hη ha)))).sub
    (ofRealCLM.contDiff.comp (bmp_contDiff r))

theorem tgt_lower (hη : 0 < η) (ha : 0 ≤ a) (hr : 0 < r) (hrη : 4 * r ≤ η) {k : ℂ}
    (h : 7 / 10 * hgt η a k.re ≤ -k.im) : tgt η a r k = 2 * I * k := by
  have h0 := hgt_pos hη ha k.re
  have h1 : quo η a k ≤ -(7 / 10) := by
    rw [quo, div_le_iff₀ h0]; linarith
  have h2 : 2 * r ≤ ‖k‖ := by
    have := abs_im_le_norm k
    have h3 := le_hgt hη.le ha k.re
    linarith [neg_abs_le k.im]
  rw [tgt, osgn_neg_one h1, bmp_zero hr h2]
  push_cast; ring

theorem tgt_upper (hη : 0 < η) (ha : 0 ≤ a) (hr : 0 < r) (hrη : 4 * r ≤ η) {k : ℂ}
    (h : 7 / 10 * hgt η a k.re ≤ k.im) : tgt η a r k = -(2 * I * k) := by
  have h0 := hgt_pos hη ha k.re
  have h1 : 7 / 10 ≤ quo η a k := by
    rw [quo, le_div_iff₀ h0]; linarith
  have h2 : 2 * r ≤ ‖k‖ := by
    have := abs_im_le_norm k
    have h3 := le_hgt hη.le ha k.re
    linarith [le_abs_self k.im]
  rw [tgt, osgn_one h1, bmp_zero hr h2]
  push_cast; ring

theorem tgt_strip (hη : 0 < η) (ha : 0 ≤ a) {k : ℂ}
    (h : |k.im| ≤ 1 / 2 * hgt η a k.re) : tgt η a r k = -(bmp r k : ℂ) := by
  have h0 := hgt_pos hη ha k.re
  have h1 : |quo η a k| ≤ 1 / 2 := by
    rw [quo, abs_div, abs_of_pos h0, div_le_iff₀ h0]; exact h
  rw [tgt, osgn_zero h1]
  push_cast; ring

theorem tgt_zero (hη : 0 < η) (ha : 0 ≤ a) (hr : 0 < r) (hrη : 4 * r ≤ η) {k : ℂ} (h : ‖k‖ ≤ r) :
    tgt η a r k = -1 := by
  have h3 := le_hgt hη.le ha k.re
  rw [tgt_strip hη ha ((abs_im_le_norm k).trans (by linarith)), bmp_one hr h]
  simp

/-- The size of the target function. -/
theorem norm_tgt_le (η a r : ℝ) (k : ℂ) : ‖tgt η a r k‖ ≤ 2 * ‖k‖ + 1 := by
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_neg, norm_mul, norm_mul, norm_I, norm_real, Complex.norm_ofNat, mul_one]
    exact mul_le_of_le_one_right (by positivity) (abs_osgn_le _)
  · rw [norm_real, Real.norm_of_nonneg (bmp_mem r k).1]; exact (bmp_mem r k).2

/-- `∂̄` of a function that is analytic near a point. -/
theorem dbar_eq_zero {T f : ℂ → ℂ} {k : ℂ} (h : T =ᶠ[𝓝 k] f) (hf : DifferentiableAt ℂ f k) :
    dbar T k = 0 := by
  have h1 : fderiv ℝ T k = fderiv ℝ f k := h.fderiv_eq
  have h2 := (differentiableAt_complex_iff_differentiableAt_real.1 hf).2
  rw [dbar, Dv, Dv, h1, h2, smul_eq_mul, ← mul_assoc, I_mul_I]
  ring

/-- The support of `∂̄` of the target function. -/
theorem dbar_tgt_zero (hη : 0 < η) (ha : 0 ≤ a) (hr : 0 < r) (hrη : 4 * r ≤ η) {k : ℂ}
    (h : dbar (tgt η a r) k ≠ 0) :
    (1 / 2 * hgt η a k.re ≤ |k.im| ∧ |k.im| ≤ 7 / 10 * hgt η a k.re) ∨
      (r ≤ ‖k‖ ∧ ‖k‖ ≤ 2 * r) := by
  have ch : Continuous fun k : ℂ => hgt η a k.re :=
    ((hgt_contDiff η a).continuous).comp continuous_re
  by_contra hc
  rw [not_or, not_and_or, not_and_or] at hc
  simp only [not_le] at hc
  obtain ⟨h1, h2⟩ := hc
  refine h ?_
  rcases h1 with h1 | h1
  · have e1 : ∀ᶠ z : ℂ in 𝓝 k, |z.im| < 1 / 2 * hgt η a z.re :=
      (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds h1
    rcases h2 with h2 | h2
    · refine dbar_eq_zero (f := fun _ => -1) ?_ (by fun_prop)
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h2] with z hz
      exact tgt_zero hη ha hr hrη (le_of_lt hz)
    · refine dbar_eq_zero (f := fun _ => 0) ?_ (by fun_prop)
      filter_upwards [e1, (isOpen_lt continuous_const continuous_norm).mem_nhds h2] with z h3 h4
      rw [tgt_strip hη ha h3.le, bmp_zero hr (le_of_lt h4)]; simp
  · rcases lt_abs.1 h1 with h3 | h3
    · refine dbar_eq_zero (f := fun k => -(2 * I * k)) ?_ (by fun_prop)
      filter_upwards [(isOpen_lt (by fun_prop : Continuous fun z : ℂ => 7 / 10 * hgt η a z.re)
        continuous_im).mem_nhds h3] with z hz
      exact tgt_upper hη ha hr hrη (le_of_lt hz)
    · refine dbar_eq_zero (f := fun k => 2 * I * k) ?_ (by fun_prop)
      filter_upwards [(isOpen_lt (by fun_prop : Continuous fun z : ℂ => 7 / 10 * hgt η a z.re)
        continuous_im.neg).mem_nhds h3] with z hz
      exact tgt_lower hη ha hr hrη (le_of_lt hz)

/-- Derivatives of the quotient. -/
theorem Dv_quo (hη : 0 < η) (ha : 0 ≤ a) (v k : ℂ) : Dv v (quo η a) k =
    (v.im * hgt η a k.re - k.im * (deriv (hgt η a) k.re * v.re)) / hgt η a k.re ^ 2 := by
  refine Dv_eq (((quo_contDiff hη ha).differentiable (by norm_num)) k) ?_
  have h1 : HasDerivAt (fun t : ℝ => k.im + t * v.im) v.im 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.im).const_add k.im
  have h2 : HasDerivAt (fun t : ℝ => k.re + t * v.re) v.re 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.re).const_add k.re
  have h3 : HasDerivAt (hgt η a) (deriv (hgt η a) k.re) (k.re + 0 * v.re) := by
    rw [zero_mul, add_zero]
    exact (((hgt_contDiff η a).differentiable (by norm_num)) k.re).hasDerivAt
  have h4 := h1.div (h3.comp (0 : ℝ) h2) (by
    simpa using (hgt_pos hη ha k.re).ne')
  refine (h4.congr_of_eventuallyEq (.of_forall fun t => ?_)).congr_deriv ?_
  · simp [quo]
  · simp

/-- The size of `∂̄` of the target function. -/
theorem dbar_tgt_le (hη : 0 < η) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖dbar (tgt η a r) k‖ ≤ C * (1 + ‖k‖) := by
  obtain ⟨D, D0, hD, hD0⟩ := osgn_deriv
  have cb : ∀ v, ∃ C, ∀ k, ‖Dv v (bmp r) k‖ ≤ C := fun v =>
    (Dv_continuous ((bmp_contDiff r).of_le (by norm_num)) v).bounded_above_of_compact_support
      (Dv_support (bmp_support hr) v)
  obtain ⟨C₁, hC₁⟩ := cb 1
  obtain ⟨C₂, hC₂⟩ := cb I
  have C₁0 : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0)
  have C₂0 : 0 ≤ C₂ := (norm_nonneg _).trans (hC₂ 0)
  -- the derivative of the step
  have hq : ∀ v k, ‖v‖ ≤ 1 → |deriv osgn (quo η a k) * Dv v (quo η a) k| ≤ D * (1 / η + 1) := by
    intro v k hv
    rcases le_or_gt |quo η a k| (7 / 10) with h | h
    · rw [abs_mul]
      refine mul_le_mul (hD _) ?_ (abs_nonneg _) D0
      have h0 := hgt_pos hη ha k.re
      have h1 := le_hgt hη.le ha k.re
      rw [quo, abs_div, abs_of_pos h0, div_le_iff₀ h0] at h
      rw [Dv_quo hη ha, abs_div, abs_of_pos (by positivity : 0 < hgt η a k.re ^ 2),
        div_le_iff₀ (by positivity)]
      have h2 := abs_deriv_hgt_le (a := a) hη.le ha ha1 k.re
      have v1 := (abs_im_le_norm v).trans hv
      have v2 := (abs_re_le_norm v).trans hv
      set H := hgt η a k.re
      have a1 : |v.im * H| ≤ H := by
        rw [abs_mul, abs_of_pos h0]; exact mul_le_of_le_one_left h0.le v1
      have a2 : |k.im * (deriv (hgt η a) k.re * v.re)| ≤ H * H := by
        rw [abs_mul, abs_mul]
        have : |deriv (hgt η a) k.re| * |v.re| ≤ H :=
          (mul_le_of_le_one_right (abs_nonneg _) v2).trans (h2.trans h1)
        exact mul_le_mul (h.trans (by linarith)) this (by positivity) h0.le
      have a3 : H ≤ 1 / η * H ^ 2 := by
        rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hη]; nlinarith
      calc _ ≤ |v.im * H| + |k.im * (deriv (hgt η a) k.re * v.re)| := abs_sub _ _
        _ ≤ 1 / η * H ^ 2 + H * H := by linarith
        _ = _ := by ring
    · rw [hD0 _ h, zero_mul, abs_zero]; positivity
  set E := D * (1 / η + 1) with hE
  have E0 : 0 ≤ E := by positivity
  refine ⟨4 * E + C₁ + C₂, by positivity, fun k => ?_⟩
  have dq := (((quo_contDiff hη ha).differentiable (by norm_num)) k).hasFDerivAt
  have d1 := ((osgn_contDiff.differentiable (by norm_num)) (quo η a k)).hasDerivAt
  have d2 : HasFDerivAt (fun k => (osgn (quo η a k) : ℂ)) (ofRealCLM.comp
      (deriv osgn (quo η a k) • fderiv ℝ (quo η a) k)) k :=
    ofRealCLM.hasFDerivAt.comp k (d1.comp_hasFDerivAt k dq)
  have d3 : HasFDerivAt (fun k => (bmp r k : ℂ)) (ofRealCLM.comp (fderiv ℝ (bmp r) k)) k :=
    ofRealCLM.hasFDerivAt.comp k ((((bmp_contDiff r).differentiable (by norm_num)) k).hasFDerivAt)
  have d4 : HasFDerivAt (fun k : ℂ => -(2 * I * k)) (-((2 * I) • ContinuousLinearMap.id ℝ ℂ)) k :=
    ((hasFDerivAt_id (𝕜 := ℝ) k).const_mul (2 * I)).neg
  have e : ∀ v, Dv v (tgt η a r) k = -(2 * I * k) *
      ((deriv osgn (quo η a k) * Dv v (quo η a) k : ℝ) : ℂ) - 2 * I * v * (osgn (quo η a k) : ℂ) -
        ((Dv v (bmp r) k : ℝ) : ℂ) := fun v => by
    have := ((d4.fun_mul d2).fun_sub d3).fderiv
    rw [Dv, show tgt η a r = fun k => -(2 * I * k) * (osgn (quo η a k) : ℂ) - (bmp r k : ℂ) from rfl,
      this]
    simp [Dv]; ring
  have e2 : dbar (tgt η a r) k = -(2 * I * k) * (((deriv osgn (quo η a k) * Dv 1 (quo η a) k : ℝ) : ℂ)
      + I * ((deriv osgn (quo η a k) * Dv I (quo η a) k : ℝ) : ℂ)) -
        (((Dv 1 (bmp r) k : ℝ) : ℂ) + I * ((Dv I (bmp r) k : ℝ) : ℂ)) := by
    rw [dbar, e, e]
    linear_combination (-(2 * I * (osgn (quo η a k) : ℂ))) * I_sq
  rw [e2]
  have n0 := norm_nonneg k
  have s1 : ‖((deriv osgn (quo η a k) * Dv 1 (quo η a) k : ℝ) : ℂ) +
      I * ((deriv osgn (quo η a k) * Dv I (quo η a) k : ℝ) : ℂ)‖ ≤ E + E := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_real]; exact hq 1 k (by simp)
    · rw [norm_mul, norm_I, one_mul, norm_real]; exact hq I k (by simp)
  have s2 : ‖((Dv 1 (bmp r) k : ℝ) : ℂ) + I * ((Dv I (bmp r) k : ℝ) : ℂ)‖ ≤ C₁ + C₂ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_real]; exact hC₁ k
    · rw [norm_mul, norm_I, one_mul, norm_real]; exact hC₂ k
  calc _ ≤ 2 * ‖k‖ * (E + E) + (C₁ + C₂) := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ s2)
        rw [norm_mul, norm_neg, norm_mul, norm_mul, norm_I, Complex.norm_ofNat, mul_one]
        exact mul_le_mul_of_nonneg_left s1 (by positivity)
    _ ≤ _ := by nlinarith

end RapidDecay
