module

public import RapidDecay.ContourShift
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# The mean value inequality over discs

An entire function that is integrable on horizontal lines, uniformly near a given line, is bounded
near that line.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set Metric

namespace RapidDecay

theorem circle_lintegral_ge {f : ℂ → ℂ} (hf : Differentiable ℂ f) (k : ℂ) (r : ℝ) :
    ENNReal.ofReal (2 * Real.pi) * ‖f k‖ₑ ≤
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, ‖f (k + Complex.polarCoord.symm (r, θ))‖ₑ := by
  have hp := Real.pi_pos
  have h1 : Real.circleAverage f k r = f k :=
    DiffContOnCl.circleAverage hf.diffContOnCl
  have hper : Function.Periodic (fun θ => f (circleMap k r θ)) (2 * Real.pi) := fun θ => by
    simp only [periodic_circleMap k r θ]
  have h2 : ∫ θ in (-Real.pi)..Real.pi, f (circleMap k r θ) = (2 * Real.pi : ℝ) • f k := by
    have := hper.intervalIntegral_add_eq (-Real.pi) 0
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at this
    rw [this, ← h1, Real.circleAverage, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  calc _ = ‖(2 * Real.pi : ℝ) • f k‖ₑ := by
        rw [eNorm_smul, Real.eNorm_eq_ofReal (by positivity)]
    _ ≤ ∫⁻ θ in Ioc (-Real.pi) Real.pi, ‖f (circleMap k r θ)‖ₑ := by
        rw [← h2, intervalIntegral.integral_of_le (by linarith)]
        exact eNorm_integral_le_lintegral_eNorm _
    _ = _ := by
        rw [setLIntegral_congr Ioo_ae_eq_Ioc.symm]
        congr 1; ext θ
        rw [Complex.polarCoord_symm_apply, circleMap, exp_mul_I]
        push_cast; rfl

theorem area_mean {f : ℂ → ℂ} (hf : Differentiable ℂ f) (k : ℂ) :
    ENNReal.ofReal Real.pi * ‖f k‖ₑ ≤ ∫⁻ z in ball 0 1, ‖f (k + z)‖ₑ := by
  have hp := Real.pi_pos
  rw [← lintegral_indicator measurableSet_ball, ← Complex.lintegral_comp_polarCoord_symm,
    polarCoord_target]
  have hm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 *
      ‖f (k + Complex.polarCoord.symm p)‖ₑ := by
    have : Continuous fun p : ℝ × ℝ => f (k + Complex.polarCoord.symm p) := by
      simp only [Complex.polarCoord_symm_apply]
      exact hf.continuous.comp (by fun_prop)
    exact (by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1).mul this.eNorm.measurable
  calc _ = ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r * (ENNReal.ofReal (2 * Real.pi) * ‖f k‖ₑ) := by
        rw [lintegral_mul_const _ (by fun_prop), ← mul_assoc]
        congr 1
        rw [← ofReal_integral_eq_lintegral_ofReal, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le zero_le_one, integral_id, ← ENNReal.ofReal_mul (by norm_num)]
        · congr 1; ring
        · exact (continuous_id.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioo_subset_Icc_self
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr using hr.1.le
    _ ≤ ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r *
        ∫⁻ θ in Ioo (-Real.pi) Real.pi, ‖f (k + Complex.polarCoord.symm (r, θ))‖ₑ := by
        gcongr with r
        exact circle_lintegral_ge hf k r
    _ = ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi, ENNReal.ofReal p.1 *
        ‖f (k + Complex.polarCoord.symm p)‖ₑ := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hm.aemeasurable]
        congr 1; ext r
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ _ := by
        rw [← lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
          ← lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioo)]
        refine lintegral_mono fun p => ?_
        by_cases h : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi
        · have h' : p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := ⟨h.1.1, h.2⟩
          have h'' : Complex.polarCoord.symm p ∈ ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos h.1.1]; exact h.1.2
          rw [indicator_of_mem h, indicator_of_mem h', indicator_of_mem h'', smul_eq_mul]
        · rw [indicator_of_notMem h]; exact zero_le

/-- The bound on an entire function by its integrals along the lines at distance at most one. -/
theorem norm_le_of_lines {f : ℂ → ℂ} (hf : Differentiable ℂ f) {k : ℂ} {M : ℝ} (M0 : 0 ≤ M)
    (h : ∀ y : ℝ, |y - k.im| ≤ 1 → Integrable (fun u => f (ln y u)) ∧ ∫ u, ‖f (ln y u)‖ ≤ M) :
    ‖f k‖ ≤ M := by
  have h1 : ∫⁻ z in ball 0 1, ‖f (k + z)‖ₑ ≤ ENNReal.ofReal (2 * M) := by
    calc _ ≤ ∫⁻ z in measurableEquivRealProd ⁻¹' (univ ×ˢ Icc (-1 : ℝ) 1), ‖f (k + z)‖ₑ := by
          refine lintegral_mono_set fun z hz => ⟨mem_univ _, ?_⟩
          exact abs_le.1 ((abs_im_le_norm z).trans (mem_ball_zero_iff.1 hz).le)
      _ = ∫⁻ p in univ ×ˢ Icc (-1 : ℝ) 1, ‖f (k + measurableEquivRealProd.symm p)‖ₑ := by
          rw [← volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
            measurableEquivRealProd.measurableEmbedding]
          simp
      _ = ∫⁻ y in Icc (-1 : ℝ) 1, ∫⁻ u, ‖f (k + ln y u)‖ₑ := by
          have hc : Continuous fun p : ℝ × ℝ => f (k + measurableEquivRealProd.symm p) := by
            have : (fun p : ℝ × ℝ => measurableEquivRealProd.symm p) =
                fun p => (p.1 : ℂ) + p.2 * I := by
              ext p; apply Complex.ext <;> simp
            have h2 : (fun p : ℝ × ℝ => f (k + measurableEquivRealProd.symm p)) =
                fun p => f (k + ((p.1 : ℂ) + p.2 * I)) := by
              ext p; exact congrArg (fun z => f (k + z)) (congrFun this p)
            rw [h2]; exact hf.continuous.comp (by fun_prop)
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
            lintegral_prod_symm _ hc.eNorm.measurable.aemeasurable]
          refine lintegral_congr fun y => lintegral_congr fun u => ?_
          congr 3
          apply Complex.ext <;> simp [ln]
      _ ≤ ∫⁻ _y in Icc (-1 : ℝ) 1, ENNReal.ofReal M := by
          refine setLIntegral_mono measurable_const fun y hy => ?_
          obtain ⟨i1, i2⟩ := h (k.im + y) (by simpa using abs_le.2 hy)
          have e : ∀ u, k + ln y u = ln (k.im + y) (u + k.re) := fun u => by
            apply Complex.ext <;> simp [ln, add_comm]
          simp only [e]
          rw [lintegral_add_right_eq_self (fun u => ‖f (ln (k.im + y) u)‖ₑ) k.re,
            ← ofReal_integral_norm_eq_lintegral_eNorm i1]
          exact ENNReal.ofReal_le_ofReal i2
      _ = _ := by
          rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul M0]; congr 1; ring
  have h2 := (area_mean hf k).trans h1
  rw [← ofReal_norm, ← ENNReal.ofReal_mul Real.pi_pos.le,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  have := Real.pi_gt_three
  nlinarith [norm_nonneg (f k)]

end RapidDecay
