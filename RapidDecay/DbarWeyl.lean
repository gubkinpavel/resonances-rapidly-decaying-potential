module

public import RapidDecay.DbarId
public import RapidDecay.AreaMean
public import RapidDecay.MontelEntire
public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Weak solutions of the Cauchy-Riemann equation

A locally integrable function `B` with `∫ B (∂₁ + i∂₂)η = 0` for all test functions `η` coincides
almost everywhere with an entire function.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Complex Set Topology Metric
open scoped ComplexConjugate Convolution

namespace RapidDecay

variable {B : ℂ → ℂ}

/-- The mollified function. -/
def moll (ρ : ContDiffBump (0 : ℂ)) (B : ℂ → ℂ) : ℂ → ℂ :=
  (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] B : ℂ → ℂ)

theorem moll_differentiable (hB : LocallyIntegrable B)
    (h : ∀ η : ℂ → ℂ, ContDiff ℝ 2 η → HasCompactSupport η →
      ∫ k, B k * (Dv 1 η k + I * Dv I η k) = 0) (ρ : ContDiffBump (0 : ℂ)) :
    Differentiable ℂ (moll ρ B) := by
  intro x
  set r : ℂ → ℝ := ρ.normed volume with hr
  have sr : ContDiff ℝ 2 r := ρ.contDiff_normed
  have cr : HasCompactSupport r := ρ.hasCompactSupport_normed
  have cd : Continuous (fderiv ℝ r) := (sr.fderiv_right (m := 1) (by norm_num)).continuous
  have h1 := cr.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ).flip hB
    (sr.of_le (by norm_num)) x
  have e0 : moll ρ B = (B ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] r) :=
    (convolution_flip _).symm
  rw [← e0] at h1
  refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨h1.differentiableAt, ?_⟩
  have e : ∀ v, fderiv ℝ (moll ρ B) x v = ∫ t, ((Dv v r (x - t) : ℝ) : ℂ) * B t := fun v => by
    rw [h1.fderiv, convolution_precompR_apply _ hB (cr.fderiv ℝ) cd]
    exact integral_congr_ae (.of_forall fun t => real_smul)
  set η : ℂ → ℂ := fun s => (r (x - s) : ℂ) with hη
  have sη : ContDiff ℝ 2 η :=
    ofRealCLM.contDiff.comp (sr.comp (contDiff_const.sub contDiff_id))
  have cη : HasCompactSupport η := by
    have h2 : HasCompactSupport fun s => r (x - s) :=
      cr.comp_homeomorph (Homeomorph.subLeft x)
    exact h2.comp_left (g := fun t : ℝ => (t : ℂ)) rfl
  have dη : ∀ v s, Dv v η s = -((Dv v r (x - s) : ℝ) : ℂ) := fun v s => by
    have a := ((sr.differentiable (by norm_num)) (x - s)).hasFDerivAt
    have b : HasFDerivAt (fun s : ℂ => x - s) (-ContinuousLinearMap.id ℝ ℂ) s := by
      simpa using (hasFDerivAt_id (𝕜 := ℝ) s).const_sub x
    have := (ofRealCLM.hasFDerivAt.comp s (a.comp s b)).fderiv
    change fderiv ℝ (⇑ofRealCLM ∘ r ∘ fun s => x - s) s v = _
    rw [this]
    simp [Dv]
  have ci : ∀ v, Integrable fun t => ((Dv v r (x - t) : ℝ) : ℂ) * B t := fun v => by
    have h2 : Continuous fun t => Dv v r (x - t) :=
      (Dv_continuous (sr.of_le (by norm_num)) v).comp (continuous_const.sub continuous_id)
    have h3 : HasCompactSupport fun t => Dv v r (x - t) :=
      (Dv_support cr v).comp_homeomorph (Homeomorph.subLeft x)
    exact (hB.integrable_smul_left_of_hasCompactSupport h2 h3).congr
      (.of_forall fun t => real_smul)
  have h2 := h η sη cη
  simp only [dη] at h2
  have h3 : ∫ k, B k * (-((Dv 1 r (x - k) : ℝ) : ℂ) + I * -((Dv I r (x - k) : ℝ) : ℂ)) =
      -((∫ t, ((Dv 1 r (x - t) : ℝ) : ℂ) * B t) + I * ∫ t, ((Dv I r (x - t) : ℝ) : ℂ) * B t) := by
    rw [← integral_const_mul, ← integral_add (ci 1) ((ci I).const_mul I), ← integral_neg]
    refine integral_congr_ae (.of_forall fun k => ?_)
    simp only
    ring
  rw [h3, neg_eq_zero] at h2
  rw [e, e, smul_eq_mul]
  linear_combination (-I) * h2 + (∫ t, ((Dv I r (x - t) : ℝ) : ℂ) * B t) * I_sq

/-- Uniform bounds of the mollified functions. -/
theorem moll_bound (hB : LocallyIntegrable B) {ρ : ContDiffBump (0 : ℂ)} (hρ : ρ.rOut ≤ 1)
    (hd : Differentiable ℂ (moll ρ B)) {R : ℝ} {k : ℂ} (hk : ‖k‖ ≤ R) :
    ENNReal.ofReal Real.pi * ‖moll ρ B k‖ₑ ≤ ∫⁻ z in ball 0 (R + 2), ‖B z‖ₑ := by
  refine (area_mean hd k).trans ?_
  set r : ℂ → ℝ := ρ.normed volume with hr
  have r0 : ∀ t, 0 ≤ r t := ρ.nonneg_normed
  have mr : Measurable r := (ρ.contDiff_normed (n := 0)).continuous.measurable
  have h1 : ∀ z, ‖moll ρ B (k + z)‖ₑ ≤ ∫⁻ t, ENNReal.ofReal (r t) * ‖B (k + z - t)‖ₑ := fun z => by
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun t => ?_)
    change ‖r t • B (k + z - t)‖ₑ ≤ _
    rw [eNorm_smul, Real.eNorm_eq_ofReal (r0 t)]
  have mB : AEMeasurable (fun p : ℂ × ℂ => ENNReal.ofReal (r p.2) * ‖B (k + p.1 - p.2)‖ₑ)
      ((volume.restrict (ball 0 1)).prod volume) := by
    refine (mr.comp measurable_snd).ennreal_ofReal.aemeasurable.mul ?_
    have hq : QuasiMeasurePreserving (fun p : ℂ × ℂ => k + p.1 - p.2)
        ((volume : Measure ℂ).prod volume) volume := by
      have h2 := (measurePreserving_add_left volume k).quasiMeasurePreserving.comp
        (quasiMeasurePreserving_sub (volume : Measure ℂ) volume)
      have h3 : (fun p : ℂ × ℂ => k + p.1 - p.2) = (k + ·) ∘ fun p : ℂ × ℂ => p.1 - p.2 := by
        funext p; simp [add_sub_assoc]
      rw [h3]; exact h2
    have := (hB.aestronglyMeasurable.comp_quasiMeasurePreserving hq).eNorm
    exact this.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  calc ∫⁻ z in ball 0 1, ‖moll ρ B (k + z)‖ₑ
      ≤ ∫⁻ z in ball 0 1, ∫⁻ t, ENNReal.ofReal (r t) * ‖B (k + z - t)‖ₑ :=
        lintegral_mono fun z => h1 z
    _ = ∫⁻ t, ∫⁻ z in ball 0 1, ENNReal.ofReal (r t) * ‖B (k + z - t)‖ₑ :=
        lintegral_lintegral_swap mB
    _ ≤ ∫⁻ t, ENNReal.ofReal (r t) * ∫⁻ z in ball 0 (R + 2), ‖B z‖ₑ := by
        refine lintegral_mono fun t => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rcases le_or_gt 1 ‖t‖ with ht | ht
        · have : r t = 0 := by
            have h2 : t ∉ Function.support r := by
              rw [hr, ρ.support_normed_eq]
              simpa using hρ.trans ht
            simpa using h2
          simp [this]
        · refine mul_le_mul_right ?_ _
          have e : ∫⁻ z in ball 0 1, ‖B (k + z - t)‖ₑ =
              ∫⁻ z, (ball (0 : ℂ) 1).indicator (fun _ => 1) (z - (k - t)) * ‖B z‖ₑ := by
            rw [← lintegral_indicator measurableSet_ball, ← lintegral_add_right_eq_self (fun z =>
              (ball (0 : ℂ) 1).indicator (fun _ => (1 : ENNReal)) (z - (k - t)) * ‖B z‖ₑ) (k - t)]
            refine lintegral_congr fun z => ?_
            rw [add_sub_cancel_right]
            by_cases hz : z ∈ ball (0 : ℂ) 1
            · rw [indicator_of_mem hz, indicator_of_mem hz, one_mul]
              congr 2; ring
            · rw [indicator_of_notMem hz, indicator_of_notMem hz, zero_mul]
          rw [e, ← lintegral_indicator measurableSet_ball]
          refine lintegral_mono fun z => ?_
          by_cases hz : z - (k - t) ∈ ball (0 : ℂ) 1
          · rw [indicator_of_mem hz, one_mul, indicator_of_mem]
            rw [mem_ball_zero_iff] at hz ⊢
            calc ‖z‖ = ‖(z - (k - t)) + k - t‖ := by congr 1; ring
              _ ≤ ‖z - (k - t)‖ + ‖k‖ + ‖t‖ :=
                (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
              _ < R + 2 := by linarith
          · rw [indicator_of_notMem hz, zero_mul]; exact zero_le
    _ = _ := by
        rw [lintegral_mul_const _ mr.ennreal_ofReal,
          ← ofReal_integral_eq_lintegral_ofReal ρ.integrable_normed (.of_forall r0),
          ρ.integral_normed, ENNReal.ofReal_one, one_mul]

/-- **Weyl's lemma** for the Cauchy-Riemann equation. -/
theorem weyl_dbar (hB : LocallyIntegrable B)
    (h : ∀ η : ℂ → ℂ, ContDiff ℝ 2 η → HasCompactSupport η →
      ∫ k, B k * (Dv 1 η k + I * Dv I η k) = 0) :
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧ B =ᵐ[volume] Z := by
  set ρ : ℕ → ContDiffBump (0 : ℂ) := fun n =>
    ⟨1 / (n + 2), 2 / (n + 2), by positivity, by gcongr; norm_num⟩ with hρ
  have h1 : ∀ n, (ρ n).rOut ≤ 1 := fun n => by
    change (2 : ℝ) / (n + 2) ≤ 1
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hd := fun n => moll_differentiable hB h (ρ n)
  have fin : ∀ R : ℝ, ∫⁻ z in ball 0 R, ‖B z‖ₑ < ⊤ := fun R =>
    ((hB.integrableOn_isCompact (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall).2
  obtain ⟨φ, Z, hφ, dZ, hZ⟩ := montel_entire (fun n => moll (ρ n) B) fun m =>
    ⟨(∫⁻ z in ball 0 ((m : ℝ) + 2), ‖B z‖ₑ).toReal, .of_forall fun n =>
      ⟨(hd n).differentiableOn, fun z hz => by
        have h2 := moll_bound hB (h1 n) (hd n) hz
        have h3 : ‖moll (ρ n) B z‖ₑ ≤ ENNReal.ofReal Real.pi * ‖moll (ρ n) B z‖ₑ :=
          le_mul_of_one_le_left' (by
            rw [ENNReal.one_le_ofReal]; linarith [Real.pi_gt_three])
        rw [← toReal_eNorm]
        exact ENNReal.toReal_mono (fin _).ne (h3.trans h2)⟩⟩
  refine ⟨Z, dZ, ?_⟩
  have t : Tendsto (fun n => (ρ n).rOut) atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => (2 : ℝ) / (n + 2)) atTop (𝓝 0)
    exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h4 := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (φ := ρ) (K := 2) t
    (.of_forall fun n => by change (2 : ℝ) / (n + 2) ≤ 2 * (1 / (n + 2)); rw [mul_one_div]) hB
  filter_upwards [h4] with x hx
  exact tendsto_nhds_unique (hx.comp hφ.tendsto_atTop) (hZ x)

end RapidDecay
