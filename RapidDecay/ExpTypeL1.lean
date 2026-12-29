module

public import RapidDecay.HolomorphicIntegral
public import RapidDecay.HalfPlaneZeros
public import RapidDecay.Realize

/-!
# Entire functions of exponential type integrable on the real line

If `H` has exponential type `A` and `H ∈ L¹(ℝ)`, then `∫ |H(u + iy)| du ≤ ‖H‖₁ e^{A|y|}`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate ENNReal
open MeasureTheory Filter Topology Complex Set Metric

namespace RapidDecay

variable {H : ℂ → ℂ} {φ : ℝ → ℂ} {A B N : ℝ}

theorem differentiable_conv (dH : Differentiable ℂ H) (hφ : Measurable φ)
    (hM : ∀ t, ‖φ t‖ ≤ 1) (hN : ∀ t, t ∉ Icc (-N) N → φ t = 0) :
    Differentiable ℂ fun ζ => ∫ t : ℝ, H (ζ + t) * φ t := by
  have hc := dH.continuous
  rw [← differentiableOn_univ]
  refine differentiableOn_integral isOpen_univ (fun ζ _ => ?_) (fun t => ?_) fun ζ₀ _ => ?_
  · exact ((hc.comp (by fun_prop : Continuous fun t : ℝ => ζ + t)).measurable.mul
      hφ).aestronglyMeasurable
  · exact ((dH.comp (by fun_prop : Differentiable ℂ fun ζ : ℂ => ζ + t)).mul
      (differentiable_const _)).differentiableOn
  · obtain ⟨M, hM'⟩ := ((isCompact_closedBall ζ₀ 1).prod
      (isCompact_Icc (a := -N) (b := N))).exists_bound_of_continuousOn
      (hc.comp (by fun_prop : Continuous fun p : ℂ × ℝ => p.1 + p.2)).continuousOn
    refine ⟨1, one_pos, (Icc (-N) N).indicator fun _ => |M| * 1, ?_, fun ζ hζ t => ?_⟩
    · exact (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
    · by_cases ht : t ∈ Icc (-N) N
      · rw [indicator_of_mem ht, norm_mul]
        gcongr
        · exact (hM' (ζ, t) ⟨Metric.ball_subset_closedBall hζ, ht⟩).trans (le_abs_self M)
        · exact hM t
      · rw [indicator_of_notMem ht, hN t ht, mul_zero, norm_zero]

/-- The integral over a segment of a horizontal line. -/
theorem segment_L1 (dH : Differentiable ℂ H) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hg : ∀ k, ‖H k‖ ≤ B * Real.exp (A * ‖k‖)) (hi : Integrable fun x : ℝ => ‖H x‖) {y : ℝ}
    (hy : 0 ≤ y) (hN0 : 0 ≤ N) :
    ∫ t in Icc (-N) N, ‖H (ln y t)‖ ≤ (∫ x : ℝ, ‖H x‖) * Real.exp (A * y) := by
  have hc := dH.continuous
  have cl : Continuous fun t : ℝ => H (ln y t) := hc.comp (by unfold ln; fun_prop)
  set φ : ℝ → ℂ := (Icc (-N) N).indicator fun t => conj (H (ln y t)) / ‖H (ln y t)‖
  have hφ : Measurable φ := (((continuous_conj.comp cl).measurable).div
    (continuous_ofReal.comp cl.norm).measurable).indicator measurableSet_Icc
  have hM : ∀ t, ‖φ t‖ ≤ 1 := fun t => by
    by_cases ht : t ∈ Icc (-N) N
    · simp only [φ, indicator_of_mem ht, norm_div, RCLike.norm_conj, norm_real, norm_norm]
      exact div_self_le_one _
    · simp [φ, indicator_of_notMem ht]
  have hN : ∀ t, t ∉ Icc (-N) N → φ t = 0 := fun t ht => indicator_of_notMem ht _
  set h : ℂ → ℂ := fun ζ => ∫ t : ℝ, H (ζ + t) * φ t
  have dh : Differentiable ℂ h := differentiable_conv dH hφ hM hN
  have h1 : ∀ k : ℂ, ‖h k‖ ≤ (2 * N * (B * Real.exp (A * N))) * Real.exp (A * ‖k‖) := fun k => by
    have hb : ∀ t : ℝ, ‖H (k + t) * φ t‖ ≤
        (Icc (-N) N).indicator (fun _ => B * Real.exp (A * N) * Real.exp (A * ‖k‖)) t := fun t => by
      by_cases ht : t ∈ Icc (-N) N
      · rw [indicator_of_mem ht, norm_mul]
        refine (mul_le_of_le_one_right (norm_nonneg _) (hM t)).trans ((hg _).trans ?_)
        rw [mul_assoc, ← Real.exp_add]
        gcongr
        have h2 := norm_add_le k (t : ℂ)
        rw [norm_real, Real.norm_eq_abs] at h2
        nlinarith [abs_le.2 ht]
      · rw [indicator_of_notMem ht, hN t ht, mul_zero, norm_zero]
    refine (norm_integral_le_of_norm_le ((integrable_indicator_iff measurableSet_Icc).2
      (integrableOn_const (by simp))) (Eventually.of_forall hb)).trans (le_of_eq ?_)
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, Measure.real,
      Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  have h2 : ∀ u : ℝ, ‖h u‖ ≤ ∫ x : ℝ, ‖H x‖ := fun u => by
    have h3 := hi.comp_add_left u
    calc _ ≤ ∫ t : ℝ, ‖H ((u + t : ℝ) : ℂ)‖ := by
          refine norm_integral_le_of_norm_le h3 (Eventually.of_forall fun t => ?_)
          rw [norm_mul, ofReal_add]
          exact mul_le_of_le_one_right (norm_nonneg _) (hM t)
      _ = _ := integral_add_left_eq_self (fun x : ℝ => ‖H x‖) u
  have h3 := halfPlane_bound_sharp dh hA (by positivity) (fun k _ => h1 k) h2 (y * I) (by simpa using hy)
  have e : h (y * I) = ((∫ t in Icc (-N) N, ‖H (ln y t)‖ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    beta_reduce
    rw [show (y : ℂ) * I + t = ln y t by unfold ln; ring]
    by_cases ht : t ∈ Icc (-N) N
    · simp only [φ, indicator_of_mem ht]
      rcases eq_or_ne (H (ln y t)) 0 with h0 | h0
      · simp [h0]
      · have h4 : (‖H (ln y t)‖ : ℂ) ≠ 0 := by simpa using h0
        rw [mul_div_assoc', mul_conj, normSq_eq_norm_sq, div_eq_iff h4]
        push_cast; ring
    · simp only [φ, indicator_of_notMem ht, mul_zero]
  rw [e, norm_real, Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at h3
  simpa using h3

/-- **Exponential type and integrability on the real line.** -/
theorem lineL1_of_expType {δ : ℝ} (hδ : 0 < δ) (dH : Differentiable ℂ H) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hg : ∀ k, ‖H k‖ ≤ B * Real.exp (A * ‖k‖)) (hi : Integrable fun x : ℝ => ‖H x‖) :
    ∃ C : ℝ, 0 ≤ C ∧ LineL1 H δ C := by
  set J := ∫ x : ℝ, ‖H x‖
  have hJ : 0 ≤ J := integral_nonneg fun _ => norm_nonneg _
  refine ⟨A + J, by positivity, fun y => ?_⟩
  have cl : Continuous fun t : ℝ => H (ln y t) := dH.continuous.comp (by unfold ln; fun_prop)
  have key : ∀ n : ℕ, ∫ t in Icc (-(n : ℝ)) n, ‖H (ln y t)‖ ≤ J * Real.exp (A * |y|) := fun n => by
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]; exact segment_L1 dH hA hB hg hi hy n.cast_nonneg
    · have h1 := segment_L1 (H := fun k => H (-k)) (N := n) (dH.comp differentiable_neg) hA hB
        (fun k => by simpa using hg (-k)) (by simpa using hi.comp_neg) (neg_nonneg.2 hy) n.cast_nonneg
      have e1 : ∫ x : ℝ, ‖H (-(x : ℂ))‖ = J := by
        simpa using integral_neg_eq_self (fun x : ℝ => ‖H x‖) volume
      have e2 : ∫ t in Icc (-(n : ℝ)) n, ‖H (-(ln (-y) t))‖ =
          ∫ t in Icc (-(n : ℝ)) n, ‖H (ln y t)‖ := by
        rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc,
          ← integral_neg_eq_self]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        have e3 : -(ln (-y) (-t)) = ln y t := by unfold ln; push_cast; ring
        by_cases ht : t ∈ Icc (-(n : ℝ)) n
        · have ht' : -t ∈ Icc (-(n : ℝ)) n := ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩
          simp only [indicator_of_mem ht, indicator_of_mem ht', e3]
        · have ht' : -t ∉ Icc (-(n : ℝ)) n := fun h => ht ⟨neg_le.1 h.2, neg_le_neg_iff.1 h.1⟩
          simp only [indicator_of_notMem ht, indicator_of_notMem ht']
      rw [e1, e2] at h1
      rwa [abs_of_nonpos hy]
  have hcov : AECover (volume : Measure ℝ) atTop fun n : ℕ => Icc (-(n : ℝ)) n :=
    aecover_Icc (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      tendsto_natCast_atTop_atTop
  have h1 : Integrable fun u => H (ln y u) :=
    hcov.integrable_of_integral_norm_bounded (J * Real.exp (A * |y|))
      (fun n => cl.continuousOn.integrableOn_Icc) (Eventually.of_forall key)
  refine ⟨h1, (le_of_tendsto (hcov.integral_tendsto_of_countably_generated h1.norm)
    (Eventually.of_forall key)).trans ?_⟩
  have h2 : 1 + |y| ≤ (1 + |y|) ^ rho δ := le_rpow_rho hδ y
  have h3 := abs_nonneg y
  calc _ ≤ Real.exp J * Real.exp (A * |y|) := by gcongr; linarith [Real.add_one_le_exp J]
    _ = Real.exp (J + A * |y|) := by rw [Real.exp_add]
    _ ≤ _ := by
      gcongr
      have : (A + J) * (1 + |y|) ≤ (A + J) * (1 + |y|) ^ rho δ := by gcongr
      nlinarith [mul_nonneg hJ h3]

end RapidDecay
