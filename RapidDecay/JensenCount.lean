module

public import RapidDecay.HullType
public import RapidDecay.Tauber
public import Mathlib.Analysis.Complex.JensenFormula

/-!
# The integrated counting function of the resonances

Jensen's formula for the canonical product gives `∑ log⁺ (t / |λ|) ≤ (2 L / π) t + o(t)` for a
potential that vanishes outside an interval of length `L`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set Metric
open Real (posLog circleAverage)

namespace RapidDecay

variable {S : ℂ → ℕ} {V : ℝ → ℝ} {L : ℝ}

theorem genProd_two_order (h : GenSum 2 0 S) (h0 : S 0 = 0) (k : ℂ) :
    analyticOrderAt (genProd 2 0 S) k = (S k + S (-k) : ℕ) := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [(h.differentiable.analyticAt 0).analyticOrderAt_eq_zero.2 (by
      rw [genProd_zero two_ne_zero]; exact one_ne_zero)]
    simp [h0]
  have hne : k ≠ -k := fun h1 => hk (self_eq_neg.1 h1)
  rw [h.order two_ne_zero k {k, -k} (fun z hz => by
    rcases Finset.mem_insert.1 hz with rfl | hz
    · simp [hk]
    · rw [Finset.mem_singleton.1 hz, div_neg, div_self hk]; norm_num) fun z _ hz => by
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero 2 hz0)] at hz
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hz with h2 | h2 <;> simp [h2], Finset.sum_pair hne]
  push_cast; rfl

/-- Jensen's formula for the canonical product. -/
theorem jensen_genProd (h : GenSum 2 0 S) (h0 : S 0 = 0)
    (hf : ∀ r : ℝ, {z : ℂ | ‖z‖ ≤ r ∧ S z ≠ 0}.Finite) {R : ℝ} (hR : 0 < R) :
    circleAverage (fun k => Real.log ‖genProd 2 0 S k‖) 0 R = 2 * cN S R := by
  have hA : AnalyticOnNhd ℂ (genProd 2 0 S) (closedBall 0 |R|) := fun z _ =>
    h.differentiable.analyticAt z
  have h1 : genProd 2 0 S 0 = 1 := genProd_zero two_ne_zero
  rw [hA.circleAverage_log_norm (by rw [h1]; exact one_ne_zero), h1, norm_one, Real.log_one, add_zero]
  have hs := cN_summable hf hR.le
  have hs' : Summable fun z : ℂ => (S (-z) : ℝ) * posLog (R / ‖z‖) := by
    have := (Equiv.neg ℂ).summable_iff.2 hs
    exact this.congr fun z => by simp
  have e2 : ∑' z : ℂ, (S (-z) : ℝ) * posLog (R / ‖z‖) = cN S R := by
    rw [cN, ← (Equiv.neg ℂ).tsum_eq]
    exact tsum_congr fun z => by simp
  have e : ∀ u : ℂ, (MeromorphicOn.divisor (genProd 2 0 S) (closedBall 0 |R|) u : ℝ) *
      Real.log (R * ‖0 - u‖⁻¹) = S u * posLog (R / ‖u‖) + S (-u) * posLog (R / ‖u‖) := fun u => by
    rw [zero_sub, norm_neg, ← div_eq_mul_inv]
    by_cases hu : ‖u‖ ≤ R
    · have hu' : u ∈ closedBall (0 : ℂ) |R| := by rw [abs_of_pos hR]; simpa using hu
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hA hu', genProd_two_order h h0]
      by_cases h2 : u = 0
      · simp [h2, h0]
      have h3 : 0 < ‖u‖ := norm_pos_iff.2 h2
      rw [Real.posLog_eq_log (by rw [abs_of_pos (by positivity)]; exact (one_le_div h3).2 hu)]
      have h4 : ∀ n : ℕ, ((n : ℕ∞).map (fun n : ℕ => (n : ℤ))).untop₀ = n := fun n => rfl
      rw [h4]
      push_cast; ring
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ (by
        rw [abs_of_pos hR]; simpa using hu), Int.cast_zero, zero_mul]
      have h3 : 0 < ‖u‖ := hR.trans (not_le.1 hu)
      rw [(Real.posLog_eq_zero_iff _).2 (by
        rw [abs_of_pos (by positivity)]; exact (div_le_one h3).2 (not_le.1 hu).le)]
      simp
  have hfin : (Function.support fun u : ℂ =>
      (S u : ℝ) * posLog (R / ‖u‖) + S (-u) * posLog (R / ‖u‖)).Finite := by
    refine (((hf R).toFinset ∪ (hf R).toFinset.image Neg.neg).finite_toSet).subset fun u hu => ?_
    by_contra h2
    simp only [Finset.coe_union, Finset.coe_image, mem_union, Finset.mem_coe, not_or] at h2
    refine hu ?_
    have h3 := cN_support hf hR.le u h2.1
    have h4 := cN_support hf hR.le (-u) fun h4 => h2.2 ⟨-u, h4, neg_neg u⟩
    rw [norm_neg] at h4
    beta_reduce
    rw [h3, h4, add_zero]
  have h5 : ∑' u : ℂ, ((S u : ℝ) * posLog (R / ‖u‖) + S (-u) * posLog (R / ‖u‖)) =
      ∑ᶠ u : ℂ, ((S u : ℝ) * posLog (R / ‖u‖) + S (-u) * posLog (R / ‖u‖)) := tsum_eq_finsum hfin
  rw [finsum_congr e, ← h5, hs.tsum_add hs', e2, cN]
  ring

theorem integral_abs_sin_circle : ∫ θ in (0 : ℝ)..2 * Real.pi, |Real.sin θ| = 4 := by
  have hc : Continuous fun θ : ℝ => |Real.sin θ| := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := Real.pi) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have h1 : ∫ θ in (0 : ℝ)..Real.pi, |Real.sin θ| = 2 := by
    rw [intervalIntegral.integral_congr (g := Real.sin) fun θ hθ => ?_, integral_sin]
    · norm_num
    · rw [uIcc_of_le Real.pi_pos.le] at hθ
      exact abs_of_nonneg (Real.sin_nonneg_of_mem_Icc hθ)
  have h2 : ∫ θ in Real.pi..2 * Real.pi, |Real.sin θ| = 2 := by
    have h3 := intervalIntegral.integral_comp_add_right (a := 0) (b := Real.pi)
      (fun θ => |Real.sin θ|) Real.pi
    rw [zero_add, ← two_mul] at h3
    rw [← h3, ← h1]
    simp only [Real.sin_add_pi, abs_neg]
  rw [h1, h2]; norm_num

/-- **The upper bound of the integrated counting function.** -/
theorem CompactClass.cN_upper (hV : CompactClass V) (hL : 0 ≤ L) {a : ℝ}
    (hs : ∀ᵐ x : ℝ, x ∉ Icc a (a + L) → V x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → cN (res V) t ≤ (2 / Real.pi * L + ε) * t + C := by
  have hE := hV.em
  obtain ⟨Q, hQ, hU, hD, -, -⟩ := hV.direct
  obtain ⟨C, hC, hb⟩ := wU_bound_of_support hV hL hs
  have hG : GenSum 2 0 (res V) := hD.genSum zero_le_one (by norm_num)
  set c := 4 * Real.exp (Q.eval 0)
  have hc : 0 < c := by positivity
  set C1 := max 1 (C / c)
  have hC1 : 1 ≤ C1 := le_max_left _ _
  have hP : ∀ k : ℂ, 1 ≤ ‖k‖ → Real.log ‖genProd 2 0 (res V) k‖ ≤
      Real.log C1 + 2 * Real.log ‖k‖ + 2 * L * |k.im| := fun k hk => by
    have hk0 : 0 < ‖k‖ := by linarith
    have h1 := hb k hk
    rw [hU, norm_calU_zero hQ] at h1
    have h2 : ‖genProd 2 0 (res V) k‖ ≤ C1 * ‖k‖ ^ 2 * Real.exp (2 * L * |k.im|) := by
      have h3 : c * ‖genProd 2 0 (res V) k‖ ≤ C * ‖k‖ ^ 2 * Real.exp (2 * L * |k.im|) := by
        refine le_trans ?_ h1
        gcongr
        exact le_mul_of_one_le_right hc.le (one_le_pow₀ hk)
      calc _ ≤ C * ‖k‖ ^ 2 * Real.exp (2 * L * |k.im|) / c := by rwa [le_div_iff₀' hc]
        _ = C / c * ‖k‖ ^ 2 * Real.exp (2 * L * |k.im|) := by ring
        _ ≤ _ := by gcongr; exact le_max_right _ _
    have h4 : Real.log (C1 * ‖k‖ ^ 2 * Real.exp (2 * L * |k.im|)) =
        Real.log C1 + 2 * Real.log ‖k‖ + 2 * L * |k.im| := by
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by positivity)
        (by positivity), Real.log_pow, Real.log_exp]; norm_num
    rcases (norm_nonneg (genProd 2 0 (res V) k)).eq_or_lt with h5 | h5
    · rw [← h5, Real.log_zero]
      have := Real.log_nonneg hC1
      have := Real.log_nonneg hk
      positivity
    · rw [← h4]; exact Real.log_le_log h5 h2
  have hN : ∀ t : ℝ, 1 ≤ t → cN (res V) t ≤ Real.log C1 / 2 + Real.log t + 2 / Real.pi * L * t :=
    fun t ht => by
      have ht0 : 0 < t := by linarith
      have h1 := jensen_genProd hG (res_zero V) hD.finite ht0
      have hi : CircleIntegrable (fun k : ℂ => Real.log C1 + 2 * Real.log t + 2 * L * |k.im|) 0 t := by
        refine ContinuousOn.circleIntegrable ht0.le (Continuous.continuousOn ?_)
        fun_prop
      have h2 := Real.circleAverage_mono (c := 0) (R := t) (MeromorphicOn.circleIntegrable_log_norm
        fun z _ => (hG.differentiable.analyticAt z).meromorphicAt) hi fun k hk => by
          have hk1 : ‖k‖ = t := by simpa [abs_of_pos ht0] using hk
          have := hP k (hk1 ▸ ht)
          rwa [hk1] at this
      rw [h1, Real.circleAverage_def] at h2
      have h3 : ∀ θ : ℝ, |(circleMap 0 t θ).im| = t * |Real.sin θ| := fun θ => by
        rw [circleMap_zero, im_ofReal_mul, exp_ofReal_mul_I_im, abs_mul, abs_of_pos ht0]
      simp only [h3] at h2
      rw [intervalIntegral.integral_add (by simp) (by
        refine Continuous.intervalIntegrable ?_ _ _; fun_prop), intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_abs_sin_circle, smul_eq_mul, smul_eq_mul] at h2
      have h4 : (2 * Real.pi)⁻¹ * ((2 * Real.pi - 0) * (Real.log C1 + 2 * Real.log t) +
          2 * L * (t * 4)) = Real.log C1 + 2 * Real.log t + 2 * (2 / Real.pi * L * t) := by
        have := Real.pi_pos.ne'
        field_simp; ring
      linarith
  have hlog : ∀ t : ℝ, 0 < t → Real.log t ≤ ε * t - Real.log ε := fun t ht => by
    have h1 := Real.log_le_sub_one_of_pos (mul_pos hε ht)
    rw [Real.log_mul hε.ne' ht.ne'] at h1
    linarith
  have hA : 0 ≤ 2 / Real.pi * L := by have := Real.pi_pos; positivity
  refine ⟨Real.log C1 / 2 + |Real.log ε| + (2 / Real.pi * L + ε), by
    have := Real.log_nonneg hC1; positivity, fun t ht => ?_⟩
  have h1 := cN_mono hD.finite ht.le (show t ≤ t + 1 by linarith)
  have h2 := hN (t + 1) (by linarith)
  have h3 := hlog (t + 1) (by linarith)
  have h4 := neg_abs_le (Real.log ε)
  nlinarith

end RapidDecay
