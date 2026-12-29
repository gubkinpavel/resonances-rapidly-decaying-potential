module

public import RapidDecay.BalancePotential
public import Mathlib.Analysis.Complex.JensenFormula

/-!
# The mean value inequality for a quotient of products
-/

@[expose] public section

noncomputable section

open Set Metric Filter Real

namespace RapidDecay

theorem circleAverage_log_sub {z a : ℂ} {r : ℝ} (hr : 0 < r) :
    circleAverage (fun w => log ‖w - a‖) z r = log (max ‖z - a‖ r) := by
  have h := circleAverage_log_norm_sub_const_eq_log_radius_add_posLog (c := z) (a := a) hr.ne'
  rw [h, posLog, ← Real.exp_eq_exp, Real.exp_add, Real.exp_log hr,
    Real.exp_log (lt_of_lt_of_le hr (le_max_right _ _))]
  rcases le_total ‖z - a‖ r with h1 | h1
  · rw [max_eq_right h1]
    have : log (r⁻¹ * ‖z - a‖) ≤ 0 := Real.log_nonpos (by positivity)
      (by rw [inv_mul_le_iff₀ hr]; linarith)
    rw [max_eq_left this]; simp
  · rw [max_eq_left h1]
    have h2 : 0 < ‖z - a‖ := by linarith
    have h3 : 1 ≤ r⁻¹ * ‖z - a‖ := by rw [le_inv_mul_iff₀ hr]; linarith
    rw [max_eq_right (Real.log_nonneg h3), Real.exp_log (by positivity)]
    field_simp

theorem log_le_circleAverage {f : ℂ → ℂ} {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall z r)) (h0 : f z ≠ 0) :
    log ‖f z‖ ≤ circleAverage (fun w => log ‖f w‖) z r := by
  rw [AnalyticOnNhd.circleAverage_log_norm (by rwa [abs_of_pos hr]) h0]
  refine le_add_of_nonneg_left (finsum_nonneg fun u => ?_)
  by_cases hu : u ∈ closedBall z |r|
  · refine mul_nonneg ?_ ?_
    · have := (MeromorphicOn.AnalyticOnNhd.divisor_nonneg (f := f) (U := closedBall z |r|)
        (by rwa [abs_of_pos hr])) u
      exact_mod_cast this
    · rcases eq_or_ne z u with rfl | h
      · simp
      · have h1 : 0 < ‖z - u‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
        refine Real.log_nonneg ?_
        rw [← div_eq_mul_inv, one_le_div h1]
        rw [mem_closedBall, dist_comm, dist_eq_norm, abs_of_pos hr] at hu
        exact hu
  · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]; simp

/-- The mean value inequality for `Z ^ 2 = H ∏ (w - p a) / ∏ (w - q a)`. -/
theorem log_factor_le {Z H : ℂ → ℂ} {z : ℂ} (hZ : AnalyticOnNhd ℂ Z (closedBall z 1))
    (hH : AnalyticOnNhd ℂ H (closedBall z 1)) {B : Finset ℂ} {p q : ℂ → ℂ}
    (hrel : ∀ w ∈ closedBall z 1, Z w ^ 2 * ∏ a ∈ B, (w - q a) = H w * ∏ a ∈ B, (w - p a))
    {M : ℝ} (hM : ∀ w ∈ closedBall z 1, ‖H w‖ ≤ M) (M0 : 0 < M) (h0 : Z z ≠ 0)
    (hfin : (closedBall z 1 ∩ {w | H w = 0}).Finite) :
    2 * log ‖Z z‖ - log M ≤ ∑ a ∈ B, (kL (z - p a) - kL (z - q a)) := by
  classical
  have key : ∀ r ∈ Ioo (0 : ℝ) 1, 2 * log ‖Z z‖ - log M ≤
      ∑ a ∈ B, (1 : ℝ) * (log (max ‖z - p a‖ r) - log (max ‖z - q a‖ r)) := by
    intro r ⟨r0, r1⟩
    have hsub : closedBall z r ⊆ closedBall z 1 := closedBall_subset_closedBall r1.le
    have ssub : sphere z |r| ⊆ closedBall z 1 := by
      rw [abs_of_pos r0]; exact sphere_subset_closedBall.trans hsub
    have iZ : CircleIntegrable (fun w => log ‖Z w‖) z r :=
      (hZ.mono ssub).meromorphicOn.circleIntegrable_log_norm
    have iH : CircleIntegrable (fun w => log ‖(M⁻¹ : ℂ) * H w‖) z r :=
      (analyticOnNhd_const.mul (hH.mono ssub)).meromorphicOn.circleIntegrable_log_norm
    have il : ∀ a, CircleIntegrable (fun w => log ‖w - a‖) z r := fun a =>
      (show AnalyticOnNhd ℂ (fun w => w - a) (sphere z |r|) from fun w _ => by
        fun_prop).meromorphicOn.circleIntegrable_log_norm
    -- the identity for the logarithms outside a finite set
    have hcg : (fun w => 2 * log ‖Z w‖ + ∑ a ∈ B, log ‖w - q a‖) =ᶠ[codiscreteWithin (sphere z |r|)]
        fun w => (log ‖(M⁻¹ : ℂ) * H w‖ + ∑ a ∈ B, log ‖w - p a‖) + log M := by
      have hc := codiscreteWithin_mono ssub (compl_finite_mem_codiscreteWithin (s := closedBall z 1)
        ((hfin.union (B.image p).finite_toSet).union (B.image q).finite_toSet))
      filter_upwards [hc, self_mem_codiscreteWithin (sphere z |r|)] with w hw hws
      have hw1 := ssub hws
      simp only [mem_compl_iff, mem_union, not_or, Finset.coe_image, mem_image, Finset.mem_coe,
        not_exists, not_and, mem_inter_iff, mem_ofPred_eq] at hw
      obtain ⟨⟨a1, a2⟩, a3⟩ := hw
      have hHw := a1 hw1
      have np : ∀ a ∈ B, w - p a ≠ 0 := fun a ha h => a2 a ha (sub_eq_zero.1 h).symm
      have nq : ∀ a ∈ B, w - q a ≠ 0 := fun a ha h => a3 a ha (sub_eq_zero.1 h).symm
      have hr := hrel w hw1
      have hZw : Z w ≠ 0 := fun h => by
        rw [h] at hr
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at hr
        exact mul_ne_zero hHw (Finset.prod_ne_zero_iff.2 np) hr.symm
      have := congrArg (fun x => log ‖x‖) hr
      simp only [norm_mul, norm_pow, norm_prod] at this
      rw [Real.log_mul (by positivity) (Finset.prod_ne_zero_iff.2 fun a ha => norm_ne_zero_iff.2 (nq a ha)),
        Real.log_mul (by positivity) (Finset.prod_ne_zero_iff.2 fun a ha => norm_ne_zero_iff.2 (np a ha)),
        Real.log_pow, Real.log_prod fun a ha => norm_ne_zero_iff.2 (nq a ha),
        Real.log_prod fun a ha => norm_ne_zero_iff.2 (np a ha)] at this
      have e3 : log ‖(M⁻¹ : ℂ) * H w‖ = log ‖H w‖ - log M := by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg M0.le,
          Real.log_mul (by positivity) (by positivity), Real.log_inv]; ring
      rw [e3]
      push_cast at this
      linarith
    have havg := circleAverage_congr_codiscreteWithin hcg r0.ne'
    have i2Z : CircleIntegrable (fun w => 2 * log ‖Z w‖) z r := iZ.const_mul _
    have isq : CircleIntegrable (fun w => ∑ a ∈ B, log ‖w - q a‖) z r := by
      simpa only [Finset.sum_fn] using CircleIntegrable.sum B fun a _ => il (q a)
    have isp : CircleIntegrable (fun w => ∑ a ∈ B, log ‖w - p a‖) z r := by
      simpa only [Finset.sum_fn] using CircleIntegrable.sum B fun a _ => il (p a)
    have ihp : CircleIntegrable (fun w => log ‖(M⁻¹ : ℂ) * H w‖ + ∑ a ∈ B, log ‖w - p a‖) z r :=
      iH.add isp
    rw [circleAverage_fun_add i2Z isq, circleAverage_fun_add ihp
        (circleIntegrable_const _ _ _), circleAverage_const, circleAverage_fun_add iH isp,
      circleAverage_fun_sum fun a _ => il (q a), circleAverage_fun_sum fun a _ => il (p a)] at havg
    simp only [circleAverage_log_sub r0] at havg
    have e2 : circleAverage (fun w => 2 * log ‖Z w‖) z r = 2 * circleAverage (fun w => log ‖Z w‖) z r :=
      circleAverage_fun_smul (a := (2 : ℝ)) (f := fun w => log ‖Z w‖)
    have hj := log_le_circleAverage r0 (hZ.mono hsub) h0
    have hup : circleAverage (fun w => log ‖(M⁻¹ : ℂ) * H w‖) z r ≤ 0 := by
      refine circleAverage_mono_on_of_le_circle iH fun w hw => ?_
      refine Real.log_nonpos (norm_nonneg _) ?_
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg M0.le, inv_mul_le_iff₀ M0,
        mul_one]
      exact hM w (ssub hw)
    simp only [one_mul, Finset.sum_sub_distrib]
    linarith
  have := le_sum_logP (A := B) (ε := fun _ => 1) (s := fun a => ‖z - p a‖) (s' := fun a => ‖z - q a‖)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) key
  simpa only [one_mul, kL] using this

end RapidDecay
