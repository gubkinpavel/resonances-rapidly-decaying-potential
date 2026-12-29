module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Complex.Basic

/-!
# A smooth radial average of the logarithm

`logP (|w| ^ 2)` is the average of `log max(|w|, r)` over `r ∈ (0,1)` with a smooth weight. It is
smooth and equals `log |w|` for `|w| ≥ 1`.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory

namespace RapidDecay

/-- A smooth monotone function, zero for `v ≤ 1/2` and one for `v ≥ 1`. -/
def stp (v : ℝ) : ℝ := Real.smoothTransition (2 * v - 1)

theorem stp_zero {v : ℝ} (h : v ≤ 1 / 2) : stp v = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem stp_one {v : ℝ} (h : 1 ≤ v) : stp v = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem stp_nonneg (v : ℝ) : 0 ≤ stp v := Real.smoothTransition.nonneg _

theorem stp_le_one (v : ℝ) : stp v ≤ 1 := Real.smoothTransition.le_one _

theorem contDiff_stp : ContDiff ℝ (⊤ : ℕ∞) stp :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

/-- The derivative of `logP`. -/
def stq (v : ℝ) : ℝ := stp v / (2 * v)

theorem contDiff_stq : ContDiff ℝ (⊤ : ℕ∞) stq := by
  refine contDiff_iff_contDiffAt.2 fun v => ?_
  rcases lt_or_ge v (1 / 2) with h | h
  · have : stq =ᶠ[nhds v] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with u hu
      rw [stq, stp_zero (le_of_lt hu), zero_div]
    exact contDiffAt_const.congr_of_eventuallyEq this
  · exact contDiff_stp.contDiffAt.div (by fun_prop) (by linarith)

/-- The averaged logarithm as a function of `|w| ^ 2`. -/
def logP (u : ℝ) : ℝ := ∫ v in (1 : ℝ)..u, stq v

theorem hasDerivAt_logP (u : ℝ) : HasDerivAt logP (stq u) u :=
  intervalIntegral.integral_hasDerivAt_right (contDiff_stq.continuous.intervalIntegrable _ _)
    (contDiff_stq.continuous.stronglyMeasurableAtFilter _ _) contDiff_stq.continuous.continuousAt

theorem contDiff_logP : ContDiff ℝ (⊤ : ℕ∞) logP := by
  refine contDiff_infty_iff_deriv.2 ⟨fun u => (hasDerivAt_logP u).differentiableAt, ?_⟩
  rw [show deriv logP = stq from funext fun u => (hasDerivAt_logP u).deriv]
  exact contDiff_stq

theorem logP_one : logP 1 = 0 := intervalIntegral.integral_same

theorem logP_eq {u : ℝ} (h : 1 ≤ u) : logP u = 1 / 2 * Real.log u := by
  rw [logP, intervalIntegral.integral_congr (g := fun v => 1 / 2 * v⁻¹) fun v hv => ?_,
    intervalIntegral.integral_const_mul, integral_inv_of_pos one_pos (by linarith), div_one]
  rw [uIcc_of_le h] at hv
  have : v ≠ 0 := by linarith [hv.1]
  simp only [stq, stp_one hv.1]; field_simp

theorem logP_const {u v : ℝ} (hu : u ≤ 1 / 2) (hv : v ≤ 1 / 2) : logP u = logP v := by
  have h : logP u - logP v = ∫ x in v..u, stq x :=
    intervalIntegral.integral_interval_sub_left
      (contDiff_stq.continuous.intervalIntegrable _ _) (contDiff_stq.continuous.intervalIntegrable _ _)
  rw [intervalIntegral.integral_congr (g := fun _ => 0) fun x hx => ?_,
    intervalIntegral.integral_zero] at h
  · linarith
  · have : x ≤ max v u := hx.2
    simp only [stq, stp_zero (this.trans (max_le hv hu)), zero_div]

/-- The weight of the average. -/
def wgt (r : ℝ) : ℝ := deriv (fun r => stp (r ^ 2)) r

theorem contDiff_stp_sq : ContDiff ℝ (⊤ : ℕ∞) fun r : ℝ => stp (r ^ 2) :=
  contDiff_stp.comp (by fun_prop)

theorem hasDerivAt_stp_sq (r : ℝ) : HasDerivAt (fun r => stp (r ^ 2)) (wgt r) r :=
  (contDiff_stp_sq.differentiable (by simp) r).hasDerivAt

theorem continuous_wgt : Continuous wgt := contDiff_stp_sq.continuous_deriv (by simp)

theorem wgt_nonneg {r : ℝ} (hr : 0 < r) : 0 ≤ wgt r := by
  have h : MonotoneOn (fun r : ℝ => stp (r ^ 2)) (Ioi 0) := fun x hx y hy hxy => by
    have hx' : 0 < x := hx
    refine Real.smoothTransition.monotone ?_
    have : x ^ 2 ≤ y ^ 2 := by gcongr
    linarith
  rw [wgt, ← derivWithin_of_isOpen isOpen_Ioi hr]
  exact h.derivWithin_nonneg

theorem wgt_zero {r : ℝ} (h0 : 0 ≤ r) (hr : r < 1 / 2) : wgt r = 0 := by
  have : (fun r : ℝ => stp (r ^ 2)) =ᶠ[nhds r] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhds (show -(1 / 2 : ℝ) < r by linarith) hr] with u hu
    exact stp_zero (by nlinarith [hu.1, hu.2])
  rw [wgt, this.deriv_eq, deriv_const]

theorem integral_wgt (a b : ℝ) : ∫ r in a..b, wgt r = stp (b ^ 2) - stp (a ^ 2) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hasDerivAt_stp_sq r)
    (continuous_wgt.intervalIntegrable _ _)

theorem integral_wgt_one : ∫ r in (0 : ℝ)..1, wgt r = 1 := by
  rw [integral_wgt, stp_one (by norm_num), stp_zero (by norm_num), sub_zero]

theorem continuousOn_log_max {s : ℝ} : ContinuousOn (fun r : ℝ => Real.log (max s r)) (Ioi 0) :=
  (continuous_const.max continuous_id).continuousOn.log fun r hr =>
    (lt_of_lt_of_le hr (le_max_right _ _)).ne'

/-- The weighted logarithm is continuous, since the weight vanishes near the origin. -/
theorem continuousOn_wgt_log (s : ℝ) :
    ContinuousOn (fun r : ℝ => wgt r * Real.log (max s r)) (Icc 0 1) := by
  have h : ContinuousOn (fun r : ℝ => wgt r * Real.log (max s (max r (1 / 4)))) (Icc 0 1) :=
    (continuous_wgt.mul ((continuous_const.max (continuous_id.max continuous_const)).log
      fun _ => (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4)
        ((le_max_right _ _).trans (le_max_right _ _))).ne')).continuousOn
  refine h.congr fun r hr => ?_
  rcases lt_or_ge r (1 / 2) with h1 | h1
  · simp only [wgt_zero hr.1 h1, zero_mul]
  · simp only [max_eq_left (show 1 / 4 ≤ r by linarith)]

theorem integral_wgt_log_aux {s : ℝ} (h1 : 1 / 2 ≤ s) (h2 : s ≤ 1) :
    ∫ r in (0 : ℝ)..1, wgt r * Real.log (max s r) = logP (s ^ 2) := by
  have c := continuousOn_wgt_log s
  have i1 : IntervalIntegrable (fun r : ℝ => wgt r * Real.log (max s r)) volume 0 s :=
    (c.mono (Icc_subset_Icc le_rfl h2)).intervalIntegrable_of_Icc (by linarith)
  have i2 : IntervalIntegrable (fun r : ℝ => wgt r * Real.log (max s r)) volume s 1 :=
    (c.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc h2
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
  have e1 : ∫ r in (0 : ℝ)..s, wgt r * Real.log (max s r) = stp (s ^ 2) * Real.log s := by
    rw [intervalIntegral.integral_congr (g := fun r => wgt r * Real.log s) fun r hr => ?_,
      intervalIntegral.integral_mul_const, integral_wgt, stp_zero (v := 0 ^ 2) (by norm_num), sub_zero]
    rw [uIcc_of_le (by linarith)] at hr
    simp only [max_eq_left hr.2]
  have e2 : ∫ r in s..1, wgt r * Real.log (max s r) = logP (s ^ 2) - stp (s ^ 2) * Real.log s := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r => stp (r ^ 2) * Real.log r - logP (r ^ 2)) (fun r hr => ?_) i2]
    · simp [logP_one]
    · rw [uIcc_of_le h2] at hr
      have hr0 : r ≠ 0 := by linarith [hr.1]
      have := ((hasDerivAt_stp_sq r).mul (Real.hasDerivAt_log hr0)).sub
        ((hasDerivAt_logP (r ^ 2)).comp r (hasDerivAt_pow 2 r))
      refine this.congr_deriv ?_
      simp only [max_eq_right hr.1, stq]; push_cast; field_simp; ring
  rw [e1, e2]; ring

theorem integral_wgt_log {s : ℝ} (hs : 0 ≤ s) :
    ∫ r in (0 : ℝ)..1, wgt r * Real.log (max s r) = logP (s ^ 2) := by
  rcases le_total 1 s with h | h
  · rw [intervalIntegral.integral_congr (g := fun r => wgt r * Real.log s) fun r hr => ?_,
      intervalIntegral.integral_mul_const, integral_wgt_one, logP_eq (by nlinarith), Real.log_pow]
    · push_cast; ring
    · rw [uIcc_of_le zero_le_one] at hr
      simp only [max_eq_left (hr.2.trans h)]
  · rcases le_total (1 / 2) s with h1 | h1
    · exact integral_wgt_log_aux h1 h
    · rw [logP_const (u := s ^ 2) (v := (1 / 2) ^ 2) (by nlinarith) (by norm_num),
        ← integral_wgt_log_aux le_rfl (by norm_num)]
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le zero_le_one] at hr
      rcases lt_or_ge r (1 / 2) with h2 | h2
      · simp only [wgt_zero hr.1 h2, zero_mul]
      · simp only [max_eq_right h2, max_eq_right (h1.trans h2)]

/-- Averaging of an inequality for `log max(·, r)`. -/
theorem le_sum_logP {A : Finset ℂ} {ε s s' : ℂ → ℝ} (hs : ∀ a, 0 ≤ s a) (hs' : ∀ a, 0 ≤ s' a) {c : ℝ}
    (h : ∀ r ∈ Ioo (0 : ℝ) 1, c ≤ ∑ a ∈ A, ε a * (Real.log (max (s a) r) - Real.log (max (s' a) r))) :
    c ≤ ∑ a ∈ A, ε a * (logP (s a ^ 2) - logP (s' a ^ 2)) := by
  have ii : ∀ t, IntervalIntegrable (fun r : ℝ => wgt r * Real.log (max t r)) volume 0 1 := fun t =>
    (continuousOn_wgt_log t).intervalIntegrable_of_Icc zero_le_one
  have i1 : ∀ a ∈ A, IntervalIntegrable (fun r : ℝ => ε a * (wgt r * Real.log (max (s a) r) -
      wgt r * Real.log (max (s' a) r))) volume 0 1 := fun a _ => ((ii _).sub (ii _)).const_mul _
  have e : ∑ a ∈ A, ε a * (logP (s a ^ 2) - logP (s' a ^ 2)) = ∫ r in (0 : ℝ)..1,
      ∑ a ∈ A, ε a * (wgt r * Real.log (max (s a) r) - wgt r * Real.log (max (s' a) r)) := by
    rw [intervalIntegral.integral_finsetSum i1]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (ii _) (ii _),
      integral_wgt_log (hs a), integral_wgt_log (hs' a)]
  have e' : c = ∫ r in (0 : ℝ)..1, wgt r * c := by
    rw [intervalIntegral.integral_mul_const, integral_wgt_one, one_mul]
  rw [e, e']
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    ((continuous_wgt.mul continuous_const).intervalIntegrable _ _)
    (by simpa only [Finset.sum_fn] using IntervalIntegrable.sum _ i1) fun r hr => ?_
  calc wgt r * c ≤ wgt r * ∑ a ∈ A, ε a * (Real.log (max (s a) r) - Real.log (max (s' a) r)) :=
        mul_le_mul_of_nonneg_left (h r hr) (wgt_nonneg hr.1)
    _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring

end RapidDecay
