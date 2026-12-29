module

public import RapidDecay.DbarInterp
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The smooth data of the interpolation problem

The function `tgt` equals `2ik` below the curve `Im k = -0.7 h(Re k)`, equals `-2ik` above the curve
`Im k = 0.7 h(Re k)`, vanishes near the real axis outside a neighbourhood of the origin, and equals
`-1` near the origin. Here `h(u)` is `η log^a(e + (1 + u²)^{1/2})`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Complex Set Topology Metric
open scoped ComplexConjugate

namespace RapidDecay

/-- A smooth step from `0` on `(-∞, 1/2]` to `1` on `[7/10, ∞)`. -/
def cutStep (t : ℝ) : ℝ := Real.smoothTransition ((t - 1 / 2) * 5)

theorem cutStep_contDiff : ContDiff ℝ 2 cutStep :=
  (Real.smoothTransition.contDiff (n := 2)).comp (by fun_prop)

theorem cutStep_zero {t : ℝ} (h : t ≤ 1 / 2) : cutStep t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem cutStep_one {t : ℝ} (h : 7 / 10 ≤ t) : cutStep t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem cutStep_mem (t : ℝ) : 0 ≤ cutStep t ∧ cutStep t ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- A smooth odd function equal to `sgn t` for `|t| ≥ 7/10` and to `0` for `|t| ≤ 1/2`. -/
def osgn (t : ℝ) : ℝ := cutStep t - cutStep (-t)

theorem osgn_contDiff : ContDiff ℝ 2 osgn :=
  cutStep_contDiff.sub (cutStep_contDiff.comp (by fun_prop))

theorem osgn_neg (t : ℝ) : osgn (-t) = -osgn t := by simp [osgn]

theorem osgn_one {t : ℝ} (h : 7 / 10 ≤ t) : osgn t = 1 := by
  rw [osgn, cutStep_one h, cutStep_zero (by linarith), sub_zero]

theorem osgn_neg_one {t : ℝ} (h : t ≤ -(7 / 10)) : osgn t = -1 := by
  rw [osgn, cutStep_zero (by linarith), cutStep_one (by linarith), zero_sub]

theorem osgn_zero {t : ℝ} (h : |t| ≤ 1 / 2) : osgn t = 0 := by
  rw [abs_le] at h
  rw [osgn, cutStep_zero h.2, cutStep_zero (by linarith), sub_zero]

theorem abs_osgn_le (t : ℝ) : |osgn t| ≤ 1 := by
  have h1 := cutStep_mem t
  have h2 := cutStep_mem (-t)
  rw [osgn, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The derivative of `osgn` is bounded. -/
theorem osgn_deriv : ∃ D : ℝ, 0 ≤ D ∧ (∀ t, |deriv osgn t| ≤ D) ∧
    ∀ t, 7 / 10 < |t| → deriv osgn t = 0 := by
  have h0 : ∀ t, 7 / 10 < |t| → deriv osgn t = 0 := fun t ht => by
    rcases lt_abs.1 ht with h | h
    · have : osgn =ᶠ[𝓝 t] fun _ => 1 := by
        filter_upwards [lt_mem_nhds h] with s hs using osgn_one hs.le
      rw [this.deriv_eq, deriv_const]
    · have : osgn =ᶠ[𝓝 t] fun _ => -1 := by
        filter_upwards [gt_mem_nhds (show t < -(7 / 10) by linarith)] with s hs
          using osgn_neg_one hs.le
      rw [this.deriv_eq, deriv_const]
  have hc : Continuous (deriv osgn) := osgn_contDiff.continuous_deriv (by norm_num)
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := -(1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  have D0 : 0 ≤ D := (norm_nonneg _).trans (hD 0 (by simp))
  refine ⟨D, D0, fun t => ?_, h0⟩
  rcases le_or_gt |t| 1 with h | h
  · exact hD t (abs_le.1 h)
  · rw [h0 t (by linarith), abs_zero]; exact D0

variable {η a : ℝ}

/-- `log(e + (1 + u²)^{1/2})`. -/
def lgp (u : ℝ) : ℝ := Real.log (Real.exp 1 + √(1 + u ^ 2))

theorem one_le_lgp (u : ℝ) : 1 ≤ lgp u := by
  rw [lgp, Real.le_log_iff_exp_le (by positivity)]
  linarith [Real.sqrt_nonneg (1 + u ^ 2)]

theorem lgp_contDiff : ContDiff ℝ 2 lgp := by
  refine ContDiff.log (contDiff_const.add (ContDiff.sqrt (by fun_prop) fun u => ?_)) fun u => ?_
  · positivity
  · positivity

theorem abs_deriv_lgp_le (u : ℝ) : |deriv lgp u| ≤ 1 := by
  have h1 : HasDerivAt (fun u : ℝ => 1 + u ^ 2) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u).const_add 1
  have h2 := (h1.sqrt (by positivity)).const_add (Real.exp 1)
  have h3 := (h2.log (by positivity)).deriv
  rw [show lgp = fun u => Real.log (Real.exp 1 + √(1 + u ^ 2)) from rfl, h3, abs_div, abs_div]
  have s1 : |u| ≤ √(1 + u ^ 2) := Real.abs_le_sqrt (by linarith)
  have s0 : 0 < √(1 + u ^ 2) := by positivity
  rw [abs_of_pos (by positivity : 0 < Real.exp 1 + √(1 + u ^ 2)),
    abs_of_pos (by positivity : 0 < 2 * √(1 + u ^ 2)), abs_mul, abs_two,
    mul_div_mul_left _ _ two_ne_zero]
  have e1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  refine div_le_one_of_le₀ (((div_le_one s0).2 s1).trans (by linarith)) (by positivity)

/-- The height `h(u) = η log^a(e + (1 + u²)^{1/2})`. -/
def hgt (η a u : ℝ) : ℝ := η * lgp u ^ a

theorem hgt_contDiff (η a : ℝ) : ContDiff ℝ 2 (hgt η a) :=
  contDiff_const.mul (lgp_contDiff.rpow_const_of_ne fun u => by linarith [one_le_lgp u])

theorem le_hgt (hη : 0 ≤ η) (ha : 0 ≤ a) (u : ℝ) : η ≤ hgt η a u :=
  le_mul_of_one_le_right hη (Real.one_le_rpow (one_le_lgp u) ha)

theorem mul_le_one_of_le_one' {x y : ℝ} (hx : x ≤ 1) (y0 : 0 ≤ y) (hy : y ≤ 1) : x * y ≤ 1 :=
  (mul_le_of_le_one_left y0 hx).trans hy

theorem abs_deriv_hgt_le (hη : 0 ≤ η) (ha : 0 ≤ a) (ha1 : a ≤ 1) (u : ℝ) :
    |deriv (hgt η a) u| ≤ η := by
  have h1 := ((lgp_contDiff.differentiable (by norm_num)) u).hasDerivAt
  have h2 := ((h1.rpow_const (p := a) (.inl (by linarith [one_le_lgp u]))).const_mul η).deriv
  rw [show hgt η a = fun u => η * lgp u ^ a from rfl, h2, abs_mul, abs_of_nonneg hη, abs_mul,
    abs_mul, abs_of_nonneg ha]
  have p0 : 0 < lgp u := by linarith [one_le_lgp u]
  have h3 : |lgp u ^ (a - 1)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_lgp u) (by linarith)
  have h4 : |deriv lgp u| * a * |lgp u ^ (a - 1)| ≤ 1 := by
    have := abs_deriv_lgp_le u
    have h5 : |deriv lgp u| * a ≤ 1 := mul_le_one_of_le_one' this ha ha1
    exact mul_le_one_of_le_one' h5 (abs_nonneg _) h3
  exact mul_le_of_le_one_right hη h4

theorem hgt_lipschitz (hη : 0 ≤ η) (ha : 0 ≤ a) (ha1 : a ≤ 1) (u v : ℝ) :
    |hgt η a u - hgt η a v| ≤ η * |u - v| := by
  have := Convex.norm_image_sub_le_of_norm_deriv_le (f := hgt η a) (s := univ) (C := η)
    (x := v) (y := u) (fun x _ => ((hgt_contDiff η a).differentiable (by norm_num)) x)
    (fun x _ => abs_deriv_hgt_le hη ha ha1 x) convex_univ (mem_univ _) (mem_univ _)
  simpa using this

/-- Comparison with `log^a(e + |z|)`. -/
theorem hgt_le (hη : 0 ≤ η) (ha : 0 ≤ a) (ha1 : a ≤ 1) (z : ℂ) :
    hgt η a z.re ≤ 2 * η * Real.log (Real.exp 1 + ‖z‖) ^ a := by
  have e2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have n0 := norm_nonneg z
  have h1 : √(1 + z.re ^ 2) ≤ 1 + ‖z‖ := by
    rw [Real.sqrt_le_left (by positivity)]
    have := abs_re_le_norm z
    nlinarith [sq_abs z.re, abs_nonneg z.re]
  have l1 : 1 ≤ Real.log (Real.exp 1 + ‖z‖) := by
    rw [Real.le_log_iff_exp_le (by positivity)]; linarith
  have h2 : lgp z.re ≤ 2 * Real.log (Real.exp 1 + ‖z‖) := by
    rw [lgp, ← Real.log_rpow (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    norm_num
    nlinarith
  have h3 : lgp z.re ^ a ≤ 2 * Real.log (Real.exp 1 + ‖z‖) ^ a := by
    calc lgp z.re ^ a ≤ (2 * Real.log (Real.exp 1 + ‖z‖)) ^ a :=
          Real.rpow_le_rpow (by linarith [one_le_lgp z.re]) h2 ha
      _ = 2 ^ a * Real.log (Real.exp 1 + ‖z‖) ^ a := Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        calc (2 : ℝ) ^ a ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ha1
          _ = 2 := Real.rpow_one 2
  rw [hgt]
  calc η * lgp z.re ^ a ≤ η * (2 * Real.log (Real.exp 1 + ‖z‖) ^ a) :=
        mul_le_mul_of_nonneg_left h3 hη
    _ = _ := by ring

theorem log_le_lgp (u : ℝ) : Real.log (Real.exp 1 + |u|) ≤ lgp u := by
  refine Real.log_le_log (by positivity) (add_le_add le_rfl (Real.abs_le_sqrt (by linarith)))

/-- A smooth function equal to `1` for `|k| ≤ r` and to `0` for `|k|² ≥ 2 r²`. -/
def bmp (r : ℝ) (k : ℂ) : ℝ := Real.smoothTransition (2 - ‖k‖ ^ 2 / r ^ 2)

theorem bmp_contDiff (r : ℝ) : ContDiff ℝ 2 (bmp r) :=
  (Real.smoothTransition.contDiff (n := 2)).comp
    (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const _))

theorem bmp_one {r : ℝ} (hr : 0 < r) {k : ℂ} (h : ‖k‖ ≤ r) : bmp r k = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have : ‖k‖ ^ 2 / r ^ 2 ≤ 1 := (div_le_one (by positivity)).2 (pow_le_pow_left₀ (norm_nonneg _) h 2)
  linarith

theorem bmp_zero {r : ℝ} (hr : 0 < r) {k : ℂ} (h : 2 * r ≤ ‖k‖) : bmp r k = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : 2 ≤ ‖k‖ ^ 2 / r ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ (by positivity) h 2, sq_nonneg r]
  linarith

theorem bmp_mem (r : ℝ) (k : ℂ) : 0 ≤ bmp r k ∧ bmp r k ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem bmp_support {r : ℝ} (hr : 0 < r) : HasCompactSupport (bmp r) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) (2 * r))
    fun k hk => ?_
  rw [mem_closedBall_zero_iff]
  by_contra h
  exact hk (bmp_zero hr (by linarith))

end RapidDecay
