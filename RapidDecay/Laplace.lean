module

public import RapidDecay.HolomorphicIntegral
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Laplace transforms of smooth functions with compact support
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate ContDiff
open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

/-- The Laplace transform `∫ f(t) e^{-zt} dt`. -/
def lap (f : ℝ → ℝ) (z : ℂ) : ℂ := ∫ t, (f t : ℂ) * cexp (-z * t)

/-- `f` is smooth and vanishes outside `[t₀, T]`, where `0 < t₀ ≤ T`. -/
structure SmoothOn (t₀ T : ℝ) (f : ℝ → ℝ) : Prop where
  pos : 0 < t₀
  le : t₀ ≤ T
  smooth : ContDiff ℝ ∞ f
  supp : ∀ t, t ∉ Icc t₀ T → f t = 0

/-- The exponential factor in the bounds for `lap`. -/
def em (t₀ T : ℝ) (z : ℂ) : ℝ := Real.exp (max (-t₀ * z.re) (-T * z.re))

variable {t₀ T : ℝ} {f : ℝ → ℝ}

namespace SmoothOn

theorem compact (h : SmoothOn t₀ T f) : HasCompactSupport f :=
  HasCompactSupport.intro isCompact_Icc fun t ht => h.supp t ht

theorem deriv (h : SmoothOn t₀ T f) : SmoothOn t₀ T (deriv f) := by
  refine ⟨h.pos, h.le, (contDiff_infty_iff_deriv.1 h.smooth).2, fun t ht => ?_⟩
  have : f =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with s hs using h.supp s hs
  rw [this.deriv_eq]; simp

theorem integrable (h : SmoothOn t₀ T f) : Integrable f :=
  h.smooth.continuous.integrable_of_hasCompactSupport h.compact

theorem norm_integrand (h : SmoothOn t₀ T f) (z : ℂ) (t : ℝ) :
    ‖(f t : ℂ) * cexp (-z * t)‖ ≤ |f t| * em t₀ T z := by
  rw [norm_mul, norm_real, Real.norm_eq_abs]
  by_cases ht : t ∈ Icc t₀ T
  · gcongr
    rw [Complex.norm_exp, em]
    refine Real.exp_le_exp.2 ?_
    have : (-z * (t : ℂ)).re = -t * z.re := by simp; ring
    rw [this]
    rcases le_total 0 z.re with h0 | h0
    · exact le_max_of_le_left (by nlinarith [ht.1])
    · exact le_max_of_le_right (by nlinarith [ht.2])
  · rw [h.supp t ht]; simp

theorem integrable_lap (h : SmoothOn t₀ T f) (z : ℂ) :
    Integrable fun t : ℝ => (f t : ℂ) * cexp (-z * t) := by
  have := h.smooth.continuous
  exact (h.integrable.abs.mul_const (em t₀ T z)).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall (h.norm_integrand z))

theorem norm_lap_le (h : SmoothOn t₀ T f) (z : ℂ) : ‖lap f z‖ ≤ (∫ t, |f t|) * em t₀ T z := by
  rw [← integral_mul_const]
  exact norm_integral_le_of_norm_le (h.integrable.abs.mul_const _)
    (Eventually.of_forall (h.norm_integrand z))

theorem differentiable_lap (h : SmoothOn t₀ T f) : Differentiable ℂ (lap f) := by
  have hc := h.smooth.continuous
  intro z₀
  have : DifferentiableOn ℂ (lap f) univ := by
    refine differentiableOn_integral isOpen_univ
      (fun z _ => Continuous.aestronglyMeasurable (by fun_prop))
      (fun t => Differentiable.differentiableOn (by fun_prop)) fun z₀ _ => ?_
    obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ 1).exists_bound_of_continuousOn
      (f := em t₀ T) (by unfold em; fun_prop)
    refine ⟨1, one_pos, fun t => |f t| * M, h.integrable.abs.mul_const _, fun z hz t => ?_⟩
    refine (h.norm_integrand z t).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact (le_abs_self _).trans (hM z (Metric.ball_subset_closedBall hz))
  exact this.differentiableAt univ_mem

/-- Integration by parts. -/
theorem mul_lap (h : SmoothOn t₀ T f) (z : ℂ) : z * lap f z = lap (_root_.deriv f) z := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (f t : ℂ)) ((_root_.deriv f t : ℝ) : ℂ) t := fun t =>
    ((h.smooth.differentiable (by simp)) t).hasDerivAt.ofReal_comp
  have he : ∀ t : ℝ, HasDerivAt (fun t : ℝ => cexp (-z * t)) (cexp (-z * t) * -z) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => -z * (t : ℂ)) (-z * 1) t :=
      ofRealCLM.hasDerivAt.const_mul (-z)
    simpa using h1.cexp
  have h1 := integral_mul_deriv_eq_deriv_mul_of_integrable (u := fun t : ℝ => (f t : ℂ))
    (v := fun t : ℝ => cexp (-z * t)) (fun t _ => hd t) (fun t _ => he t)
    (by
      refine ((h.integrable_lap z).mul_const (-z)).congr (Eventually.of_forall fun t => ?_)
      simp only [Pi.mul_apply]; ring)
    (h.deriv.integrable_lap z) (h.integrable_lap z)
  have h2 : ∫ t : ℝ, (f t : ℂ) * (cexp (-z * t) * -z) = lap f z * -z := by
    rw [lap, ← integral_mul_const]; congr 1; ext t; ring
  rw [h2] at h1
  unfold lap at h1 ⊢
  linear_combination -h1

/-- Rapid decay of the Laplace transform. -/
theorem decay (n : ℕ) : ∀ {f : ℝ → ℝ}, SmoothOn t₀ T f →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖z‖ ^ n * ‖lap f z‖ ≤ C * em t₀ T z := by
  induction n with
  | zero => exact fun {f} h => ⟨_, integral_nonneg fun t => abs_nonneg _,
      fun z => by simpa using h.norm_lap_le z⟩
  | succ n ih =>
    intro f h
    obtain ⟨C, h0, hC⟩ := ih h.deriv
    refine ⟨C, h0, fun z => ?_⟩
    rw [pow_succ, mul_assoc, ← norm_mul, h.mul_lap]
    exact hC z

end SmoothOn

theorem lap_conj (f : ℝ → ℝ) (z : ℂ) : lap f (conj z) = conj (lap f z) := by
  rw [lap, lap, ← integral_conj]
  congr 1; ext t
  rw [map_mul, conj_ofReal, ← exp_conj]; simp

/-- A nonnegative kernel with integral one. -/
theorem exists_kernel {T : ℝ} (hT : 0 < T) : ∃ f : ℝ → ℝ, SmoothOn (T / 4) T f ∧
    (∀ t, 0 ≤ f t) ∧ ∫ t, f t = 1 := by
  set φ : ContDiffBump (T / 2) := ⟨T / 8, T / 4, by positivity, by linarith⟩
  refine ⟨φ.normed volume, ⟨by positivity, by linarith, φ.contDiff_normed, fun t ht => ?_⟩,
    φ.nonneg_normed, φ.integral_normed⟩
  by_contra h0
  have h1 : t ∈ Function.support (φ.normed volume) := h0
  rw [φ.support_normed_eq, Metric.mem_ball, Real.dist_eq] at h1
  have h2 := abs_lt.1 h1
  have h3 : φ.rOut = T / 4 := rfl
  rw [h3] at h2
  exact ht ⟨by linarith [h2.1], by linarith [h2.2]⟩

end RapidDecay
