module

public import RapidDecay.DbarSolve
public import RapidDecay.DbarWeyl
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Interpolation by entire functions

Let `T` be a smooth function which is analytic near the nodes. If the weights `ψ_n` are strictly
subharmonic, bounded from above, and tend to `m log |k - ζ|` near the nodes, then there is an entire
function `B` close to `T` such that `B - T` has a zero of order at least `m` at each node `ζ`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Complex Set Topology Metric
open scoped ComplexConjugate

namespace RapidDecay

/-- `|z|^{-2}` is not integrable near the origin. -/
theorem lintegral_inv_sq_ball {s : ℝ} (hs : 0 < s) (ζ : ℂ) :
    ∫⁻ k in ball ζ s, ENNReal.ofReal ((‖k - ζ‖ ^ 2)⁻¹) = ⊤ := by
  by_contra h
  set f : ℝ → ℝ := (Iio s).indicator fun y => (y ^ 2)⁻¹
  have e : ∀ k : ℂ, (ball ζ s).indicator (fun k => ENNReal.ofReal ((‖k - ζ‖ ^ 2)⁻¹)) k =
      ENNReal.ofReal (f ‖k - ζ‖) := fun k => by
    by_cases hk : k ∈ ball ζ s
    · have h1 : ‖k - ζ‖ ∈ Iio s := by rwa [mem_Iio, ← dist_eq_norm]
      rw [indicator_of_mem hk, show f _ = _ from indicator_of_mem h1 _]
    · have h1 : ‖k - ζ‖ ∉ Iio s := by rwa [mem_Iio, ← dist_eq_norm]
      rw [indicator_of_notMem hk, show f _ = _ from indicator_of_notMem h1 _, ENNReal.ofReal_zero]
  have f0 : ∀ y, 0 ≤ f y := fun y => indicator_nonneg (fun y _ => by positivity) y
  have mf : Measurable f := (measurable_id.pow_const 2).inv.indicator measurableSet_Iio
  rw [← lintegral_indicator measurableSet_ball, lintegral_congr e,
    lintegral_sub_right_eq_self (fun k : ℂ => ENNReal.ofReal (f ‖k‖)) ζ] at h
  have h1 : Integrable fun k : ℂ => f ‖k‖ := by
    refine ⟨(mf.comp measurable_norm).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun k => f0 _)]
    exact lt_top_iff_ne_top.2 h
  have h2 := (integrable_fun_norm_addHaar (E := ℂ) volume).1 h1
  rw [Complex.finrank_real_complex] at h2
  have h3 : IntegrableOn (fun y : ℝ => y⁻¹) (Ioo 0 s) := by
    refine (h2.mono_set (s := Ioo 0 s) fun y hy => hy.1).congr_fun (fun y hy => ?_)
      measurableSet_Ioo
    have : y ≠ 0 := hy.1.ne'
    simp only [f, indicator_of_mem (show y ∈ Iio s from hy.2), smul_eq_mul]
    rw [show 2 - 1 = 1 by rfl, pow_one]
    field_simp
  have h4 := (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.le).2 h3
  rcases intervalIntegrable_inv_iff.1 h4 with h5 | h5
  · exact hs.ne h5
  · exact h5 (by simp [hs.le])

/-- A weighted estimate gives the order of a zero. -/
theorem order_of_lintegral {f : ℂ → ℂ} {ζ : ℂ} {r : ℝ} {m : ℕ} (hr : 0 < r) (hf : AnalyticAt ℂ f ζ)
    (h : ∫⁻ k in ball ζ r, ENNReal.ofReal (‖f k‖ ^ 2 * ((‖k - ζ‖ ^ 2) ^ m)⁻¹) < ⊤) :
    (m : ℕ∞) ≤ analyticOrderAt f ζ := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt hlt)
  rw [← hn] at hlt
  have hnm : n < m := by exact_mod_cast hlt
  obtain ⟨g, hg, g0, hfg⟩ := (hf.analyticOrderAt_eq_natCast).1 hn.symm
  have h1 : ∀ᶠ k in 𝓝 ζ, ‖g ζ‖ / 2 < ‖g k‖ :=
    hg.continuousAt.norm.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.2 g0)))
  obtain ⟨s, hs, hs1⟩ := Metric.eventually_nhds_iff.1 (hfg.and h1)
  set t := min (min s r) 1 with ht
  have t0 : 0 < t := lt_min (lt_min hs hr) one_pos
  set c := (‖g ζ‖ / 2) ^ 2 with hc
  have c0 : 0 < c := by have := norm_pos_iff.2 g0; positivity
  have h2 : ∫⁻ k in ball ζ t, ENNReal.ofReal (c * (‖k - ζ‖ ^ 2)⁻¹) < ⊤ := by
    refine lt_of_le_of_lt ((lintegral_mono_ae ?_).trans (lintegral_mono_set
      (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))))) h
    refine (ae_restrict_iff' measurableSet_ball).2 (.of_forall fun k hk => ?_)
    refine ENNReal.ofReal_le_ofReal ?_
    have hk1 : dist k ζ < s := (mem_ball.1 hk).trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hk2 : ‖k - ζ‖ < 1 := by
      rw [← dist_eq_norm]; exact (mem_ball.1 hk).trans_le (min_le_right _ _)
    obtain ⟨a1, a2⟩ := hs1 hk1
    rcases eq_or_ne k ζ with rfl | hne
    · simp; positivity
    have x0 : 0 < ‖k - ζ‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    rw [a1, smul_eq_mul, norm_mul, norm_pow, mul_pow]
    set x := ‖k - ζ‖
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hnm
    have e : (x ^ n) ^ 2 * ‖g k‖ ^ 2 * ((x ^ 2) ^ (n + j + 1))⁻¹ =
        ‖g k‖ ^ 2 * ((x ^ 2)⁻¹ * ((x ^ 2) ^ j)⁻¹) := by
      rw [pow_succ, pow_add]; field_simp; ring
    rw [e]
    have b1 : c ≤ ‖g k‖ ^ 2 := pow_le_pow_left₀ (by positivity) a2.le 2
    have b2 : 1 ≤ ((x ^ 2) ^ j)⁻¹ :=
      (one_le_inv₀ (by positivity)).2 (pow_le_one₀ (by positivity)
        (pow_le_one₀ x0.le hk2.le))
    exact mul_le_mul b1 (le_mul_of_one_le_right (by positivity) b2) (by positivity) (by positivity)
  have h3 : ∫⁻ k in ball ζ t, ENNReal.ofReal (c * (‖k - ζ‖ ^ 2)⁻¹) = ⊤ := by
    simp only [ENNReal.ofReal_mul c0.le]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_inv_sq_ball t0]
    exact ENNReal.mul_top (by simpa using c0)
  rw [h3] at h2
  exact lt_irrefl _ h2

/-- The operator `∂₁ + i∂₂`. -/
def dbar (T : ℂ → ℂ) (k : ℂ) : ℂ := Dv 1 T k + I * Dv I T k

theorem dbar_continuous {T : ℂ → ℂ} (hT : ContDiff ℝ 2 T) : Continuous (dbar T) := by
  have := fun v => Dv_continuous (hT.of_le (by norm_num)) v
  unfold dbar
  fun_prop

/-- Correction of a smooth function to an entire one. -/
theorem dbar_entire {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ) {μ : ℂ → ℝ} (cμ : Continuous μ)
    (hμ : ∀ k, 0 < μ k) (h : ∀ k, μ k ≤ 2 * lapl ψ k) {T : ℂ → ℂ} (hT : ContDiff ℝ 2 T)
    (hM : Integrable fun k => (‖dbar T k‖ * Real.exp (-ψ k)) ^ 2 / μ k) :
    ∃ B : ℂ → ℂ, Differentiable ℂ B ∧
      ∫⁻ k, ENNReal.ofReal (‖T k - B k‖ ^ 2 * Real.exp (-2 * ψ k)) ≤
        ENNReal.ofReal (∫ k, (‖dbar T k‖ * Real.exp (-ψ k)) ^ 2 / μ k) := by
  obtain ⟨u, hu, h1, h2⟩ := dbar_solve hψ cμ hμ h (dbar_continuous hT) hM
  have cψ := hψ.continuous
  have T1 : ContDiff ℝ 1 T := hT.of_le (by norm_num)
  have lu : LocallyIntegrable fun k => u k * Real.exp (ψ k) := by
    have := (hu.locallyIntegrable (by norm_num)).continuous_smul (g := fun k => Real.exp (ψ k))
      (by fun_prop)
    have e : (fun k => u k * Real.exp (ψ k)) = fun k => Real.exp (ψ k) • u k :=
      funext fun k => by rw [real_smul, mul_comm]
    rw [e]; exact this
  have lB : LocallyIntegrable fun k => T k - u k * Real.exp (ψ k) :=
    (hT.continuous.locallyIntegrable).sub lu
  obtain ⟨Z, dZ, hZ⟩ := weyl_dbar lB fun η hη cη => by
    have η1 : ContDiff ℝ 1 η := hη.of_le (by norm_num)
    have ce : Continuous fun k => Dv 1 η k + I * Dv I η k := dbar_continuous hη
    have se : HasCompactSupport fun k => Dv 1 η k + I * Dv I η k := by
      refine cη.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun k hk => ?_)
        (isClosed_tsupport _))
      by_contra h1
      have d : ∀ v, Dv v η k = 0 := fun v => by
        rw [Dv, image_eq_zero_of_notMem_tsupport fun h' => h1 (tsupport_fderiv_subset ℝ h')]; rfl
      exact hk (by simp [d])
    have i1 : Integrable fun k => T k * (Dv 1 η k + I * Dv I η k) :=
      (hT.continuous.mul ce).integrable_of_hasCompactSupport se.mul_left
    have i2 : Integrable fun k => u k * Real.exp (ψ k) * (Dv 1 η k + I * Dv I η k) := by
      refine (lu.integrable_smul_left_of_hasCompactSupport ce se).congr (.of_forall fun k => ?_)
      simp [mul_comm]
    simp only [sub_mul]
    rw [integral_sub i1 i2, h2 η hη cη]
    have p : ∀ v, ∫ k, T k * Dv v η k = -∫ k, Dv v T k * η k := fun v =>
      integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
        (((Dv_continuous T1 v).mul hη.continuous).integrable_of_hasCompactSupport cη.mul_left)
        ((hT.continuous.mul (Dv_continuous η1 v)).integrable_of_hasCompactSupport
          (Dv_support cη v).mul_left)
        ((hT.continuous.mul hη.continuous).integrable_of_hasCompactSupport cη.mul_left)
        (fun x _ => (hT.differentiable (by norm_num)) x)
        fun x _ => (hη.differentiable (by norm_num)) x
    have j1 : ∀ v, Integrable fun k => T k * Dv v η k := fun v =>
      (hT.continuous.mul (Dv_continuous η1 v)).integrable_of_hasCompactSupport
        (Dv_support cη v).mul_left
    have j2 : ∀ v, Integrable fun k => Dv v T k * η k := fun v =>
      ((Dv_continuous T1 v).mul hη.continuous).integrable_of_hasCompactSupport cη.mul_left
    have e1 : ∫ k, T k * (Dv 1 η k + I * Dv I η k) =
        (∫ k, T k * Dv 1 η k) + I * ∫ k, T k * Dv I η k := by
      rw [← integral_const_mul, ← integral_add (j1 1) ((j1 I).const_mul I)]
      exact integral_congr_ae (.of_forall fun k => by simp only; ring)
    have e2 : ∫ k, dbar T k * η k = (∫ k, Dv 1 T k * η k) + I * ∫ k, Dv I T k * η k := by
      rw [← integral_const_mul, ← integral_add (j2 1) ((j2 I).const_mul I)]
      exact integral_congr_ae (.of_forall fun k => by simp only [dbar]; ring)
    rw [e1, e2, p, p]
    ring
  refine ⟨Z, dZ, ?_⟩
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal h1)
  rw [ofReal_integral_eq_lintegral_ofReal ((memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu) (.of_forall fun k => by positivity)]
  refine lintegral_congr_ae ?_
  filter_upwards [hZ] with k hk
  rw [← hk, sub_sub_cancel, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
    mul_assoc, ← Real.exp_natCast_mul, ← Real.exp_add]
  simp

end RapidDecay
