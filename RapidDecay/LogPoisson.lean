module

public import RapidDecay.HalfPlanePoisson
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# The Poisson formula for logarithms of polynomials

For `Im b < 0` the function `log |k - b|` is the Poisson integral of its boundary values in the upper
half-plane. Consequently `log |1 - k²/z²|` is at most the Poisson integral of its boundary values.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

theorem log_one_add_le_sqrt {s : ℝ} (hs : 0 ≤ s) : Real.log (1 + s) ≤ 2 * √s := by
  have h1 : 0 < √(1 + s) := Real.sqrt_pos.2 (by linarith)
  have h2 : Real.log (1 + s) = 2 * Real.log √(1 + s) := by
    rw [Real.log_sqrt (by linarith)]; ring
  have h3 := Real.log_le_sub_one_of_pos h1
  have h4 : √(1 + s) ≤ 1 + √s := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Real.sq_sqrt hs, Real.sqrt_nonneg s]
  linarith

theorem integrable_sqrt_ker {y : ℝ} (hy : 0 < y) :
    Integrable fun u : ℝ => √|u| * (u ^ 2 + y ^ 2)⁻¹ := by
  have h1 : Integrable fun u : ℝ => (1 + ‖u‖) ^ (-(3 / 2 : ℝ)) :=
    integrable_one_add_norm (by simp; norm_num)
  refine (h1.const_mul (2 * (1 + 1 / y ^ 2))).mono' (by fun_prop) (Eventually.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
  set s := |u|
  have hs : 0 ≤ s := abs_nonneg u
  have hu : u ^ 2 = s ^ 2 := (sq_abs u).symm
  rw [hu]
  have e : (1 + s) ^ (-(3 / 2 : ℝ)) = √(1 + s) * ((1 + s) ^ 2)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_neg (by positivity),
      ← Real.rpow_add (by positivity)]
    norm_num
  rw [e]
  have h2 : (s ^ 2 + y ^ 2)⁻¹ ≤ 2 * (1 + 1 / y ^ 2) * ((1 + s) ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 2 * (1 + 1 / y ^ 2) * (s ^ 2 + y ^ 2) = 2 * (1 + s ^ 2) + 2 * y ^ 2 + 2 * s ^ 2 / y ^ 2 := by
      field_simp; ring
    rw [this]
    have : 0 ≤ 2 * s ^ 2 / y ^ 2 := by positivity
    nlinarith [sq_nonneg (1 - s)]
  calc _ ≤ √(1 + s) * (2 * (1 + 1 / y ^ 2) * ((1 + s) ^ 2)⁻¹) := by gcongr; linarith
    _ = _ := by ring

/-- The bounds for the logarithm on the real line. -/
theorem abs_log_sub_le {b : ℂ} (hb : b.im < 0) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ,
    |Real.log ‖(u : ℂ) - b‖| ≤ C + 2 * √|u| := by
  refine ⟨|Real.log (-b.im)| + ‖b‖, by positivity, fun u => ?_⟩
  have h1 : -b.im ≤ ‖(u : ℂ) - b‖ := by
    have := abs_im_le_norm ((u : ℂ) - b)
    rw [sub_im, ofReal_im, zero_sub] at this
    exact (le_abs_self _).trans this
  have h0 : 0 < ‖(u : ℂ) - b‖ := by linarith
  have h2 : ‖(u : ℂ) - b‖ ≤ (1 + ‖b‖) * (1 + |u|) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_real, Real.norm_eq_abs]
    nlinarith [norm_nonneg b, abs_nonneg u, mul_nonneg (norm_nonneg b) (abs_nonneg u)]
  have h3 := Real.log_le_log h0 h2
  rw [Real.log_mul (by positivity) (by positivity)] at h3
  have h4 := log_one_add_le_sqrt (abs_nonneg u)
  have h5 := Real.log_le_sub_one_of_pos (show 0 < 1 + ‖b‖ by positivity)
  have h6 := Real.log_le_log (by linarith) h1
  have h7 := neg_abs_le (Real.log (-b.im))
  have h8 := Real.sqrt_nonneg |u|
  exact abs_le.2 ⟨by linarith [norm_nonneg b], by linarith [abs_nonneg (Real.log (-b.im))]⟩

theorem integrable_log_ker {b : ℂ} (hb : b.im < 0) {y : ℝ} (hy : 0 < y) :
    Integrable fun u : ℝ => Real.log ‖(u : ℂ) - b‖ * (u ^ 2 + y ^ 2)⁻¹ := by
  obtain ⟨C, hC, h⟩ := abs_log_sub_le hb
  refine (((integrable_inv_sq_add hy).1.const_mul C).add ((integrable_sqrt_ker hy).const_mul 2)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun u => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ (C + 2 * √|u|) * (u ^ 2 + y ^ 2)⁻¹ := by gcongr; exact h u
    _ = _ := by simp only [Pi.add_apply]; ring

/-- The difference of two logarithms. -/
theorem poisson_log_aux {b : ℂ} (hb : b.im < 0) {B : ℝ} (hB : 0 < B) {y : ℝ} (hy : 0 < y) :
    ∫ u : ℝ, (Real.log ‖(u : ℂ) - b‖ - Real.log ‖(u : ℂ) - -(B * I)‖) * (u ^ 2 + y ^ 2)⁻¹ =
      (Real.log ‖y * I - b‖ - Real.log ‖(y : ℂ) * I - -(B * I)‖) * (Real.pi / y) := by
  set c : ℂ := -(B * I)
  have hc : c.im < 0 := by simp [c, hB]
  have ne : ∀ {a z : ℂ}, a.im < 0 → 0 ≤ z.im → z - a ≠ 0 := fun ha hz h => by
    have := congrArg im h; rw [sub_im, zero_im] at this; linarith
  set H : ℂ → ℂ := fun z => log ((z - b) / (z - c))
  have hsl : ∀ z : ℂ, 0 ≤ z.im → (z - b) / (z - c) ∈ slitPlane := fun z hz => by
    have h1 := ne hb hz
    have h2 := ne hc hz
    rw [mem_slitPlane_iff_not_le_zero]
    intro hle
    have him : ((z - b) / (z - c)).im = 0 := by
      have := (Complex.le_def.1 hle).2; simpa using this
    have hre : ((z - b) / (z - c)).re ≤ 0 := by
      have := (Complex.le_def.1 hle).1; simpa using this
    set r := ((z - b) / (z - c)).re
    have e : (z - b) / (z - c) = (r : ℂ) := Complex.ext rfl (by rw [him, ofReal_im])
    have e2 : z - b = r * (z - c) := by rw [← e, div_mul_cancel₀ _ h2]
    have e3 := congrArg im e2
    rw [im_ofReal_mul, sub_im, sub_im] at e3
    nlinarith
  have hcont : ContinuousOn H {z | 0 ≤ z.im} := fun z hz =>
    ((((continuousAt_id.sub continuousAt_const).div (continuousAt_id.sub continuousAt_const)
      (ne hc hz)).clog (hsl z hz))).continuousWithinAt
  have hdiff : DifferentiableOn ℂ H {z | 0 < z.im} := fun z hz =>
    (((differentiableAt_id.sub_const b).div (differentiableAt_id.sub_const c)
      (ne hc (le_of_lt hz))).clog (hsl z (le_of_lt hz))).differentiableWithinAt
  -- boundedness
  obtain ⟨L, hL⟩ : ∃ L : ℝ, ∀ z : ℂ, 0 ≤ z.im → |Real.log ‖(z - b) / (z - c)‖| ≤ L := by
    have key : ∀ {a a' : ℂ}, a.im < 0 → a'.im < 0 → ∀ z : ℂ, 0 ≤ z.im →
        ‖z - a‖ ≤ (1 + ‖a - a'‖ / (-a'.im)) * ‖z - a'‖ := fun {a a'} ha ha' z hz => by
      have h1 : -a'.im ≤ ‖z - a'‖ := by
        have := (le_abs_self _).trans (abs_im_le_norm (z - a')); rw [sub_im] at this; linarith
      have h2 : ‖z - a‖ ≤ ‖z - a'‖ + ‖a - a'‖ := by
        have := norm_sub_le (z - a') (a - a'); rwa [sub_sub_sub_cancel_right] at this
      have h3 : ‖a - a'‖ ≤ ‖a - a'‖ / (-a'.im) * ‖z - a'‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; gcongr
      linarith
    set A1 := 1 + ‖b - c‖ / (-c.im)
    set A2 := 1 + ‖c - b‖ / (-b.im)
    have p1 : 1 ≤ A1 := le_add_of_nonneg_right (div_nonneg (norm_nonneg _) (by linarith))
    have p2 : 1 ≤ A2 := le_add_of_nonneg_right (div_nonneg (norm_nonneg _) (by linarith))
    refine ⟨Real.log A1 + Real.log A2, fun z hz => ?_⟩
    have h1 : 0 < ‖z - b‖ := norm_pos_iff.2 (ne hb hz)
    have h2 : 0 < ‖z - c‖ := norm_pos_iff.2 (ne hc hz)
    have h3 : _ ≤ Real.log (A1 * ‖z - c‖) := Real.log_le_log h1 (key hb hc z hz)
    have h4 : _ ≤ Real.log (A2 * ‖z - b‖) := Real.log_le_log h2 (key hc hb z hz)
    rw [Real.log_mul (by positivity) h2.ne'] at h3
    rw [Real.log_mul (by positivity) h1.ne'] at h4
    rw [norm_div, Real.log_div h1.ne' h2.ne']
    have q1 := Real.log_nonneg p1
    have q2 := Real.log_nonneg p2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hM : ∀ z : ℂ, 0 ≤ z.im → ‖H z‖ ≤ L + Real.pi := fun z hz => by
    refine (norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ ?_)
    · simp only [H]; rw [log_re]; exact hL z hz
    · simp only [H]; rw [log_im]; exact abs_arg_le_pi _
  have h1 := congrArg re (cauchy_im hcont hdiff hM hy)
  have hre : ∀ z : ℂ, 0 ≤ z.im → (H z).re = Real.log ‖z - b‖ - Real.log ‖z - c‖ := fun z hz => by
    simp only [H]
    rw [log_re, norm_div, Real.log_div (norm_ne_zero_iff.2 (ne hb hz)) (norm_ne_zero_iff.2 (ne hc hz))]
  have hi : Integrable fun u : ℝ => H u * ((u ^ 2 + y ^ 2)⁻¹ : ℝ) := by
    have Hc : Continuous fun u : ℝ => H u := hcont.comp_continuous continuous_ofReal fun u => by simp
    refine ((integrable_inv_sq_add hy).1.const_mul (L + Real.pi)).mono' (Hc.aestronglyMeasurable.mul
      (continuous_ofReal.measurable.comp (by fun_prop)).aestronglyMeasurable)
      (Eventually.of_forall fun u => ?_)
    rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
    gcongr; exact hM _ (by simp)
  rw [re_mul_ofReal, hre _ (by simp [hy.le])] at h1
  rw [← h1]
  have h2 := reCLM.integral_comp_comm hi
  simp only [reCLM_apply] at h2
  rw [← h2]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [re_mul_ofReal]
  rw [hre _ (by simp)]

/-- The Poisson formula at the points of the imaginary axis. -/
theorem poisson_log {b : ℂ} (hb : b.im < 0) {y : ℝ} (hy : 0 < y) :
    ∫ u : ℝ, Real.log ‖(u : ℂ) - b‖ * (u ^ 2 + y ^ 2)⁻¹ = Real.log ‖y * I - b‖ * (Real.pi / y) := by
  obtain ⟨i1, v1⟩ := integrable_inv_sq_add hy
  have i2 := integrable_sqrt_ker hy
  set K := ∫ u : ℝ, √|u| * (u ^ 2 + y ^ 2)⁻¹
  set c := (∫ u : ℝ, Real.log ‖(u : ℂ) - b‖ * (u ^ 2 + y ^ 2)⁻¹) - Real.log ‖y * I - b‖ * (Real.pi / y)
  have hp : 0 < Real.pi / y := by positivity
  have key : ∀ B : ℝ, 1 ≤ B → |c| ≤ 2 * K * (√B)⁻¹ + Real.pi * B⁻¹ := fun B hB => by
    have hB0 : 0 < B := by linarith
    have hc : (-(B * I) : ℂ).im < 0 := by simp [hB0]
    have h1 := poisson_log_aux hb hB0 hy
    simp only [sub_mul] at h1
    rw [integral_sub (integrable_log_ker hb hy) (integrable_log_ker hc hy)] at h1
    have h2 : c = ∫ u : ℝ, (Real.log ‖(u : ℂ) - -(B * I)‖ - Real.log ‖(y : ℂ) * I - -(B * I)‖) *
        (u ^ 2 + y ^ 2)⁻¹ := by
      simp only [sub_mul]
      rw [integral_sub (integrable_log_ker hc hy) (i1.const_mul _), integral_const_mul, v1]
      simp only [c]; linarith
    have e1 : ‖(y : ℂ) * I - -(B * I)‖ = B * (1 + y / B) := by
      rw [sub_neg_eq_add, ← add_mul, norm_mul, norm_I, mul_one, ← ofReal_add, norm_real,
        Real.norm_of_nonneg (by positivity)]
      field_simp; ring
    have h3 : ∀ u : ℝ, |Real.log ‖(u : ℂ) - -(B * I)‖ - Real.log ‖(y : ℂ) * I - -(B * I)‖| ≤
        2 * (√B)⁻¹ * √|u| + y / B := fun u => by
      rw [e1, Real.log_mul hB0.ne' (by positivity)]
      have h4 : B ≤ ‖(u : ℂ) - -(B * I)‖ := by
        have := (le_abs_self _).trans (abs_im_le_norm ((u : ℂ) - -(B * I)))
        simpa using this
      have h5 : ‖(u : ℂ) - -(B * I)‖ ≤ B * (1 + |u| / B) := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_neg, norm_mul, norm_I, norm_real, norm_real, Real.norm_eq_abs, Real.norm_of_nonneg hB0.le]
        apply le_of_eq; field_simp; ring
      have h6 := Real.log_le_log hB0 h4
      have h7 := Real.log_le_log (by linarith) h5
      rw [Real.log_mul hB0.ne' (by positivity)] at h7
      have h8 := log_one_add_le_sqrt (show 0 ≤ |u| / B by positivity)
      rw [Real.sqrt_div (abs_nonneg u), div_eq_mul_inv √|u|] at h8
      have h9 := Real.log_le_sub_one_of_pos (show 0 < 1 + y / B by positivity)
      have h10 := Real.log_nonneg (show 1 ≤ 1 + y / B from le_add_of_nonneg_right (by positivity))
      have h11 : 0 ≤ 2 * (√B)⁻¹ * √|u| := by positivity
      exact abs_le.2 ⟨by linarith, by linarith [(by positivity : 0 ≤ y / B)]⟩
    rw [h2, ← Real.norm_eq_abs]
    have i3 : Integrable fun u : ℝ => (2 * (√B)⁻¹ * √|u| + y / B) * (u ^ 2 + y ^ 2)⁻¹ :=
      ((i2.const_mul (2 * (√B)⁻¹)).add (i1.const_mul (y / B))).congr
        (Eventually.of_forall fun u => by simp only [Pi.add_apply]; ring)
    refine (norm_integral_le_of_norm_le i3 (Eventually.of_forall fun u => ?_)).trans (le_of_eq ?_)
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ (u ^ 2 + y ^ 2)⁻¹)]
      gcongr; exact h3 u
    · have e2 : ∀ u : ℝ, (2 * (√B)⁻¹ * √|u| + y / B) * (u ^ 2 + y ^ 2)⁻¹ =
          2 * (√B)⁻¹ * (√|u| * (u ^ 2 + y ^ 2)⁻¹) + y / B * (u ^ 2 + y ^ 2)⁻¹ := fun u => by ring
      simp only [e2]
      rw [integral_add (i2.const_mul _) (i1.const_mul _), integral_const_mul, integral_const_mul, v1]
      change 2 * (√B)⁻¹ * K + _ = _
      field_simp
  have t1 : Tendsto (fun B : ℝ => 2 * K * (√B)⁻¹ + Real.pi * B⁻¹) atTop (𝓝 (2 * K * 0 + Real.pi * 0)) :=
    ((tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul _).add
      (tendsto_inv_atTop_zero.const_mul _)
  have h0 : |c| ≤ 0 := by
    have := ge_of_tendsto t1 ((eventually_ge_atTop 1).mono key)
    simpa using this
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)

/-- The Poisson kernel. -/
def pk (k : ℂ) (t : ℝ) : ℝ := k.im / Real.pi * ((t - k.re) ^ 2 + k.im ^ 2)⁻¹

theorem pk_nonneg {k : ℂ} (hk : 0 < k.im) (t : ℝ) : 0 ≤ pk k t := by
  have := Real.pi_pos; unfold pk; positivity

theorem integral_pk {k : ℂ} (hk : 0 < k.im) : Integrable (pk k) ∧ ∫ t, pk k t = 1 := by
  obtain ⟨i1, v1⟩ := integrable_inv_sq_add hk
  refine ⟨(i1.comp_sub_right k.re).const_mul _, ?_⟩
  unfold pk
  rw [integral_const_mul, integral_sub_right_eq_self (fun u : ℝ => (u ^ 2 + k.im ^ 2)⁻¹) k.re, v1]
  have := Real.pi_pos
  field_simp

/-- The Poisson formula for `log |k - b|`. -/
theorem poisson_log_at {b k : ℂ} (hb : b.im < 0) (hk : 0 < k.im) :
    Integrable (fun t : ℝ => Real.log ‖(t : ℂ) - b‖ * pk k t) ∧
      ∫ t : ℝ, Real.log ‖(t : ℂ) - b‖ * pk k t = Real.log ‖k - b‖ := by
  have hb' : (b - (k.re : ℂ)).im < 0 := by simpa using hb
  have e : ∀ t : ℝ, Real.log ‖(t : ℂ) - b‖ * pk k t = k.im / Real.pi *
      (Real.log ‖((t - k.re : ℝ) : ℂ) - (b - k.re)‖ * ((t - k.re) ^ 2 + k.im ^ 2)⁻¹) := fun t => by
    have : ((t - k.re : ℝ) : ℂ) - (b - k.re) = t - b := by push_cast; ring
    rw [this, pk]; ring
  simp only [e]
  refine ⟨((integrable_log_ker hb' hk).comp_sub_right k.re).const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub_right_eq_self
    (fun u : ℝ => Real.log ‖(u : ℂ) - (b - k.re)‖ * (u ^ 2 + k.im ^ 2)⁻¹) k.re, poisson_log hb' hk]
  have h1 : (k.im : ℂ) * I - (b - k.re) = k - b := by
    conv_rhs => rw [← re_add_im k]
    ring
  rw [h1]
  have := Real.pi_pos
  field_simp

/-- One factor of the product. -/
theorem factor_le_poisson {z k : ℂ} (hz : z.im ≠ 0) (hk : 0 < k.im) :
    Integrable (fun t : ℝ => Real.log ‖1 - ((t : ℂ) / z) ^ 2‖ * pk k t) ∧
      ‖1 - (k / z) ^ 2‖ ≤ Real.exp (∫ t : ℝ, Real.log ‖1 - ((t : ℂ) / z) ^ 2‖ * pk k t) := by
  wlog h : z.im < 0 generalizing z
  · have h1 := this (z := -z) (by simpa using hz) (by
      rw [neg_im]; have := lt_of_le_of_ne (not_lt.1 h) (Ne.symm hz); linarith)
    simpa only [div_neg, neg_sq] using h1
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have nz : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hc : (-conj z).im < 0 := by simpa using h
  obtain ⟨i1, v1⟩ := poisson_log_at h hk
  obtain ⟨i2, v2⟩ := poisson_log_at hc hk
  obtain ⟨i3, v3⟩ := integral_pk hk
  have ne : ∀ {a w : ℂ}, a.im < 0 → 0 ≤ w.im → w - a ≠ 0 := fun ha hw h => by
    have := congrArg im h; rw [sub_im, zero_im] at this; linarith
  have e : ∀ w : ℂ, ‖1 - (w / z) ^ 2‖ = ‖w - z‖ * ‖w + z‖ / ‖z‖ ^ 2 := fun w => by
    have : 1 - (w / z) ^ 2 = -((w - z) * (w + z)) / z ^ 2 := by field_simp; ring
    rw [this, norm_div, norm_neg, norm_mul, norm_pow]
  have e2 : ∀ t : ℝ, ‖(t : ℂ) + z‖ = ‖(t : ℂ) - -conj z‖ := fun t => by
    rw [← norm_conj ((t : ℂ) + z)]; simp
  have e3 : ∀ t : ℝ, Real.log ‖1 - ((t : ℂ) / z) ^ 2‖ * pk k t =
      Real.log ‖(t : ℂ) - z‖ * pk k t + Real.log ‖(t : ℂ) - -conj z‖ * pk k t -
        Real.log (‖z‖ ^ 2) * pk k t := fun t => by
    have a1 := norm_ne_zero_iff.2 (ne h (w := (t : ℂ)) (by simp))
    have a2 := norm_ne_zero_iff.2 (ne hc (w := (t : ℂ)) (by simp))
    rw [e, e2, Real.log_div (mul_ne_zero a1 a2) (by positivity), Real.log_mul a1 a2]
    ring
  simp only [e3]
  refine ⟨(i1.add i2).sub (i3.const_mul _), ?_⟩
  have v4 := integral_sub (i1.add i2) (i3.const_mul (Real.log (‖z‖ ^ 2)))
  simp only [Pi.add_apply] at v4
  rw [v4, integral_add i1 i2, v1, v2, integral_const_mul, v3, mul_one]
  have a1 := norm_pos_iff.2 (ne h hk.le)
  have a2 := norm_pos_iff.2 (ne hc hk.le)
  rw [← Real.log_mul a1.ne' a2.ne', ← Real.log_div (by positivity) (by positivity), Real.exp_log (by positivity), e]
  gcongr
  -- the reflected point
  have h3 : ‖k + z‖ ^ 2 ≤ ‖k - -conj z‖ ^ 2 := by
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    simp only [add_re, add_im, sub_re, sub_im, neg_re, neg_im, conj_re, conj_im]
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h3

end RapidDecay
