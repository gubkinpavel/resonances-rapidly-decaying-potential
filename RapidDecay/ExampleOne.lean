module

public import RapidDecay.ExampleCosh
public import RapidDecay.CompactSupport
public import RapidDecay.ConvExponent
public import RapidDecay.FullDeriv

/-!
# A potential whose Jost function has order one and infinite type
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Complex Set Topology
open scoped ComplexConjugate ENNReal

namespace RapidDecay

variable {V : ℝ → ℝ} {C c : ℝ}

theorem coshB_bound : ∃ D : ℝ, 0 ≤ D ∧ ∀ k, ‖coshB k‖ ≤
    D * Real.exp (ylog k.im) * ((1 + ‖k‖) ^ 4)⁻¹ := by
  set L := ∫ t : ℝ, Real.exp (-|t|) with hL
  have L0 : 0 ≤ L := integral_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨8 * 16 * L, by positivity, fun k => ?_⟩
  have b0 : ChBdd ech 1 := ⟨ech_continuous, fun t => by
    rw [abs_of_pos (ech_pos t), one_mul]
    exact le_mul_of_one_le_left (ech_pos t).le (Real.one_le_exp (by positivity))⟩
  have h1 : ‖coshB k‖ ≤ 1 * Real.exp (ylog k.im) * L := by
    rw [coshB, norm_neg]; exact b0.norm_integral_le zero_le_one k
  obtain ⟨F, hF, h2⟩ := coshB_fourth k
  have h3 : ‖k‖ ^ 4 * ‖coshB k‖ ≤ 15 * Real.exp (ylog k.im) * L := by
    rw [← norm_pow, ← norm_mul, h2, norm_neg]; exact hF.norm_integral_le (by norm_num) k
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have h4 : (1 + ‖k‖) ^ 4 ≤ 8 * (1 + ‖k‖ ^ 4) := by
    nlinarith [sq_nonneg (1 - ‖k‖), sq_nonneg (1 - ‖k‖ ^ 2), sq_nonneg (‖k‖ * (1 - ‖k‖)),
      norm_nonneg k, sq_nonneg (1 + ‖k‖ ^ 2 - 2 * ‖k‖)]
  calc _ ≤ ‖coshB k‖ * (8 * (1 + ‖k‖ ^ 4)) := mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
    _ = 8 * (‖coshB k‖ + ‖k‖ ^ 4 * ‖coshB k‖) := by ring
    _ ≤ 8 * (1 * Real.exp (ylog k.im) * L + 15 * Real.exp (ylog k.im) * L) := by gcongr
    _ = _ := by ring

theorem ylog_mono {y Y : ℝ} (h : |y| ≤ |Y|) : ylog y ≤ ylog Y := by
  rw [ylog, ylog]
  have := abs_nonneg y
  have h1 : Real.log (2 * (|y| + 5)) ≤ Real.log (2 * (|Y| + 5)) :=
    Real.log_le_log (by positivity) (by linarith)
  exact mul_le_mul (by linarith) h1 (Real.log_nonneg (by linarith)) (by positivity)

theorem coshB_differentiable : Differentiable ℂ coshB := by
  have b0 : ChBdd ech 1 := ⟨ech_continuous, fun t => by
    rw [abs_of_pos (ech_pos t), one_mul]
    exact le_mul_of_one_le_left (ech_pos t).le (Real.one_le_exp (by positivity))⟩
  refine Differentiable.neg ?_
  rw [← differentiableOn_univ]
  refine differentiableOn_integral isOpen_univ
    (fun k _ => (b0.integrable zero_le_one k).aestronglyMeasurable)
    (fun t => (Differentiable.differentiableOn (by fun_prop))) fun k₀ _ => ?_
  refine ⟨1, one_pos, fun t => 1 * Real.exp (ylog (|k₀.im| + 1)) * Real.exp (-|t|),
    integrable_exp_neg_abs'.const_mul _, fun k hk t => (b0.le zero_le_one k t).trans ?_⟩
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_one)
    (Real.exp_pos _).le
  refine ylog_mono ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ |k₀.im| + 1)]
  rw [Metric.mem_ball, dist_eq_norm] at hk
  have h1 : |k.im - k₀.im| < 1 := (by simpa using abs_im_le_norm (k - k₀) : _ ≤ _).trans_lt hk
  have := abs_sub_abs_le_abs_sub k.im k₀.im
  linarith

theorem coshB_neg (k : ℂ) : coshB (-k) = coshB k := by
  rw [coshB, coshB, ← integral_neg_eq_self]
  congr 2
  funext t
  rw [ech, ech, Real.cosh_neg]
  congr 2
  push_cast; ring

theorem coshB_conj (k : ℂ) : coshB (-conj k) = conj (coshB k) := by
  rw [coshB, coshB, map_neg, ← integral_conj]
  congr 2
  funext t
  rw [map_mul, conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp

/-- The values on the imaginary axis. -/
theorem coshB_im (y : ℝ) : coshB (y * I) = ((-∫ t : ℝ, Real.exp (y * t) * ech t : ℝ) : ℂ) := by
  rw [coshB, ofReal_neg, ← integral_complex_ofReal]
  congr 2
  funext t
  push_cast
  congr 2
  linear_combination (-(y * t : ℂ)) * I_mul_I

theorem coshB_im_int (y : ℝ) : Integrable fun t : ℝ => Real.exp (y * t) * ech t := by
  have b0 : ChBdd ech 1 := ⟨ech_continuous, fun t => by
    rw [abs_of_pos (ech_pos t), one_mul]
    exact le_mul_of_one_le_left (ech_pos t).le (Real.one_le_exp (by positivity))⟩
  refine (b0.integrable zero_le_one (y * I)).norm.congr (.of_forall fun t => ?_)
  simp only
  rw [norm_mul, norm_real, Real.norm_of_nonneg (ech_pos t).le, Complex.norm_exp]
  congr 2; simp

theorem coshB_zero : (coshB 0).re < 0 := by
  have h := coshB_im 0
  rw [ofReal_zero, zero_mul] at h
  rw [h, ofReal_re, neg_lt_zero, integral_pos_iff_support_of_nonneg
    (fun t => mul_nonneg (Real.exp_pos _).le (ech_pos t).le) (coshB_im_int 0)]
  have : (Function.support fun t : ℝ => Real.exp (0 * t) * ech t) = univ :=
    eq_univ_of_forall fun t => (mul_pos (Real.exp_pos _) (ech_pos t)).ne'
  rw [this]; simp

/-- The lower bound on the imaginary axis. -/
theorem coshB_im_ge {y : ℝ} (hy : 1 ≤ y) :
    Real.exp (y * Real.log y - Real.exp 1 * y) ≤ ∫ t : ℝ, Real.exp (y * t) * ech t := by
  have y0 : 0 < y := by linarith
  set L := Real.log y with hL
  have L0 : 0 ≤ L := Real.log_nonneg hy
  calc Real.exp (y * L - Real.exp 1 * y) =
        ∫ _ in Icc L (L + 1), Real.exp (y * L - Real.exp 1 * y) := by simp
    _ ≤ ∫ t in Icc L (L + 1), Real.exp (y * t) * ech t := by
        refine setIntegral_mono_on (integrableOn_const (by simp)) (coshB_im_int y).integrableOn
          measurableSet_Icc fun t ht => ?_
        rw [ech, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h1 := cosh_le_exp t
        rw [abs_of_nonneg (L0.trans ht.1)] at h1
        have h2 : Real.exp t ≤ Real.exp 1 * y := by
          calc Real.exp t ≤ Real.exp (1 + L) := Real.exp_le_exp.2 (by linarith [ht.2])
            _ = _ := by rw [Real.exp_add, hL, Real.exp_log y0]
        nlinarith [ht.1]
    _ ≤ _ := setIntegral_le_integral (coshB_im_int y)
        (.of_forall fun t => mul_nonneg (Real.exp_pos _).le (ech_pos t).le)

/-- Double exponential decay implies (1.4) for every `δ`. -/
theorem pointwise_of_double (hc : 0 < c)
    (h : ∀ x : ℝ, |V x| ≤ C * Real.exp (-c * Real.exp (2 * |x|))) {δ : ℝ} :
    PointwiseDecay δ V := by
  have h1 : ∀ᶠ x : ℝ in atTop, ‖x ^ (1 + δ)‖ ≤ c * ‖Real.exp (2 * x)‖ :=
    (isLittleO_rpow_exp_pos_mul_atTop (1 + δ) (by norm_num : (0 : ℝ) < 2)).def hc
  obtain ⟨X, hX⟩ := eventually_atTop.1 h1
  refine ⟨|C|, 1, X, one_pos, fun x hx => (h x).trans ?_⟩
  refine mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg _)
  have h2 := hX |x| hx
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le] at h2
  linarith

end RapidDecay
