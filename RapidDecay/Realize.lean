module

public import RapidDecay.Flip
public import RapidDecay.Balance
public import RapidDecay.InverseL2
public import RapidDecay.Transmission

/-!
# Realization of an entire function

An even entire function `H ≥ 0` on `ℝ` whose integrals over the horizontal lines are
`O(exp(C(1+|y|)^ρ))` is `|w_V|² - 4k²` for some potential of the class `𝒲_δ`. This is the common part
of the sufficiency in the theorems on full resonance sets and on finite changes.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate ENNReal
open MeasureTheory Filter Topology Complex Set Metric

namespace RapidDecay

variable {H : ℂ → ℂ} {δ C : ℝ} {K : Finset ℝ}

/-- Bounds on the integrals of `‖f‖` over the horizontal lines. -/
def LineL1 (f : ℂ → ℂ) (δ C : ℝ) : Prop :=
  ∀ y : ℝ, Integrable (fun u => f (ln y u)) ∧
    ∫ u, ‖f (ln y u)‖ ≤ Real.exp (C * (1 + |y|) ^ rho δ)

theorem LineL1.lintegral_le (h : LineL1 H δ C) (y : ℝ) :
    ∫⁻ u, ‖H (ln y u)‖ₑ ≤ ENNReal.ofReal (Real.exp (C * (1 + |y|) ^ rho δ)) := by
  rw [← ofReal_integral_norm_eq_lintegral_eNorm (h y).1]
  exact ENNReal.ofReal_le_ofReal (h y).2

/-- The maximum over a disc is bounded by an area integral. -/
theorem norm_ball_le (dH : Differentiable ℂ H) {k ζ : ℂ} (hζ : ζ ∈ closedBall k 1) :
    ENNReal.ofReal Real.pi * ‖H ζ‖ₑ ≤ ∫⁻ z in ball 0 2, ‖H (k + z)‖ₑ := by
  refine (area_mean dH ζ).trans ?_
  have e : ∀ z, ζ + z = k + (z + (ζ - k)) := fun z => by ring
  simp only [e]
  rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball,
    ← lintegral_add_right_eq_self (fun z => (ball 0 2).indicator (fun z => ‖H (k + z)‖ₑ) z) (ζ - k)]
  refine lintegral_mono fun z => ?_
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · have h2 : z + (ζ - k) ∈ ball (0 : ℂ) 2 := by
      rw [mem_ball_zero_iff] at hz ⊢
      have := mem_closedBall_iff_norm.1 hζ
      linarith [norm_add_le z (ζ - k)]
    rw [indicator_of_mem hz, indicator_of_mem h2]
  · rw [indicator_of_notMem hz]; exact zero_le

theorem lintegral_ball_le (dH : Differentiable ℂ H) (h : LineL1 H δ C) (hδ : 0 < δ) (hC : 0 ≤ C)
    (y : ℝ) : ∫⁻ u, ∫⁻ z in ball 0 2, ‖H (ln y u + z)‖ₑ ≤
      ENNReal.ofReal (Real.exp (C * (3 + |y|) ^ rho δ)) * volume (ball (0 : ℂ) 2) := by
  have hc : Continuous fun p : ℝ × ℂ => H (ln y p.1 + p.2) :=
    dH.continuous.comp (((continuous_ln y).comp continuous_fst).add continuous_snd)
  rw [lintegral_lintegral_swap hc.eNorm.measurable.aemeasurable]
  refine (setLIntegral_mono measurable_const fun z hz => ?_).trans_eq (setLIntegral_const _ _)
  have e : ∀ u, ln y u + z = ln (y + z.im) (u + z.re) := fun u => by
    apply Complex.ext <;> simp [ln]
  simp only [e]
  rw [lintegral_add_right_eq_self (fun u => ‖H (ln (y + z.im) u)‖ₑ) z.re]
  refine (h.lintegral_le _).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  have h1 : |y + z.im| ≤ |y| + 2 :=
    (abs_add_le _ _).trans (by linarith [abs_im_le_norm z, mem_ball_zero_iff.1 hz])
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith)
    (by linarith [one_le_rho hδ])) hC

theorem le_rpow_rho (hδ : 0 < δ) (y : ℝ) : 1 + |y| ≤ (1 + |y|) ^ rho δ :=
  Real.self_le_rpow_of_one_le (by linarith [abs_nonneg y]) (one_le_rho hδ)

/-- The symmetric factor of a function that is integrable on the lines. -/
theorem exists_fac (hδ : 0 < δ) (dH : Differentiable ℂ H) (eH : ∀ z, H (-z) = H z)
    (pH : ∀ x : ℝ, (H x).im = 0 ∧ 0 ≤ (H x).re) (hC : 0 ≤ C) (h : LineL1 H δ C) :
    ∃ Z : ℂ → ℂ, Fac H δ Z := by
  obtain ⟨A, A0, hA⟩ := symmetric_factorization'
  obtain ⟨Z, dZ, sZ, mZ, bZ⟩ := hA H dH eH pH
  have hp := Real.pi_pos
  set M : ℝ → ℝ := fun y => 4 * (A * (2 + |y|) ^ A) * Real.exp (C * (3 + |y|) ^ rho δ)
  have M0 : ∀ y, 0 ≤ M y := fun y => by positivity
  have key : ∀ y, ∫⁻ u, ‖‖Z (ln y u)‖ ^ 2‖ₑ ≤ ENNReal.ofReal (M y) := fun y => by
    have hB : 0 ≤ A * (2 + |y|) ^ A := by positivity
    have h1 : ∀ u, ‖‖Z (ln y u)‖ ^ 2‖ₑ ≤ ENNReal.ofReal (A * (2 + |y|) ^ A) *
        (ENNReal.ofReal Real.pi⁻¹ * ∫⁻ z in ball 0 2, ‖H (ln y u + z)‖ₑ) := fun u => by
      obtain ⟨ζ, hζ, hmax⟩ := (isCompact_closedBall (ln y u) 1).exists_sSup_image_eq
        ⟨_, mem_closedBall_self zero_le_one⟩ dH.continuous.norm.continuousOn
      have h2 := bZ (ln y u)
      rw [hmax, ln_im] at h2
      rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]
      refine (ENNReal.ofReal_le_ofReal h2).trans ?_
      rw [ENNReal.ofReal_mul hB]
      gcongr
      have h3 := norm_ball_le dH hζ
      rw [ofReal_norm]
      calc ‖H ζ‖ₑ = ENNReal.ofReal Real.pi⁻¹ * (ENNReal.ofReal Real.pi * ‖H ζ‖ₑ) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hp.ne',
              ENNReal.ofReal_one, one_mul]
        _ ≤ _ := by gcongr
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc _ ≤ ENNReal.ofReal (A * (2 + |y|) ^ A) * (ENNReal.ofReal Real.pi⁻¹ *
          (ENNReal.ofReal (Real.exp (C * (3 + |y|) ^ rho δ)) * volume (ball (0 : ℂ) 2))) := by
          gcongr; exact lintegral_ball_le dH h hδ hC y
      _ = _ := by
          have : volume (ball (0 : ℂ) 2) = ENNReal.ofReal (4 * Real.pi) := by
            rw [Complex.volume_ball, ← ENNReal.ofReal_pow (by norm_num),
              ENNReal.ofReal_mul (by norm_num)]
            congr 1
            · norm_num
            · rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
          rw [this, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; simp only [M]; field_simp
  refine ⟨Z, dZ, sZ, mZ, 4 * A + 2 * A + C * 3 ^ rho δ, by positivity, fun y => ?_⟩
  have hm : AEStronglyMeasurable fun u => ‖Z (ln y u)‖ ^ 2 :=
    ((dZ.continuous.comp (continuous_ln y)).norm.pow 2).aestronglyMeasurable
  have hi : Integrable fun u => ‖Z (ln y u)‖ ^ 2 :=
    ⟨hm, (key y).trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hi, ?_⟩
  have h1 := key y
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hi, ENNReal.ofReal_le_ofReal_iff (M0 y)] at h1
  simp only [Real.norm_of_nonneg (sq_nonneg _)] at h1
  refine h1.trans ?_
  have hX := one_le_rpow_rho hδ y
  have hX' := le_rpow_rho hδ y
  set X := (1 + |y|) ^ rho δ
  have h3 : (3 + |y|) ^ rho δ ≤ 3 ^ rho δ * X := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by linarith [abs_nonneg y])
      (by linarith [one_le_rho hδ])
  have h4 : (2 + |y|) ^ A ≤ Real.exp (2 * A * X) := by
    rw [Real.rpow_def_of_pos (by positivity)]
    refine Real.exp_le_exp.2 ?_
    have := Real.log_le_sub_one_of_pos (show 0 < 2 + |y| by positivity)
    nlinarith
  calc M y ≤ 4 * (A * Real.exp (2 * A * X)) * Real.exp (C * (3 ^ rho δ * X)) := by
        simp only [M]; gcongr
    _ = 4 * A * Real.exp ((2 * A + C * 3 ^ rho δ) * X) := by
        rw [add_mul, Real.exp_add]; ring_nf
    _ ≤ _ := by
        refine (mul_exp_le (by positivity) hX).trans_eq ?_
        ring_nf

/-- **Realization.** The function `4k² + H(k)` is `w_V(k) w_V(-k)`. -/
theorem realize (hδ : 0 < δ) (dH : Differentiable ℂ H) (eH : ∀ z, H (-z) = H z)
    (pH : ∀ x : ℝ, (H x).im = 0 ∧ 0 ≤ (H x).re) (hC : 0 ≤ C) (h : LineL1 H δ C)
    (hpos : ∀ κ ∈ K, 0 < κ) (hK : ∀ κ ∈ K, 4 * ((κ : ℂ) * I) ^ 2 + H (κ * I) = 0)
    (hgap : Interlaced K fun y => H (y * I) = 0) :
    ∃ V : ℝ → ℝ, DecayClass δ V ∧ (∀ k, wU V k = 4 * k ^ 2 + H k) ∧
      ∀ k : ℂ, 0 < k.im → (wJ (cpx V) k = 0 ↔ ∃ κ ∈ K, k = κ * I) := by
  obtain ⟨Z0, h0⟩ := exists_fac hδ dH eH pH hC h
  obtain ⟨Z, hZ, s1, s2⟩ := h0.signs' hδ hpos (fun κ hκ h1 => by
    have h2 := hK κ hκ
    rw [h1, add_zero] at h2
    have := (hpos κ hκ).ne'
    simp [this] at h2) hgap
  obtain ⟨C', C0, hL⟩ := hZ.bd
  have hU : ∀ k, Ub Z k = 4 * k ^ 2 + H k := fun k => by rw [Ub, hZ.mul]
  obtain ⟨V, hV, hb, hw⟩ := inverse_L2 hδ C0 hZ.d hZ.sym hpos
    (fun κ hκ => by rw [hU]; exact hK κ hκ) s1 s2 hL
  refine ⟨V, hV, fun k => ?_, hw⟩
  have h1 := wJ_unit (hV.em hδ).ofReal k
  rw [hb, hZ.mul] at h1
  rw [wU]
  exact (sub_eq_iff_eq_add.1 h1)

end RapidDecay
