module

public import RapidDecay.BornLine
public import RapidDecay.Realize

/-!
# Bounds on the lines for potentials of the class `𝒲_δ`

Lemma 9.2: the integrals of `|2ikB(k)|²` over the horizontal lines are `O(exp(C(1+|y|)^ρ))`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

variable {V : ℝ → ℝ} {δ : ℝ}

/-- Lemma 9.1 for `V²`. -/
theorem DecayClass.sq_moment_le (hδ : 0 < δ) (h : DecayClass δ V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ℝ, 0 ≤ v → Integrable (fun t => V t ^ 2 * Real.exp (v * |t|)) ∧
      ∫ t, V t ^ 2 * Real.exp (v * |t|) ≤ Real.exp (C * (1 + v) ^ rho δ) := by
  obtain ⟨hV, c, hc, hi⟩ := h
  have hρ := one_lt_rho hδ
  set K := (c ^ (1 / δ))⁻¹
  have hK : 0 ≤ K := by positivity
  set N := ∫ t, V t ^ 2 * Real.exp (c * |t| ^ (1 + δ))
  have hN : 0 ≤ N := integral_nonneg fun t => by positivity
  refine ⟨N + K, by positivity, fun v hv => ?_⟩
  have h1 : 1 ≤ (1 + v) ^ rho δ := Real.one_le_rpow (by linarith) (by linarith)
  have hp : ∀ t : ℝ, V t ^ 2 * Real.exp (v * |t|) ≤
      Real.exp (K * (1 + v) ^ rho δ) * (V t ^ 2 * Real.exp (c * |t| ^ (1 + δ))) := fun t => by
    have h2 := linear_le_rpow' hδ (a := v) (t := |t|) hv hc (abs_nonneg t)
    have h3 : v ^ rho δ ≤ (1 + v) ^ rho δ := by gcongr; linarith
    rw [mul_left_comm, ← Real.exp_add]
    gcongr
    nlinarith
  have hm : AEStronglyMeasurable fun t => V t ^ 2 * Real.exp (v * |t|) :=
    (hV.aestronglyMeasurable.pow 2).mul (by fun_prop : Continuous fun t : ℝ =>
      Real.exp (v * |t|)).aestronglyMeasurable
  have hi' : Integrable fun t => V t ^ 2 * Real.exp (v * |t|) :=
    (hi.const_mul (Real.exp (K * (1 + v) ^ rho δ))).mono' hm (Eventually.of_forall fun t => by
      rw [Real.norm_of_nonneg (by positivity)]; exact hp t)
  refine ⟨hi', (integral_mono hi' (hi.const_mul _) hp).trans ?_⟩
  rw [integral_const_mul, mul_comm]
  exact mul_exp_le hN h1

theorem fourier_line_eq (q : ℝ → ℂ) (y u : ℝ) : ∫ t : ℝ, cexp (2 * I * (-ln y u) * t) * q t =
    ft2 (fun t => q t * (Real.exp (2 * y * t) : ℂ)) (-u) := by
  rw [ft2]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have e : 2 * I * (-ln y u) * t = (2 * y * t : ℝ) + 2 * I * t * (-u : ℝ) := by
    simp only [ln]; push_cast; linear_combination (-2 * (y : ℂ) * t) * I_sq
  simp only [e, Complex.exp_add, ofReal_exp]
  ring

theorem DecayClass.fourier_line (hδ : 0 < δ) (h : DecayClass δ V) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ,
    Integrable (fun u => ‖∫ t : ℝ, cexp (2 * I * (-ln y u) * t) * cpx V t‖ ^ 2) ∧
      ∫ u, ‖∫ t : ℝ, cexp (2 * I * (-ln y u) * t) * cpx V t‖ ^ 2 ≤
        Real.pi * Real.exp (C * (1 + |y|) ^ rho δ) := by
  obtain ⟨C, hC, hs⟩ := h.sq_moment_le hδ
  have hem := (h.em hδ).ofReal
  refine ⟨C * 4 ^ rho δ, by positivity, fun y => ?_⟩
  obtain ⟨i1, i2⟩ := hs (4 * |y|) (by positivity)
  set f : ℝ → ℂ := fun t => cpx V t * (Real.exp (2 * y * t) : ℂ)
  have hce : Continuous fun t : ℝ => (Real.exp (2 * y * t) : ℂ) := by fun_prop
  have f1 : Integrable f := by
    refine (integrable_exp2_mul hem (-(y * I))).congr (Eventually.of_forall fun t => ?_)
    simp only [f, ofReal_exp]
    rw [mul_comm]; congr 2; push_cast; linear_combination (-2 * (y : ℂ) * t) * I_sq
  have hn : ∀ t, ‖f t‖ ^ 2 ≤ V t ^ 2 * Real.exp (4 * |y| * |t|) := fun t => by
    simp only [f, norm_mul, norm_real, mul_pow, Real.norm_eq_abs, sq_abs, Real.abs_exp,
      ← Real.exp_natCast_mul]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (sq_nonneg _)
    have := le_abs_self (y * t)
    rw [abs_mul] at this
    push_cast; nlinarith
  have hfm : AEStronglyMeasurable f := hem.1.mul hce.aestronglyMeasurable
  have i3 : Integrable fun t => ‖f t‖ ^ 2 := i1.mono' (hfm.norm.pow 2)
    (Eventually.of_forall fun t => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hn t)
  have f2 : MemLp f 2 := (memLp_two_iff_integrable_sq_norm hfm).2 i3
  simp only [fourier_line_eq]
  refine ⟨(integrable_ft2_sq f1 f2).comp_neg, ?_⟩
  rw [integral_neg_eq_self (fun u => ‖ft2 f u‖ ^ 2), integral_ft2_sq f1 f2]
  gcongr
  refine ((integral_mono i3 i1 hn).trans i2).trans (Real.exp_le_exp.2 ?_)
  rw [mul_assoc, ← Real.mul_rpow (by norm_num) (by positivity)]
  have h0 := abs_nonneg y
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith)
    (by linarith [one_lt_rho hδ])) hC

/-- The remainder in the Born approximation is `O(exp(C(1+|y|)^ρ)/|k|)`. -/
theorem DecayClass.born_bound (hδ : 0 < δ) (h : DecayClass δ V) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℂ, 1 ≤ ‖k‖ →
    ‖bJ (cpx V) k + ∫ t : ℝ, cexp (2 * I * (-k) * t) * cpx V t‖ ≤
      ‖k‖⁻¹ * Real.exp (C * (1 + |k.im|) ^ rho δ) := by
  have hem := h.em hδ
  have hρ := one_lt_rho hδ
  obtain ⟨C, hC, hM⟩ := h.moment_le hδ
  set A := 6 * cst (cpx V) ^ 3
  have hA : 0 ≤ A := by have := (cst_bounds (cpx V)).1; positivity
  refine ⟨4 * A + 2 * (C * 2 ^ rho δ), by positivity, fun k hk => ?_⟩
  have hX := one_le_rpow_rho hδ k.im
  set X := (1 + |k.im|) ^ rho δ
  have h1 : ∀ s : ℝ, 0 ≤ s → s ≤ 2 * |k.im| →
      ∫ t, |V t| * Real.exp (s * |t|) ≤ Real.exp (C * 2 ^ rho δ * X) := fun s h1 h2 =>
    (hM _ h1).trans (Real.exp_le_exp.2 (by
      rw [mul_assoc]
      gcongr
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      gcongr
      linarith))
  have s1 : sig k ≤ 2 * |k.im| := max_le (by positivity) (by linarith [neg_abs_le k.im])
  have s2 : sig (-k) ≤ 2 * |k.im| :=
    max_le (by positivity) (by rw [neg_im]; linarith [le_abs_self k.im])
  refine (bJ_born hem.ofReal hk ((wtail_cpx_le hem (sig_nonneg _)).trans (h1 _ (sig_nonneg _) s2))
    ((wtail_refl_le hem (sig_nonneg k)).trans (h1 _ (sig_nonneg _) s1))).trans ?_
  gcongr
  refine (poly_le_exp hA (by positivity) (by positivity)).trans (Real.exp_le_exp.2 ?_)
  nlinarith

/-- (9.1): the bounds for the squares. -/
theorem DecayClass.lineL2 (hδ : 0 < δ) (h : DecayClass δ V) :
    ∃ C : ℝ, 0 ≤ C ∧ LineL2 (bJ (cpx V)) δ C := by
  obtain ⟨C1, h1, H1⟩ := h.fourier_line hδ
  obtain ⟨C2, h2, H2⟩ := h.born_bound hδ
  obtain ⟨C3, h3, H3⟩ := h.bJ_bound hδ
  have hc : Continuous (bJ (cpx V)) := (differentiable_bJ (h.em hδ).ofReal).continuous
  have hp := Real.pi_pos
  refine ⟨6 * Real.pi + (C1 + 2 * (C2 + C3)), by positivity, fun y => ?_⟩
  have hX := one_le_rpow_rho hδ y
  obtain ⟨i1, i2⟩ := H1 y
  set X := (1 + |y|) ^ rho δ
  set D := Real.exp ((C2 + C3) * X)
  have hD : 0 < D := Real.exp_pos _
  have key : ∀ u, ‖bJ (cpx V) (ln y u)‖ ^ 2 ≤
      2 * ‖∫ t : ℝ, cexp (2 * I * (-ln y u) * t) * cpx V t‖ ^ 2 + 4 * D ^ 2 * (1 + u ^ 2)⁻¹ :=
    fun u => by
      have hu : u ^ 2 ≤ ‖ln y u‖ ^ 2 := by
        rw [← sq_abs u]; gcongr; simpa using abs_re_le_norm (ln y u)
      have hu0 : (0 : ℝ) < 1 + u ^ 2 := by positivity
      set F := ∫ t : ℝ, cexp (2 * I * (-ln y u) * t) * cpx V t
      by_cases hk : 1 ≤ ‖ln y u‖
      · have h4 := H2 _ hk
        rw [ln_im] at h4
        have h5 : ‖bJ (cpx V) (ln y u) + F‖ ≤ ‖ln y u‖⁻¹ * D := h4.trans (by
          simp only [D, X]; gcongr; linarith)
        have h6 : ‖bJ (cpx V) (ln y u)‖ ≤ ‖bJ (cpx V) (ln y u) + F‖ + ‖F‖ := by
          simpa using norm_sub_le (bJ (cpx V) (ln y u) + F) F
        have h7 : (‖ln y u‖⁻¹) ^ 2 ≤ 2 * (1 + u ^ 2)⁻¹ := by
          rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hu0, inv_mul_le_iff₀ (by positivity)]
          nlinarith
        calc _ ≤ (‖bJ (cpx V) (ln y u) + F‖ + ‖F‖) ^ 2 := by gcongr
          _ ≤ 2 * ‖F‖ ^ 2 + 2 * ‖bJ (cpx V) (ln y u) + F‖ ^ 2 := by
              nlinarith [sq_nonneg (‖bJ (cpx V) (ln y u) + F‖ - ‖F‖)]
          _ ≤ 2 * ‖F‖ ^ 2 + 2 * (‖ln y u‖⁻¹ * D) ^ 2 := by gcongr
          _ = 2 * ‖F‖ ^ 2 + 2 * D ^ 2 * (‖ln y u‖⁻¹) ^ 2 := by ring
          _ ≤ 2 * ‖F‖ ^ 2 + 2 * D ^ 2 * (2 * (1 + u ^ 2)⁻¹) := by gcongr
          _ = _ := by ring
      · push Not at hk
        have h4 := H3 (ln y u)
        rw [ln_im] at h4
        have h5 : ‖bJ (cpx V) (ln y u)‖ ≤ D := h4.trans (by simp only [D, X]; gcongr; linarith)
        have h6 : (1 / 2 : ℝ) ≤ (1 + u ^ 2)⁻¹ := by
          rw [one_div]; gcongr
          nlinarith [norm_nonneg (ln y u)]
        calc _ ≤ D ^ 2 := by gcongr
          _ ≤ 0 + 4 * D ^ 2 * (1 / 2) := by nlinarith [sq_nonneg D]
          _ ≤ _ := by gcongr; positivity
  have hi := (i1.const_mul 2).add (integrable_inv_one_add_sq.const_mul (4 * D ^ 2))
  have i3 : Integrable fun u => ‖bJ (cpx V) (ln y u)‖ ^ 2 :=
    hi.mono' ((hc.comp (continuous_ln y)).norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun u => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact key u)
  refine ⟨i3, (integral_mono i3 hi key).trans ?_⟩
  rw [integral_add' (i1.const_mul 2) (integrable_inv_one_add_sq.const_mul _), integral_const_mul,
    integral_const_mul, integral_univ_inv_one_add_sq]
  refine le_trans ?_ (mul_exp_le (by positivity) hX)
  have e1 : D ^ 2 = Real.exp (2 * (C2 + C3) * X) := by
    rw [← Real.exp_natCast_mul]; push_cast; ring_nf
  have e2 : Real.exp (C1 * X) ≤ Real.exp ((C1 + 2 * (C2 + C3)) * X) := by gcongr; linarith
  have e3 : D ^ 2 ≤ Real.exp ((C1 + 2 * (C2 + C3)) * X) := by rw [e1]; gcongr; linarith
  calc _ ≤ 2 * (Real.pi * Real.exp ((C1 + 2 * (C2 + C3)) * X)) +
        4 * Real.exp ((C1 + 2 * (C2 + C3)) * X) * Real.pi := by gcongr; exact i2.trans (by gcongr)
    _ = _ := by ring

/-- The Cauchy–Schwarz inequality on the lines. -/
theorem LineL2.lineL1 {Z : ℂ → ℂ} {δ C : ℝ} (hc : Continuous Z) (hL : LineL2 Z δ C) :
    LineL1 (fun k => Z k * Z (-k)) δ C := fun y => by
  have en : ∀ u, -ln y u = ln (-y) (-u) := fun u => by simp only [ln]; push_cast; ring
  obtain ⟨i1, i2⟩ := hL y
  obtain ⟨i3, i4⟩ := hL (-y)
  rw [abs_neg] at i4
  have i5 := i3.comp_neg
  have i6 := integral_neg_eq_self (fun u => ‖Z (ln (-y) u)‖ ^ 2) volume
  have hle : ∀ u, ‖Z (ln y u) * Z (-ln y u)‖ ≤
      (1 / 2) * (‖Z (ln y u)‖ ^ 2 + ‖Z (ln (-y) (-u))‖ ^ 2) := fun u => by
    rw [norm_mul, en]
    nlinarith [sq_nonneg (‖Z (ln y u)‖ - ‖Z (ln (-y) (-u))‖)]
  have hi := (i1.add i5).const_mul (1 / 2)
  have i7 : Integrable fun u => Z (ln y u) * Z (-ln y u) :=
    hi.mono' (Continuous.aestronglyMeasurable (by have := continuous_ln y; fun_prop))
      (Eventually.of_forall hle)
  refine ⟨i7, (integral_mono i7.norm hi hle).trans ?_⟩
  rw [integral_const_mul, integral_add' i1 i5]
  linarith

/-- `𝒰 - 4k²` is integrable on the lines. -/
theorem DecayClass.lineL1 (hδ : 0 < δ) (h : DecayClass δ V) :
    ∃ C : ℝ, 0 ≤ C ∧ LineL1 (fun k => wU V k - 4 * k ^ 2) δ C := by
  obtain ⟨C, hC, hL⟩ := h.lineL2 hδ
  have e : ∀ k, wU V k - 4 * k ^ 2 = bJ (cpx V) k * bJ (cpx V) (-k) := fun k => by
    rw [← wJ_unit (h.em hδ).ofReal k, wU]; ring
  simp only [e]
  exact ⟨C, hC, hL.lineL1 (differentiable_bJ (h.em hδ).ofReal).continuous⟩

end RapidDecay
