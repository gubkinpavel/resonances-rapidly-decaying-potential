module

public import RapidDecay.DirectL2
public import RapidDecay.LineInterp

/-!
# From a weighted bound on the real line to all lines

An even entire function `H ≥ 0` on `ℝ` with `H(k) = O((1+|Re k|)² exp(C(1+|Im k|)^ρ))` and
`∫ (1+x²)^ε H(x) dx < ∞` satisfies the assumption of the realization theorem.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Complex Set Metric

namespace RapidDecay

variable {H : ℂ → ℂ} {δ C ε : ℝ}

/-- The bound for the factor `Z`. -/
theorem factor_growth {Z : ℂ → ℂ} {C0 : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hC0 : 0 < C0)
    (hb : ∀ k : ℂ, ‖H k‖ ≤ (1 + |k.re|) ^ 2 * Real.exp (C * (1 + |k.im|) ^ rho δ))
    (hZ : ∀ z : ℂ, ‖Z z‖ ^ 2 ≤ C0 * (2 + |z.im|) ^ C0 *
      sSup ((fun ζ => ‖H ζ‖) '' closedBall z 1)) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ k : ℂ, ‖Z k‖ ≤ (1 + |k.re|) * Real.exp (C' * (1 + |k.im|) ^ rho δ) := by
  have hρ := one_le_rho hδ
  refine ⟨4 * C0 + 2 * C0 + C * 2 ^ rho δ, by positivity, fun k => ?_⟩
  set X := (1 + |k.im|) ^ rho δ
  have hX : 1 ≤ X := one_le_rpow_rho hδ k.im
  have hX' : 1 + |k.im| ≤ X := le_rpow_rho hδ k.im
  have h1 : sSup ((fun ζ => ‖H ζ‖) '' closedBall k 1) ≤
      4 * (1 + |k.re|) ^ 2 * Real.exp (C * 2 ^ rho δ * X) := by
    refine Real.sSup_le ?_ (by positivity)
    rintro _ ⟨ζ, hζ, rfl⟩
    rw [mem_closedBall, dist_eq_norm] at hζ
    have a1 : |ζ.re| ≤ |k.re| + 1 := by
      have := (abs_re_le_norm (ζ - k)).trans hζ
      rw [sub_re] at this
      linarith [abs_sub_abs_le_abs_sub ζ.re k.re]
    have a2 : |ζ.im| ≤ |k.im| + 1 := by
      have := (abs_im_le_norm (ζ - k)).trans hζ
      rw [sub_im] at this
      linarith [abs_sub_abs_le_abs_sub ζ.im k.im]
    refine (hb ζ).trans ?_
    have a3 : (1 + |ζ.im|) ^ rho δ ≤ 2 ^ rho δ * X := by
      rw [← Real.mul_rpow two_pos.le (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (by linarith [abs_nonneg k.im]) (by linarith)
    have a4 : (1 + |ζ.re|) ^ 2 ≤ 4 * (1 + |k.re|) ^ 2 := by
      have : 1 + |ζ.re| ≤ 2 * (1 + |k.re|) := by linarith [abs_nonneg k.re]
      calc _ ≤ (2 * (1 + |k.re|)) ^ 2 := by gcongr
        _ = _ := by ring
    refine mul_le_mul a4 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left a3 hC
  have h2 : (2 + |k.im|) ^ C0 ≤ Real.exp (2 * C0 * X) := by
    have b1 : 2 + |k.im| ≤ Real.exp (2 * X) := by
      linarith [Real.add_one_le_exp (2 * X), abs_nonneg k.im]
    calc _ ≤ Real.exp (2 * X) ^ C0 := Real.rpow_le_rpow (by positivity) b1 hC0.le
      _ = _ := by rw [← Real.exp_mul]; ring_nf
  have h3 : ‖Z k‖ ^ 2 ≤ ((1 + |k.re|) * Real.exp ((4 * C0 + 2 * C0 + C * 2 ^ rho δ) * X)) ^ 2 := by
    calc _ ≤ C0 * Real.exp (2 * C0 * X) *
          (4 * (1 + |k.re|) ^ 2 * Real.exp (C * 2 ^ rho δ * X)) :=
          (hZ k).trans (mul_le_mul (mul_le_mul_of_nonneg_left h2 hC0.le) h1
            (Real.sSup_nonneg (by rintro _ ⟨ζ, -, rfl⟩; exact norm_nonneg _)) (by positivity))
      _ = (1 + |k.re|) ^ 2 * (4 * C0 * Real.exp ((2 * C0 + C * 2 ^ rho δ) * X)) := by
          rw [add_mul, Real.exp_add]; ring
      _ ≤ (1 + |k.re|) ^ 2 * Real.exp ((4 * C0 + (2 * C0 + C * 2 ^ rho δ)) * X) := by
          gcongr; exact mul_exp_le (by positivity) hX
      _ ≤ (1 + |k.re|) ^ 2 * Real.exp ((4 * C0 + 2 * C0 + C * 2 ^ rho δ) * X) ^ 2 := by
          rw [← add_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact le_self_pow₀ (Real.one_le_exp (by positivity)) two_ne_zero
      _ = _ := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h3

/-- **From the real line to all lines.** -/
theorem lineL1_of_weight (hδ : 0 < δ) (dH : Differentiable ℂ H) (eH : ∀ z, H (-z) = H z)
    (pH : ∀ x : ℝ, (H x).im = 0 ∧ 0 ≤ (H x).re) (hC : 0 ≤ C) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hb : ∀ k : ℂ, ‖H k‖ ≤ (1 + |k.re|) ^ 2 * Real.exp (C * (1 + |k.im|) ^ rho δ))
    (hi : Integrable fun x : ℝ => (1 + x ^ 2) ^ ε * ‖H x‖) :
    ∃ C' : ℝ, 0 ≤ C' ∧ LineL1 H δ C' := by
  obtain ⟨C0, hC0, hF⟩ := symmetric_factorization'
  obtain ⟨Z, dZ, sZ, mZ, bZ⟩ := hF H dH eH pH
  obtain ⟨C1, hC1, h1⟩ := factor_growth hδ hC hC0 hb bZ
  have e : ∀ x : ℝ, ‖Z x‖ ^ 2 = ‖H x‖ := fun x => by
    have := sZ x
    rw [conj_ofReal] at this
    rw [← mZ, norm_mul, this, RCLike.norm_conj, sq]
  obtain ⟨C2, hC2, h2⟩ := lineL2_of_weight hδ hC1 dZ hε hε' h1 (by simpa only [e] using hi)
  refine ⟨C2, hC2, ?_⟩
  have := h2.lineL1 dZ.continuous
  simpa only [mZ] using this

/-- Integrability of an even continuous function from the integrability at infinity. -/
theorem integrable_of_even_tail {f : ℝ → ℝ} (hf : Continuous f) (he : ∀ x, f (-x) = f x)
    (hi : IntegrableOn f (Ioi 1)) : Integrable f := by
  have h1 : IntegrableOn f (Iio (-1)) := by
    have := hi.comp_neg
    simpa [he] using this
  have h2 : IntegrableOn f (Icc (-1) 1) := hf.continuousOn.integrableOn_compact isCompact_Icc
  rw [← integrableOn_univ]
  refine ((h1.union h2).union hi).mono_set fun x _ => ?_
  rcases lt_or_ge x (-1) with h | h
  · exact Or.inl (Or.inl h)
  · rcases le_or_gt x 1 with h' | h'
    · exact Or.inl (Or.inr ⟨h, h'⟩)
    · exact Or.inr h'

end RapidDecay
