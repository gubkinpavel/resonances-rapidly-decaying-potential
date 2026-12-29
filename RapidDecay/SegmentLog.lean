module

public import RapidDecay.LocalPoly
public import RapidDecay.Transmission

/-!
# The logarithm of `𝒰` on a segment of the real line

If `g ≥ 0` is integrable, then the norm of `log 𝒰(x+Rt) - 2 log(1+|x|)` in `L¹(-1,1)` is `O(R)`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

variable {S : ℂ → ℕ} {σ A : ℝ} {q m : ℕ} {Q : Polynomial ℝ}

theorem segment_log : ∃ A : ℝ, 0 ≤ A ∧ ∀ x R : ℝ, 1 ≤ R →
    IntervalIntegrable (fun t : ℝ => Real.log (x + R * t) - Real.log (1 + |x|)) volume (-1) 1 ∧
      ∫ t in (-1 : ℝ)..1, |Real.log (x + R * t) - Real.log (1 + |x|)| ≤ A * R := by
  obtain ⟨L, hL, hl⟩ := integral_abs_log_le
  refine ⟨L + 6, by positivity, fun x R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  have h1x : 0 ≤ Real.log (1 + |x|) := Real.log_nonneg (by linarith [abs_nonneg x])
  have i1 : IntervalIntegrable (fun t : ℝ => Real.log (x + R * t) - Real.log (1 + |x|)) volume
      (-1) 1 := by
    refine IntervalIntegrable.sub ?_ intervalIntegrable_const
    have h2 : IntervalIntegrable Real.log volume (x + R * (-1)) (x + R * 1) :=
      intervalIntegral.intervalIntegrable_log'
    have := (h2.comp_add_left x).comp_mul_left (c := R)
    have e1 : (x + R * (-1) - x) / R = -1 := by field_simp; ring
    have e2 : (x + R * 1 - x) / R = 1 := by field_simp; ring
    rwa [e1, e2] at this
  refine ⟨i1, ?_⟩
  rcases le_or_gt |x| (2 * R) with hx | hx
  · obtain ⟨i2, i3⟩ := hl ((-x / R : ℝ) : ℂ) (by
      rw [norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hR0, div_le_iff₀ hR0]; exact hx)
    have e : ∀ t : ℝ, ‖(t : ℂ) - ((-x / R : ℝ) : ℂ)‖ = |t - -x / R| := fun t => by
      rw [← ofReal_sub, norm_real, Real.norm_eq_abs]
    simp only [e, Real.log_abs] at i2 i3
    have hle : ∀ t ∈ Icc (-1 : ℝ) 1, t ≠ -x / R →
        |Real.log (x + R * t) - Real.log (1 + |x|)| ≤ |Real.log (t - -x / R)| + 3 * R := fun t _ ht => by
      have e3 : x + R * t = R * (t - -x / R) := by field_simp; ring
      rw [e3, Real.log_mul hR0.ne' (sub_ne_zero.2 ht)]
      have h2 := Real.log_nonneg hR
      have h3 := Real.log_le_sub_one_of_pos hR0
      have h4 := Real.log_le_sub_one_of_pos (show 0 < 1 + |x| by positivity)
      have h5 := abs_add_le (Real.log R - Real.log (1 + |x|)) (Real.log (t - -x / R))
      have h6 : |Real.log R - Real.log (1 + |x|)| ≤ 3 * R := abs_le.2 ⟨by linarith, by linarith⟩
      calc _ = |Real.log R - Real.log (1 + |x|) + Real.log (t - -x / R)| := by congr 1; ring
        _ ≤ _ := by linarith
    have hae : ∀ᵐ t : ℝ, t ≠ -x / R := by simp [ae_iff, measure_singleton]
    calc _ ≤ ∫ t in (-1 : ℝ)..1, (|Real.log (t - -x / R)| + 3 * R) := by
          refine intervalIntegral.integral_mono_ae_restrict (by norm_num) i1.abs
            (i2.add intervalIntegrable_const) ?_
          filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Icc] with t h1 h2
          exact hle t h2 h1
      _ ≤ L + 6 * R := by
          rw [intervalIntegral.integral_add i2 intervalIntegrable_const]
          simp only [intervalIntegral.integral_const, smul_eq_mul]; linarith
      _ ≤ _ := by nlinarith
  · have hle : ∀ t ∈ Icc (-1 : ℝ) 1, |Real.log (x + R * t) - Real.log (1 + |x|)| ≤ 3 := fun t ht => by
      have h1 : |R * t| ≤ |x| / 2 := by
        rw [abs_mul, abs_of_pos hR0]
        have := abs_le.2 ht
        nlinarith
      have h2 : |x| / 2 ≤ |x + R * t| := by
        have := abs_sub_abs_le_abs_sub x (-(R * t))
        rw [sub_neg_eq_add, abs_neg] at this; linarith
      have h3 : |x + R * t| ≤ 2 * |x| := (abs_add_le _ _).trans (by linarith [abs_nonneg x])
      have h4 : 0 < |x + R * t| := by linarith
      have h5 : 0 < 1 + |x| := by positivity
      rw [← Real.log_abs (x + R * t), ← Real.log_div h4.ne' h5.ne']
      have h6 : 0 < |x + R * t| / (1 + |x|) := by positivity
      refine abs_le.2 ⟨?_, ?_⟩
      · have h7 := Real.log_le_sub_one_of_pos (inv_pos.2 h6)
        rw [Real.log_inv, inv_div] at h7
        have : (1 + |x|) / |x + R * t| ≤ 4 := by rw [div_le_iff₀ h4]; linarith
        linarith
      · have h7 := Real.log_le_sub_one_of_pos h6
        have : |x + R * t| / (1 + |x|) ≤ 2 := by rw [div_le_iff₀ h5]; linarith
        linarith
    calc _ ≤ ∫ _t in (-1 : ℝ)..1, (3 : ℝ) :=
          intervalIntegral.integral_mono_on (by norm_num) i1.abs intervalIntegrable_const hle
      _ ≤ _ := by
          simp only [intervalIntegral.integral_const, smul_eq_mul]
          nlinarith

theorem logPot_zero_right (x : ℝ) :
    logPot S q m Q x = logPot S q 0 Q x + 2 * m * Real.log x := by
  simp only [logPot, Nat.cast_zero]; ring

/-- `log |𝒰₀(x)|` in terms of `g`. -/
theorem log_calU_zero (h : GenSum 2 q S) (hS : ∀ z, S z ≠ 0 → z.im ≠ 0) {x : ℝ}
    (hx : 0 < x) : Real.log ‖calU S q 0 Q x‖ =
      Real.log 4 + logPot S q m Q x + 2 * (1 - (m : ℝ)) * Real.log x := by
  rw [← exp_logPot h hS zero_le_one Q hx, Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_exp, Real.log_mul (by norm_num) (by positivity), Real.log_pow,
    logPot_zero_right (m := m)]
  push_cast; ring

/-- The function `g` extended to the real line is integrable. -/
theorem integrable_logPot (h : GenSum 2 q S) (hS : ∀ z, S z ≠ 0 → z.im ≠ 0)
    (hi : IntegrableOn (logPot S q m Q) (Ioi 1)) : Integrable fun x : ℝ =>
      Real.log ‖calU S q 0 Q x‖ - Real.log 4 - 2 * (1 - (m : ℝ)) * Real.log x := by
  set φ : ℝ → ℝ := fun x => Real.log ‖calU S q 0 Q x‖ - Real.log 4 - 2 * (1 - (m : ℝ)) * Real.log x
  have hφ : ∀ x, 0 < x → φ x = logPot S q m Q x := fun x hx => by
    simp only [φ]; rw [log_calU_zero (m := m) h hS hx]; ring
  have heven : ∀ x, φ (-x) = φ x := fun x => by simp only [φ, ofReal_neg, calU_neg, Real.log_neg_eq_log]
  have hne : ∀ x : ℝ, calU S q 0 Q x ≠ 0 := fun x => by
    rw [calU_eq]
    refine mul_ne_zero (mul_ne_zero (by simp) (Complex.exp_ne_zero _)) (genProd_ne_zero_real h hS x)
  have h1 : IntegrableOn φ (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one (α := ℝ))]
    refine IntegrableOn.union ?_ (hi.congr_fun (fun x hx => (hφ x (zero_lt_one.trans hx)).symm)
      measurableSet_Ioi)
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine (IntervalIntegrable.sub ?_ intervalIntegrable_const).sub
      (intervalIntegral.intervalIntegrable_log'.const_mul _)
    refine Continuous.intervalIntegrable ?_ _ _
    refine Continuous.log ?_ fun x => norm_ne_zero_iff.2 (hne x)
    exact ((differentiable_calU h 0 Q).continuous.comp continuous_ofReal).norm
  have h2 : IntegrableOn φ (Iic 0) := by
    have h3 : IntegrableOn φ (Ici (-0)) := by rwa [neg_zero, integrableOn_Ici_iff_integrableOn_Ioi]
    exact h3.comp_neg_Iic.congr_fun (fun x _ => heven x) measurableSet_Iic
  have := h2.union h1
  rwa [Iic_union_Ioi, integrableOn_univ] at this

end RapidDecay
