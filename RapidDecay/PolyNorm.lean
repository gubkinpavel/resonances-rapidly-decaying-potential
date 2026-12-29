module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Two elementary estimates on a segment

The equivalence of norms on polynomials of bounded degree, and a uniform bound for the integral of
`|log |t - ζ||`. They are used in Lemma 8.1.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

/-- The coefficients are controlled by the integral over `(-1, 1)`. -/
theorem coeff_le_integral (p : ℕ) : ∃ κ : ℝ, 0 < κ ∧ ∀ c : Fin p → ℝ,
    ‖c‖ ≤ κ * ∫ t in (-1 : ℝ)..1, |∑ j, c j * t ^ (j : ℕ)| := by
  set Φ : (Fin p → ℝ) → ℝ := fun c => ∫ t in (-1 : ℝ)..1, |∑ j, c j * t ^ (j : ℕ)|
  have hc : Continuous Φ := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
    simp only [Function.uncurry_def]
    fun_prop
  have hh : ∀ (s : ℝ) c, 0 ≤ s → Φ (s • c) = s * Φ c := fun s c hs => by
    simp only [Φ, ← intervalIntegral.integral_const_mul]
    congr 1; ext t
    rw [← abs_of_nonneg hs, ← abs_mul, Finset.mul_sum, abs_of_nonneg hs]
    simp [mul_assoc]
  have hpos : ∀ c, c ≠ 0 → 0 < Φ c := fun c hc0 => by
    have hP : (∑ j : Fin p, Polynomial.monomial (j : ℕ) (c j)) ≠ 0 := fun h => hc0 (by
      ext i
      have := congrArg (fun P : Polynomial ℝ => P.coeff (i : ℕ)) h
      simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply, Fin.val_inj] using this)
    set P := ∑ j : Fin p, Polynomial.monomial (j : ℕ) (c j)
    have hev : ∀ t, ∑ j, c j * t ^ (j : ℕ) = P.eval t := fun t => by
      simp [P, Polynomial.eval_finsetSum]
    have hinf : (Ioo (-1 : ℝ) 1).Infinite := Ioo_infinite (by norm_num)
    obtain ⟨t, ht, ht0⟩ := (hinf.sdiff (Polynomial.finite_setOfPred_isRoot hP)).nonempty
    refine intervalIntegral.integral_pos (by norm_num) (by fun_prop) (fun _ _ => abs_nonneg _)
      ⟨t, Ioo_subset_Icc_self ht, abs_pos.2 ?_⟩
    rw [hev]; exact ht0
  rcases (Metric.sphere (0 : Fin p → ℝ) 1).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun c => ?_⟩
    by_cases hc0 : c = 0
    · subst hc0; simp
    · exfalso
      have : ‖c‖⁻¹ • c ∈ Metric.sphere (0 : Fin p → ℝ) 1 := by
        simp [norm_smul, norm_ne_zero_iff.2 hc0]
      rw [he] at this; exact this
  · obtain ⟨c₀, hc₀, hmin⟩ := (isCompact_sphere (0 : Fin p → ℝ) 1).exists_isMinOn hne hc.continuousOn
    have h0 : 0 < Φ c₀ := hpos _ (by rintro rfl; simp at hc₀)
    refine ⟨(Φ c₀)⁻¹, by positivity, fun c => ?_⟩
    by_cases hc0 : c = 0
    · subst hc0; simp
    · have hn := norm_pos_iff.2 hc0
      have h1 : ‖c‖⁻¹ • c ∈ Metric.sphere (0 : Fin p → ℝ) 1 := by
        simp [norm_smul, hn.ne']
      have h2 := hmin h1
      rw [mem_ofPred_eq, hh _ _ (by positivity)] at h2
      change ‖c‖ ≤ (Φ c₀)⁻¹ * Φ c
      rw [inv_mul_eq_div, le_div_iff₀ h0]
      calc ‖c‖ * Φ c₀ ≤ ‖c‖ * (‖c‖⁻¹ * Φ c) := by gcongr
        _ = _ := by field_simp

/-- The symmetrized real part of a polynomial in the unit disc is controlled by its integral over the
segment `(-1, 1)`. -/
theorem poly_disc_le (p : ℕ) : ∃ κ : ℝ, 0 < κ ∧ ∀ (P : Polynomial ℂ) (L : ℝ), P.natDegree < p →
    ∀ z : ℂ, ‖z‖ ≤ 1 → ((P.eval z).re + (P.eval (conj z)).re) / 2 ≤
      L + κ * ∫ t in (-1 : ℝ)..1, |(P.eval (t : ℂ)).re - L| := by
  obtain ⟨κ, h0, hκ⟩ := coeff_le_integral p
  refine ⟨(p + 1) * κ, by positivity, fun P L hP z hz => ?_⟩
  set c : Fin p → ℝ := fun j => (P.coeff j).re - if (j : ℕ) = 0 then L else 0
  have hp : 0 < p := by omega
  have hsum : ∀ f : ℕ → ℝ, f 0 = 1 → ∑ j : Fin p, c j * f j =
      ∑ j ∈ Finset.range p, (P.coeff j).re * f j - L := fun f hf => by
    simp only [c, sub_mul, Finset.sum_sub_distrib]
    rw [Fin.sum_univ_eq_sum_range (fun j => (P.coeff j).re * f j),
      Fin.sum_univ_eq_sum_range (fun j => (if j = 0 then L else 0) * f j)]
    simp [ite_mul, hf, hp]
  have h1 : ∀ t : ℝ, (P.eval (t : ℂ)).re - L = ∑ j : Fin p, c j * t ^ (j : ℕ) := fun t => by
    rw [hsum _ (pow_zero t), P.eval_eq_sum_range' hP, re_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← ofReal_pow, re_mul_ofReal]
  have h2 : ((P.eval z).re + (P.eval (conj z)).re) / 2 - L = ∑ j : Fin p, c j * (z ^ (j : ℕ)).re := by
    rw [hsum (fun j => (z ^ j).re) (by simp), P.eval_eq_sum_range' hP, P.eval_eq_sum_range' hP,
      re_sum, re_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_pow, mul_re, mul_re, conj_re, conj_im]; ring
  have h3 : ∑ j : Fin p, c j * (z ^ (j : ℕ)).re ≤ p * ‖c‖ := by
    calc _ ≤ ∑ _j : Fin p, ‖c‖ := Finset.sum_le_sum fun j _ => by
          have h4 : |(z ^ (j : ℕ)).re| ≤ 1 := (abs_re_le_norm _).trans (by
            rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) hz)
          calc _ ≤ |c j| * |(z ^ (j : ℕ)).re| := by rw [← abs_mul]; exact le_abs_self _
            _ ≤ |c j| * 1 := by gcongr
            _ ≤ _ := by rw [mul_one]; exact norm_le_pi_norm c j
      _ = _ := by simp
  have h5 := hκ c
  simp only [← h1] at h5
  have h6 := norm_nonneg c
  have : (p : ℝ) * ‖c‖ ≤ (p + 1) * ‖c‖ := by nlinarith
  have : ((p : ℝ) + 1) * ‖c‖ ≤ (p + 1) * κ * ∫ t in (-1 : ℝ)..1, |(P.eval (t : ℂ)).re - L| := by
    rw [mul_assoc]; gcongr
  linarith

theorem abs_log_le_add {s a : ℝ} (h3 : s ≤ 3) (h0 : a ≠ 0) (ha : |a| ≤ s) :
    |Real.log s| ≤ 2 + |Real.log a| := by
  have h0 := abs_pos.2 h0
  have hs0 : 0 < s := h0.trans_le ha
  have h2 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
  rcases le_total 1 s with h1 | h1
  · rw [abs_of_nonneg (Real.log_nonneg h1)]
    have := Real.log_le_log hs0 h3
    linarith [abs_nonneg (Real.log a)]
  · rw [abs_of_nonpos (Real.log_nonpos hs0.le h1), ← Real.log_abs a,
      abs_of_nonpos (Real.log_nonpos h0.le (ha.trans h1))]
    linarith [Real.log_le_log h0 ha]

/-- The uniform bound for the logarithms. -/
theorem integral_abs_log_le : ∃ A : ℝ, 0 ≤ A ∧ ∀ ζ : ℂ, ‖ζ‖ ≤ 2 →
    IntervalIntegrable (fun t : ℝ => |Real.log ‖(t : ℂ) - ζ‖|) volume (-1) 1 ∧
      ∫ t in (-1 : ℝ)..1, |Real.log ‖(t : ℂ) - ζ‖| ≤ A := by
  have hl : ∀ a b : ℝ, IntervalIntegrable (fun s => |Real.log s|) volume a b := fun a b =>
    intervalIntegral.intervalIntegrable_log'.abs
  refine ⟨4 + ∫ s in (-3 : ℝ)..3, |Real.log s|, by
    have : 0 ≤ ∫ s in (-3 : ℝ)..3, |Real.log s| :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ => abs_nonneg _
    linarith, fun ζ hζ => ?_⟩
  set a := ζ.re
  have ha := abs_le.1 ((abs_re_le_norm ζ).trans hζ)
  have i1 : IntervalIntegrable (fun t : ℝ => |Real.log (t - a)|) volume (-1) 1 := by
    have := (hl (-1 - a) (1 - a)).comp_sub_right a
    simpa using this
  have i2 : IntervalIntegrable (fun t : ℝ => 2 + |Real.log (t - a)|) volume (-1) 1 :=
    intervalIntegrable_const.add i1
  have hle : ∀ t ∈ Icc (-1 : ℝ) 1, t ≠ a → |Real.log ‖(t : ℂ) - ζ‖| ≤ 2 + |Real.log (t - a)| :=
    fun t ht hta => by
      refine abs_log_le_add ?_ (sub_ne_zero.2 hta) ?_
      · refine (norm_sub_le _ _).trans ?_
        have : ‖(t : ℂ)‖ ≤ 1 := by rw [norm_real]; exact abs_le.2 ht
        linarith
      · simpa using abs_re_le_norm ((t : ℂ) - ζ)
  have hae : ∀ᵐ t : ℝ, t ≠ a := by
    simp [ae_iff, measure_singleton]
  have hm : AEStronglyMeasurable (fun t : ℝ => |Real.log ‖(t : ℂ) - ζ‖|)
      (volume.restrict (uIoc (-1 : ℝ) 1)) :=
    (Measurable.aestronglyMeasurable (by fun_prop))
  have i3 : IntervalIntegrable (fun t : ℝ => |Real.log ‖(t : ℂ) - ζ‖|) volume (-1) 1 := by
    refine i2.mono_fun hm ?_
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_uIoc] with t h1 h2
    rw [uIoc_of_le (by norm_num)] at h2
    rw [Real.norm_of_nonneg (abs_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact hle t (Ioc_subset_Icc_self h2) h1
  refine ⟨i3, ?_⟩
  calc _ ≤ ∫ t in (-1 : ℝ)..1, (2 + |Real.log (t - a)|) := by
        refine intervalIntegral.integral_mono_ae_restrict (by norm_num) i3 i2 ?_
        filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Icc] with t h1 h2
        exact hle t h2 h1
    _ = 4 + ∫ s in (-1 - a)..(1 - a), |Real.log s| := by
        rw [intervalIntegral.integral_add intervalIntegrable_const i1,
          intervalIntegral.integral_comp_sub_right (fun s => |Real.log s|) a]
        simp; norm_num
    _ ≤ _ := by
        gcongr
        refine intervalIntegral.integral_mono_interval (by linarith [ha.2]) (by linarith)
          (by linarith [ha.1]) (Eventually.of_forall fun _ => abs_nonneg _) (hl _ _)

end RapidDecay
