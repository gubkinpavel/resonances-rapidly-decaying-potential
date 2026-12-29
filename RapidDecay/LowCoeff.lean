module

public import RapidDecay.PolyNorm

/-!
# Intermediate derivatives

For a sequence `f 0, f 1, …` of functions with `(f j)' = f (j+1)` on `(0,∞)` the weighted norms of
the intermediate terms are bounded through `f 0` and `f N`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal
open MeasureTheory Filter Topology Set

namespace RapidDecay

variable {f : ℕ → ℝ → ℝ} {a : ℝ}

/-- Taylor's formula with a rough remainder. -/
theorem taylor_rough (N : ℕ) : ∀ f : ℕ → ℝ → ℝ, (∀ j, ∀ x, 0 < x → HasDerivAt (f j) (f (j + 1) x) x) →
    ∀ x : ℝ, 1 < x → ∀ t : ℝ, |t| ≤ 1 →
    |f 0 (x + t) - ∑ j ∈ Finset.range (N + 1), f j x * (t ^ j / j.factorial)| ≤
      ∫ s in (x - 1)..(x + 1), |f (N + 1) s| := by
  induction N with
  | zero =>
    intro f hf x hx t ht
    have ht' := abs_le.1 ht
    have hc : ContinuousOn (f 1) (uIcc (x - 1) (x + 1)) := fun s hs => by
      rw [uIcc_of_le (by linarith)] at hs
      exact (hf 1 s (by linarith [hs.1])).continuousAt.continuousWithinAt
    have hsub : uIcc x (x + t) ⊆ uIcc (x - 1) (x + 1) := by
      refine uIcc_subset_uIcc ?_ ?_ <;> rw [uIcc_of_le (by linarith)] <;> constructor <;> linarith
    have h1 : ∫ s in x..(x + t), f 1 s = f 0 (x + t) - f 0 x :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hf 0 s (by
        have := hsub hs; rw [uIcc_of_le (by linarith)] at this; linarith [this.1]))
        (hc.mono hsub).intervalIntegrable
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, mul_one]
    rw [← h1]
    refine (intervalIntegral.norm_integral_le_abs_integral_norm (f := f 1)).trans ?_
    refine (intervalIntegral.abs_integral_mono_interval (uIoc_subset_uIoc_of_uIcc_subset_uIcc hsub)
      (Eventually.of_forall fun s => norm_nonneg _) hc.norm.intervalIntegrable).trans ?_
    rw [abs_of_nonneg]
    · rfl
    · exact intervalIntegral.integral_nonneg (by linarith) fun s _ => norm_nonneg _
  | succ N ih =>
    intro f hf x hx t ht
    set M := ∫ s in (x - 1)..(x + 1), |f (N + 1 + 1) s|
    have hM : 0 ≤ M := intervalIntegral.integral_nonneg (by linarith) fun s _ => abs_nonneg _
    have h1 := ih (fun j => f (j + 1)) (fun j => hf (j + 1)) x hx
    set R : ℝ → ℝ := fun t => f 0 (x + t) - ∑ j ∈ Finset.range (N + 2), f j x * (t ^ j / j.factorial)
    have hd : ∀ s ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt R (f 1 (x + s) -
        ∑ j ∈ Finset.range (N + 1), f (j + 1) x * (s ^ j / j.factorial)) (Icc (-1) 1) s := fun s hs => by
      have h2 : HasDerivAt (fun t => f 0 (x + t)) (f 1 (x + s)) s :=
        (hf 0 (x + s) (by linarith [hs.1])).comp_const_add x s
      have h3 : HasDerivAt (fun t : ℝ => ∑ j ∈ Finset.range (N + 2), f j x * (t ^ j / j.factorial))
          (∑ j ∈ Finset.range (N + 1), f (j + 1) x * (s ^ j / j.factorial)) s := by
        have h4 : HasDerivAt (fun t : ℝ => ∑ j ∈ Finset.range (N + 2), f j x * (t ^ j / j.factorial))
            (∑ j ∈ Finset.range (N + 2), f j x * (j * s ^ (j - 1) / j.factorial)) s :=
          HasDerivAt.fun_sum fun j _ => ((hasDerivAt_pow j s).div_const _).const_mul _
        refine h4.congr_deriv ?_
        rw [Finset.sum_range_succ']
        simp only [CharP.cast_eq_zero, zero_mul, zero_div, mul_zero, add_zero, Nat.add_sub_cancel]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Nat.factorial_succ]; push_cast
        have : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
        field_simp
      exact (h2.sub h3).hasDerivWithinAt
    have h0 : R 0 = 0 := by
      simp only [R, add_zero]
      rw [Finset.sum_eq_single 0 (fun j _ hj => by simp [hj]) (by simp)]; simp
    have h5 := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hd
      (C := M) (fun s hs => h1 s (abs_le.2 hs)) (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by constructor <;> norm_num)
      (abs_le.1 ht)
    rw [h0, sub_zero, sub_zero] at h5
    exact h5.trans (mul_le_of_le_one_right hM ht)

/-- The coefficients through the function and the last derivative. -/
theorem low_coeff (N : ℕ) : ∃ κ : ℝ, 0 < κ ∧ ∀ f : ℕ → ℝ → ℝ,
    (∀ j, ∀ x, 0 < x → HasDerivAt (f j) (f (j + 1) x) x) → ∀ x : ℝ, 1 < x → ∀ j ≤ N,
    |f j x| ≤ κ * ∫ s in (x - 1)..(x + 1), (|f 0 s| + |f (N + 1) s|) := by
  obtain ⟨κ, hκ, h⟩ := coeff_le_integral (N + 1)
  refine ⟨N.factorial * κ * 2, by positivity, fun f hf x hx j hj => ?_⟩
  have hc : ∀ j, ContinuousOn (f j) (Icc (x - 1) (x + 1)) := fun j s hs =>
    (hf j s (by linarith [hs.1])).continuousAt.continuousWithinAt
  have hi : ∀ j, IntervalIntegrable (fun s => |f j s|) volume (x - 1) (x + 1) := fun j =>
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le (by linarith)]; exact (hc j).abs)
  set M := ∫ s in (x - 1)..(x + 1), |f (N + 1) s|
  have hM : 0 ≤ M := intervalIntegral.integral_nonneg (by linarith) fun s _ => abs_nonneg _
  have h1 := h fun j : Fin (N + 1) => f j x / (j : ℕ).factorial
  have h2 : ∀ t ∈ Icc (-1 : ℝ) 1, |∑ j : Fin (N + 1), f j x / (j : ℕ).factorial * t ^ (j : ℕ)| ≤
      |f 0 (x + t)| + M := fun t ht => by
    have h3 := taylor_rough N f hf x hx t (abs_le.2 ht)
    rw [Finset.sum_range] at h3
    have e : ∑ j : Fin (N + 1), f j x / (j : ℕ).factorial * t ^ (j : ℕ) =
        ∑ j : Fin (N + 1), f j x * (t ^ (j : ℕ) / (j : ℕ).factorial) :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    have h4 := abs_sub_abs_le_abs_sub (∑ j : Fin (N + 1), f j x * (t ^ (j : ℕ) / (j : ℕ).factorial))
      (f 0 (x + t))
    rw [abs_sub_comm] at h4
    linarith
  have hcs : ContinuousOn (fun t => |f 0 (x + t)|) (Icc (-1) 1) :=
    ((hc 0).comp (by fun_prop) fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩).abs
  have i1 : IntervalIntegrable (fun t => |f 0 (x + t)|) volume (-1) 1 :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le (by norm_num)]; exact hcs)
  have h5 : ∫ t in (-1 : ℝ)..1, |∑ j : Fin (N + 1), f j x / (j : ℕ).factorial * t ^ (j : ℕ)| ≤
      ∫ t in (-1 : ℝ)..1, (|f 0 (x + t)| + M) := by
    refine intervalIntegral.integral_mono_on (by norm_num) ?_ (i1.add intervalIntegrable_const) h2
    exact (Continuous.intervalIntegrable (by fun_prop) _ _)
  have h6 : ∫ t in (-1 : ℝ)..1, (|f 0 (x + t)| + M) = (∫ s in (x - 1)..(x + 1), |f 0 s|) + 2 * M := by
    rw [intervalIntegral.integral_add i1 intervalIntegrable_const,
      intervalIntegral.integral_comp_add_left (fun s => |f 0 s|) x, intervalIntegral.integral_const]
    norm_num [sub_eq_add_neg]
  have h0 : 0 ≤ ∫ s in (x - 1)..(x + 1), |f 0 s| :=
    intervalIntegral.integral_nonneg (by linarith) fun s _ => abs_nonneg _
  have h7 := (norm_le_pi_norm (fun j : Fin (N + 1) => f j x / (j : ℕ).factorial) ⟨j, by omega⟩).trans h1
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < j.factorial),
    div_le_iff₀ (by positivity)] at h7
  rw [intervalIntegral.integral_add (hi 0) (hi (N + 1))]
  have h8 : (j.factorial : ℝ) ≤ N.factorial := by exact_mod_cast Nat.factorial_le hj
  calc _ ≤ κ * ((∫ s in (x - 1)..(x + 1), |f 0 s|) + 2 * M) * N.factorial := by
        refine h7.trans (mul_le_mul (mul_le_mul_of_nonneg_left (h5.trans h6.le) hκ.le) h8
          (by positivity) (by positivity))
    _ ≤ κ * (2 * ((∫ s in (x - 1)..(x + 1), |f 0 s|) + M)) * N.factorial := by gcongr; linarith
    _ = _ := by ring

/-- The weighted bounds for the intermediate terms. -/
theorem low_coeff_weighted (N : ℕ) : ∃ κ : ℝ, 0 < κ ∧ ∀ f : ℕ → ℝ → ℝ,
    (∀ j, ∀ x, 0 < x → HasDerivAt (f j) (f (j + 1) x) x) → ∀ a A : ℝ, 1 ≤ a → 0 ≤ A →
    ∫⁻ s in Ioi a, ENNReal.ofReal (s ^ 2 * (|f 0 s| + |f (N + 1) s|)) ≤ ENNReal.ofReal A →
    ∀ j ≤ N, (∀ x, a + 1 < x → x ^ 2 * |f j x| ≤ κ * A) ∧
      ∫⁻ x in Ioi (a + 1), ENNReal.ofReal (x ^ 2 * |f j x|) ≤ ENNReal.ofReal (κ * A) := by
  obtain ⟨κ, hκ, h⟩ := low_coeff N
  refine ⟨8 * κ, by positivity, fun f hf a A ha hA hI j hj => ?_⟩
  set φ : ℝ → ℝ := fun s => s ^ 2 * (|f 0 s| + |f (N + 1) s|)
  have hc : ∀ j, ContinuousOn (f j) (Ioi 0) := fun j s hs =>
    (hf j s hs).continuousAt.continuousWithinAt
  have hcφ : ContinuousOn φ (Ioi 0) := by
    have h0 := hc 0; have h1 := hc (N + 1)
    fun_prop
  have hφ0 : ∀ s, 0 ≤ φ s := fun s => by positivity
  -- the pointwise bound
  have key : ∀ x, a + 1 < x → ENNReal.ofReal (x ^ 2 * |f j x|) ≤ ENNReal.ofReal (4 * κ) *
      ∫⁻ s in Ioc (-1 : ℝ) 1, (Ioi a).indicator (fun s => ENNReal.ofReal (φ s)) (x + s) := fun x hx => by
    have hsub : Icc (x - 1) (x + 1) ⊆ Ioi (0 : ℝ) := fun s hs => by
      have := hs.1; exact mem_Ioi.2 (by linarith)
    have i1 : IntervalIntegrable φ volume (x - 1) (x + 1) := ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le (by linarith)]; exact hcφ.mono hsub)
    have i2 : IntervalIntegrable (fun s => |f 0 s| + |f (N + 1) s|) volume (x - 1) (x + 1) :=
      ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le (by linarith)]; exact ((hc 0).mono hsub).abs.add ((hc _).mono hsub).abs)
    have h1 : x ^ 2 * |f j x| ≤ 4 * κ * ∫ s in (x - 1)..(x + 1), φ s := by
      calc _ ≤ x ^ 2 * (κ * ∫ s in (x - 1)..(x + 1), (|f 0 s| + |f (N + 1) s|)) := by
            gcongr; exact h f hf x (by linarith) j hj
        _ = κ * ∫ s in (x - 1)..(x + 1), x ^ 2 * (|f 0 s| + |f (N + 1) s|) := by
            rw [intervalIntegral.integral_const_mul]; ring
        _ ≤ κ * ∫ s in (x - 1)..(x + 1), 4 * φ s := by
            gcongr
            refine intervalIntegral.integral_mono_on (by linarith) (i2.const_mul _) (i1.const_mul _)
              fun s hs => ?_
            have : x ^ 2 ≤ 4 * s ^ 2 := by nlinarith [hs.1]
            calc _ ≤ 4 * s ^ 2 * (|f 0 s| + |f (N + 1) s|) := by gcongr
              _ = _ := by simp only [φ]; ring
        _ = _ := by rw [intervalIntegral.integral_const_mul]; ring
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    gcongr
    have e : ∫ s in (x - 1)..(x + 1), φ s = ∫ s in (-1 : ℝ)..1, φ (x + s) := by
      rw [intervalIntegral.integral_comp_add_left φ x, sub_eq_add_neg]
    have i3 : IntervalIntegrable (fun s => φ (x + s)) volume (-1) 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le (by norm_num)]
      exact hcφ.comp (by fun_prop) fun s hs => hsub ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [e, intervalIntegral.integral_of_le (by norm_num), ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).1 i3)
      (Eventually.of_forall fun s => hφ0 _)]
    refine setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall fun s hs => ?_)
    rw [indicator_of_mem (show x + s ∈ Ioi a from mem_Ioi.2 (by linarith [hs.1]))]
  have hm : AEMeasurable ((Ioi a).indicator fun s => ENNReal.ofReal (φ s)) volume :=
    (aemeasurable_indicator_iff measurableSet_Ioi).2
      ((hcφ.mono (Ioi_subset_Ioi (by linarith))).aemeasurable measurableSet_Ioi).ennreal_ofReal
  constructor
  · intro x hx
    have h1 : ∫⁻ s in Ioc (-1 : ℝ) 1, (Ioi a).indicator (fun s => ENNReal.ofReal (φ s)) (x + s) ≤
        ENNReal.ofReal A := by
      refine (setLIntegral_le_lintegral _ _).trans ?_
      rw [lintegral_add_left_eq_self, lintegral_indicator measurableSet_Ioi]
      exact hI
    have h2 := (key x hx).trans (mul_le_mul_right h1 _)
    rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    nlinarith [mul_nonneg hκ.le hA]
  · calc _ ≤ ∫⁻ x in Ioi (a + 1), ENNReal.ofReal (4 * κ) *
          ∫⁻ s in Ioc (-1 : ℝ) 1, (Ioi a).indicator (fun s => ENNReal.ofReal (φ s)) (x + s) :=
          setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall key)
      _ ≤ ENNReal.ofReal (4 * κ) * ∫⁻ x : ℝ, ∫⁻ s in Ioc (-1 : ℝ) 1,
          (Ioi a).indicator (fun s => ENNReal.ofReal (φ s)) (x + s) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          gcongr
          exact Measure.restrict_le_self
      _ = ENNReal.ofReal (4 * κ) * ∫⁻ _s in Ioc (-1 : ℝ) 1, ∫⁻ x,
          (Ioi a).indicator (fun s => ENNReal.ofReal (φ s)) x := by
          congr 1
          rw [lintegral_lintegral_swap]
          · refine lintegral_congr fun s => ?_
            exact lintegral_add_right_eq_self _ s
          · have := hm.comp_quasiMeasurePreserving
              (quasiMeasurePreserving_add (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)))
            exact this.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
      _ ≤ ENNReal.ofReal (4 * κ) * (ENNReal.ofReal A * 2) := by
          gcongr
          rw [setLIntegral_const, lintegral_indicator measurableSet_Ioi, Real.volume_Ioc]
          norm_num
          gcongr
      _ = _ := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul hA,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring

end RapidDecay
