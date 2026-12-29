module

public import RapidDecay.BornReal

/-!
# The Sobolev criterion

The last assertion of Lemma 9.2: for `0 ≤ ε ≤ 1` the potential belongs to `H^ε(ℝ)` if and only if
`∫ (1+x²)^ε |2xB(x)|² dx < ∞`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

variable {q : ℝ → ℂ} {V : ℝ → ℝ} {ε : ℝ}

theorem memLp_bornG (hq : EM q) (h2 : MemLp q 2) : MemLp (fun t => q t * bornG q t) 2 := by
  have hi := hq.integrable
  have hG : Continuous (bornG q) := (isPrim_primB hi).continuous.sub (isPrim_tail hi).continuous
  refine (h2.norm.const_mul ((∫ t, ‖q t‖) + ∫ t, ‖q t‖)).mono'
    (hq.1.mul hG.aestronglyMeasurable) (Eventually.of_forall fun t => ?_)
  rw [norm_mul, mul_comm]
  gcongr
  exact norm_sub_le_of_le (norm_primB_le hi t) (norm_tail_le hi t)

theorem integrable_mul_bornG (hq : EM q) : Integrable fun t => q t * bornG q t := by
  have hi := hq.integrable
  have hG : Continuous (bornG q) := (isPrim_primB hi).continuous.sub (isPrim_tail hi).continuous
  exact hi.mul_bdd hG.aestronglyMeasurable (Eventually.of_forall fun t =>
    norm_sub_le_of_le (norm_primB_le hi t) (norm_tail_le hi t))

theorem continuous_weight (ε : ℝ) : Continuous fun x : ℝ => (1 + x ^ 2) ^ ε :=
  (by fun_prop : Continuous fun x : ℝ => 1 + x ^ 2).rpow_const fun x => Or.inl (by positivity)

/-- The difference of the numerator and the Fourier transform is square integrable with the weight. -/
theorem integrable_born_diff (hq : EM q) (h2 : MemLp q 2) (hε : ε ≤ 1) :
    Integrable fun v : ℝ => (1 + v ^ 2) ^ ε * ‖bJ q (-v : ℝ) + ft2 q v‖ ^ 2 := by
  obtain ⟨C, hC, hb⟩ := born_second hq
  have cb : Continuous fun v : ℝ => bJ q (-v : ℝ) + ft2 q v :=
    ((differentiable_bJ hq).continuous.comp (by fun_prop)).add (continuous_ft2 hq.integrable)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn cb.continuousOn
  have hG := integrable_ft2_sq (integrable_mul_bornG hq) (memLp_bornG hq h2)
  refine (hG.add (integrable_inv_one_add_sq.const_mul (4 * M ^ 2 + 4 * C ^ 2))).mono'
    (((continuous_weight ε).mul (cb.norm.pow 2)).aestronglyMeasurable)
    (Eventually.of_forall fun v => ?_)
  have hw1 : 1 ≤ 1 + v ^ 2 := by nlinarith [sq_nonneg v]
  have hw : (1 + v ^ 2) ^ ε ≤ 1 + v ^ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le hw1 hε
  rw [Real.norm_of_nonneg (by positivity)]
  simp only [Pi.add_apply]
  set D := bJ q (-v : ℝ) + ft2 q v
  set G := ft2 (fun t => q t * bornG q t) v
  have hu : 0 < 1 + v ^ 2 := by positivity
  rcases le_or_gt |v| 1 with hv | hv
  · have h3 : ‖D‖ ≤ M := hM v (abs_le.1 hv)
    have h4 : 1 + v ^ 2 ≤ 2 := by have := (sq_le_one_iff_abs_le_one v).2 hv; linarith
    have h5 : (1 / 2 : ℝ) ≤ (1 + v ^ 2)⁻¹ := by rw [one_div]; gcongr
    calc _ ≤ 2 * M ^ 2 := by gcongr; exact hw.trans h4
      _ ≤ 0 + (4 * M ^ 2 + 4 * C ^ 2) * (1 / 2) := by nlinarith [sq_nonneg C]
      _ ≤ _ := by gcongr; positivity
  · have h3 := hb v hv.le
    have hv0 : 0 < |v| := by linarith
    have h4 : 2 * |v| * ‖D‖ ≤ ‖G‖ + C / |v| := by
      have h5 : ‖2 * I * v * D‖ ≤ ‖2 * I * v * D + G‖ + ‖G‖ := by
        simpa using norm_sub_le (2 * I * v * D + G) G
      have h6 : ‖2 * I * v * D‖ = 2 * |v| * ‖D‖ := by simp
      linarith
    have h7 : (2 * |v| * ‖D‖) ^ 2 ≤ 2 * ‖G‖ ^ 2 + 2 * (C / |v|) ^ 2 := by
      calc _ ≤ (‖G‖ + C / |v|) ^ 2 := by gcongr
        _ ≤ _ := by nlinarith [sq_nonneg (‖G‖ - C / |v|)]
    have h8 : (C / |v|) ^ 2 ≤ 2 * C ^ 2 * (1 + v ^ 2)⁻¹ := by
      rw [div_pow, sq_abs, ← div_eq_mul_inv, div_le_div_iff₀ (by rw [← sq_abs]; positivity) hu]
      have : 1 ≤ v ^ 2 := by rw [← sq_abs]; exact one_le_pow₀ hv.le
      nlinarith [sq_nonneg C, mul_nonneg (sq_nonneg C) (sub_nonneg.2 this)]
    have h9 : 1 + v ^ 2 ≤ 2 * |v| ^ 2 := by rw [sq_abs]; nlinarith [sq_abs v]
    have h10 : 0 ≤ (4 * M ^ 2) * (1 + v ^ 2)⁻¹ := by positivity
    calc _ ≤ (2 * |v| ^ 2) * ‖D‖ ^ 2 := by gcongr; exact hw.trans h9
      _ = (2 * |v| * ‖D‖) ^ 2 / 2 := by ring
      _ ≤ _ := by nlinarith [sq_nonneg ‖G‖]

/-- If the difference has a finite weighted norm, then the weighted norms are finite simultaneously. -/
theorem integrable_weight_of_diff {f g : ℝ → ℂ} (hg : Continuous g)
    (hd : Integrable fun v : ℝ => (1 + v ^ 2) ^ ε * ‖f v - g v‖ ^ 2)
    (hf : Integrable fun v : ℝ => (1 + v ^ 2) ^ ε * ‖f v‖ ^ 2) :
    Integrable fun v : ℝ => (1 + v ^ 2) ^ ε * ‖g v‖ ^ 2 := by
  refine ((hd.const_mul 2).add (hf.const_mul 2)).mono'
    (((continuous_weight ε).mul (hg.norm.pow 2)).aestronglyMeasurable)
    (Eventually.of_forall fun v => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  simp only [Pi.add_apply]
  have h1 : ‖g v‖ ≤ ‖f v - g v‖ + ‖f v‖ := by
    have := norm_sub_le (f v) (f v - g v)
    rw [sub_sub_cancel] at this; linarith
  have h2 : ‖g v‖ ^ 2 ≤ 2 * ‖f v - g v‖ ^ 2 + 2 * ‖f v‖ ^ 2 := by
    calc _ ≤ (‖f v - g v‖ + ‖f v‖) ^ 2 := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg (‖f v - g v‖ - ‖f v‖)]
  calc _ ≤ (1 + v ^ 2) ^ ε * (2 * ‖f v - g v‖ ^ 2 + 2 * ‖f v‖ ^ 2) := by gcongr
    _ = _ := by ring

/-- `H^ε(ℝ)` in terms of the Fourier transform on the real line. -/
theorem inSobolev_iff_ft2 (hi : Integrable V) (h2 : MemLp V 2) (hε : 0 ≤ ε) : InSobolev ε V ↔
    Integrable fun v : ℝ => (1 + v ^ 2) ^ ε * ‖ft2 (cpx V) v‖ ^ 2 := by
  have e : ∀ v : ℝ, ∫ t : ℝ, (V t : ℂ) * cexp (-I * (-2 * v : ℝ) * t) = ft2 (cpx V) v := fun v => by
    rw [ft2]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    beta_reduce
    congr 2; push_cast; ring
  have hc : Continuous (ft2 (cpx V)) := continuous_ft2 hi.ofReal
  rw [InSobolev, and_iff_right h2, ← integrable_comp_mul_left_iff (fun ξ : ℝ => (1 + ξ ^ 2) ^ ε *
    ‖∫ t : ℝ, (V t : ℂ) * cexp (-I * ξ * t)‖ ^ 2) (show (-2 : ℝ) ≠ 0 by norm_num)]
  simp only [e]
  have hw : Continuous fun v : ℝ => (1 + (-2 * v) ^ 2) ^ ε := (continuous_weight ε).comp (by fun_prop)
  constructor
  · intro h
    refine h.mono' ((continuous_weight ε).mul (hc.norm.pow 2)).aestronglyMeasurable
      (Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
      (by nlinarith [sq_nonneg v]) hε) (sq_nonneg _)
  · intro h
    refine (h.const_mul (4 ^ ε)).mono' (hw.mul (hc.norm.pow 2)).aestronglyMeasurable
      (Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (by positivity), ← mul_assoc, ← Real.mul_rpow (by norm_num) (by positivity)]
    gcongr
    nlinarith [sq_nonneg v]

/-- **Lemma 9.2**, last assertion. -/
theorem inSobolev_iff (hV : EM V) (h2 : MemLp V 2) (hε : 0 ≤ ε) (hε' : ε ≤ 1) : InSobolev ε V ↔
    Integrable fun x : ℝ => (1 + x ^ 2) ^ ε * ‖bJ (cpx V) x‖ ^ 2 := by
  have hq := hV.ofReal
  have hd := integrable_born_diff hq h2.ofReal hε'
  rw [inSobolev_iff_ft2 hV.integrable h2 hε]
  have cf : Continuous fun v : ℝ => -ft2 (cpx V) v := (continuous_ft2 hq.integrable).neg
  have cb : Continuous fun v : ℝ => bJ (cpx V) (-v : ℝ) :=
    (differentiable_bJ hq).continuous.comp (by fun_prop)
  have hneg : (Integrable fun x : ℝ => (1 + x ^ 2) ^ ε * ‖bJ (cpx V) x‖ ^ 2) ↔
      Integrable fun v : ℝ => (1 + v ^ 2) ^ ε * ‖bJ (cpx V) (-v : ℝ)‖ ^ 2 := by
    rw [← integrable_comp_mul_left_iff (fun x : ℝ => (1 + x ^ 2) ^ ε * ‖bJ (cpx V) x‖ ^ 2)
      (show (-1 : ℝ) ≠ 0 by norm_num)]
    simp only [neg_one_mul, neg_sq]
  rw [hneg]
  constructor
  · intro h
    refine integrable_weight_of_diff (f := fun v => -ft2 (cpx V) v) cb ?_ (by simpa using h)
    refine hd.congr (Eventually.of_forall fun v => ?_)
    beta_reduce
    rw [← norm_neg]; congr 3; ring
  · intro h
    have := integrable_weight_of_diff (f := fun v : ℝ => bJ (cpx V) (-v : ℝ)) cf
      (by simpa only [sub_neg_eq_add] using hd) h
    simpa using this

end RapidDecay
