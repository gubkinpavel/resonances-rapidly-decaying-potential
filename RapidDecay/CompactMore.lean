module

public import RapidDecay.JensenCount
public import RapidDecay.LogPotUnique

/-!
# More on compactly supported potentials

Proposition 10.5: the admissible pair, the length of the convex hull of the support and the Sobolev
regularity of a compactly supported potential in terms of its resonances.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set
open scoped ENNReal ComplexConjugate

namespace RapidDecay

variable {V : ℝ → ℝ} {S : ℂ → ℕ} {m : ℕ} {Q : Polynomial ℝ}

/-! ### Zero potentials -/

theorem voltIt_ae_zero {q : ℝ → ℂ} (hq : ∀ᵐ x : ℝ, q x = 0) (k : ℂ) (n : ℕ) (x : ℝ) :
    voltIt q k (n + 1) x = 0 := by
  simp only [voltIt, volt]
  refine integral_eq_zero_of_ae (ae_restrict_of_ae ?_)
  filter_upwards [hq] with y hy
  simp [hy]

theorem wJ_ae_zero {q : ℝ → ℂ} (hq : ∀ᵐ x : ℝ, q x = 0) (k : ℂ) : wJ q k = 2 * I * k := by
  have h1 : ∀ q : ℝ → ℂ, (∀ᵐ x : ℝ, q x = 0) → ∀ x, jostA q k x = 1 ∧ jostJ q k x = 0 :=
    fun q hq x => by
      constructor
      · rw [jostA, tsum_eq_single 0 fun n hn => ?_]
        · rfl
        · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
          exact voltIt_ae_zero hq k n x
      · refine integral_eq_zero_of_ae (ae_restrict_of_ae ?_)
        filter_upwards [hq] with y hy
        simp [hy]
  have h2 : ∀ᵐ x : ℝ, refl q x = 0 :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae hq
  have h3 := wJ_sub q k
  rw [(h1 q hq 0).1, (h1 q hq 0).2, (h1 _ h2 0).1, (h1 _ h2 0).2] at h3
  linear_combination h3

theorem res_of_ae_zero (hE : EM V) (h : ∀ᵐ x : ℝ, V x = 0) : res V = 0 := by
  funext z
  rcases eq_or_ne z 0 with rfl | hz
  · exact res_zero V
  · refine (res_eq_zero_iff hE hz).2 ?_
    rw [wJ_ae_zero (h.mono fun x hx => by simp [cpx, hx])]
    simp [hz]

/-- The set in the definition of `hullLength`. -/
theorem CompactClass.hull_set (hV : CompactClass V) :
    {L | 0 ≤ L ∧ ∃ a : ℝ, ∀ᵐ x : ℝ, x ∉ Icc a (a + L) → V x = 0}.Nonempty := by
  obtain ⟨R, hR⟩ := hV.2
  refine ⟨2 * |R|, by positivity, -|R|, ?_⟩
  filter_upwards [hR] with x hx h1
  refine hx ?_
  by_contra h2
  have h3 := abs_lt.1 ((not_le.1 h2).trans_le (le_abs_self R))
  exact h1 ⟨h3.1.le, by linarith [h3.2]⟩

theorem hullLength_nonneg (V : ℝ → ℝ) : 0 ≤ hullLength V := Real.sInf_nonneg fun _ h => h.1

theorem CompactClass.ae_zero (hV : CompactClass V) (h : hullLength V ≤ 0) :
    ∀ᵐ x : ℝ, V x = 0 := by
  have h1 : ∀ ε : ℝ, 0 < ε → volume {x | ¬ V x = 0} ≤ ENNReal.ofReal ε := fun ε hε => by
    obtain ⟨L, ⟨hL, a, ha⟩, h2⟩ := exists_lt_of_csInf_lt hV.hull_set (h.trans_lt hε)
    calc _ ≤ volume (Icc a (a + L)) := by
          refine measure_mono_ae ?_
          filter_upwards [ha] with x hx h3
          by_contra h4
          exact h3 (hx h4)
      _ = ENNReal.ofReal L := by rw [Real.volume_Icc]; congr 1; ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal h2.le
  rw [ae_iff]
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
  rw [zero_add]
  simpa using h1 ε (by exact_mod_cast hε)

/-! ### The length of the support -/

theorem logSum_le_cN {c D C ε : ℝ} (hc : 0 ≤ c) (h0 : S 0 = 0)
    (hcount : ∀ s : ℝ, 0 < s → countIn S {z | ‖z‖ ≤ s} ≤ ENNReal.ofReal (c * s))
    (hf : ∀ r : ℝ, {z : ℂ | ‖z‖ ≤ r ∧ S z ≠ 0}.Finite)
    (hup : ∀ t : ℝ, 0 < t → cN S t ≤ (D + ε) * t + C) {y : ℝ} (hy : 0 < y) :
    logSum S y ≤ (D + ε) * (Real.pi * y) + 2 * C := by
  obtain ⟨k1, k2⟩ := integral_tk hy
  obtain ⟨k3, k4⟩ := integral_mul_tk hy
  have hi := (k3.const_mul (D + ε)).add (k1.const_mul C)
  have v := integral_add (k3.const_mul (D + ε)) (k1.const_mul C)
  rw [integral_const_mul, integral_const_mul, k2, k4] at v
  rw [← integral_cN hc h0 hcount hf hy]
  refine (integral_mono_of_nonneg ?_ hi ?_).trans (le_of_eq (by simp only [Pi.add_apply]; rw [v]; ring))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (cN_nonneg S t) (tk_nonneg y (le_of_lt ht))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have := mul_le_mul_of_nonneg_right (hup t ht) (tk_nonneg y (le_of_lt ht))
    simp only [Pi.add_apply]; linarith

/-- **The type of the canonical product is the length of the support.** -/
theorem CompactClass.kappa_eq (hV : CompactClass V) {κ : ℝ}
    (hκ : ∀ ε : ℝ, 0 < ε → ∀ᶠ y : ℝ in atTop, |logSum (res V) y - 2 * κ * y| ≤ ε * y) :
    κ = hullLength V := by
  obtain ⟨-, -, -, hD, -, -⟩ := hV.direct
  obtain ⟨c, hc, hcount⟩ := hD.linear (res_zero V)
  have hκ0 : 0 ≤ κ := by
    by_contra h
    rw [not_le] at h
    obtain ⟨y, hy, hy0⟩ := ((hκ (-κ) (by linarith)).and (eventually_gt_atTop 0)).exists
    have h1 := (abs_le.1 hy).2
    have h2 := logSum_nonneg (res V) y
    nlinarith
  refine le_antisymm (le_csInf hV.hull_set fun L ⟨hL, a, ha⟩ => ?_) (hV.hull_le hκ hκ0)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨C, hC, h1⟩ := hV.cN_upper hL ha (ε := ε / 4) (by positivity)
  obtain ⟨y, ⟨hy, hy0⟩, hy1⟩ := (((hκ (ε / 2) (by positivity)).and (eventually_gt_atTop 0)).and
    (eventually_ge_atTop (4 * C / ε))).exists
  have h2 := logSum_le_cN hc (res_zero V) hcount hD.finite h1 hy0
  have h3 := (abs_le.1 hy).1
  rw [div_le_iff₀ hε] at hy1
  have h4 : (2 / Real.pi * L + ε / 4) * (Real.pi * y) = 2 * L * y + ε / 4 * Real.pi * y := by
    have := Real.pi_pos.ne'
    field_simp
  have h5 : ε / 4 * Real.pi * y ≤ ε / 4 * 4 * y := by gcongr; exact Real.pi_le_four
  have h6 : κ * y ≤ (L + ε) * y := by nlinarith
  exact le_of_mul_le_mul_right h6 hy0

/-- **The density of the resonances.** -/
theorem CompactClass.density (hV : CompactClass V) :
    Tendsto (fun r : ℝ => (countIn (res V) {z | ‖z‖ ≤ r}).toReal / r) atTop
      (𝓝 (2 / Real.pi * hullLength V)) := by
  obtain ⟨κ, hκ⟩ := hV.axis_asymp
  have h1 := hV.kappa_eq hκ
  obtain ⟨-, -, -, hD, -, -⟩ := hV.direct
  obtain ⟨c, hc, hcount⟩ := hD.linear (res_zero V)
  have hπ := Real.pi_pos
  refine count_asymp hc (res_zero V) hcount hD.finite
    (mul_nonneg (by positivity) (hullLength_nonneg V)) (fun ε hε => ?_) fun ε hε => ?_
  · obtain ⟨L, ⟨hL, a, ha⟩, h2⟩ := exists_lt_of_csInf_lt hV.hull_set
      (show hullLength V < hullLength V + ε / 2 by linarith)
    obtain ⟨C, hC, h3⟩ := hV.cN_upper hL ha (ε := ε / 2) (by positivity)
    refine ⟨C, hC, fun t ht => (h3 t ht).trans ?_⟩
    have h4 : 2 / Real.pi * L ≤ 2 / Real.pi * hullLength V + ε / 2 := by
      calc _ ≤ 2 / Real.pi * (hullLength V + ε / 2) := by gcongr
        _ = 2 / Real.pi * hullLength V + 2 / Real.pi * (ε / 2) := by ring
        _ ≤ 2 / Real.pi * hullLength V + 1 * (ε / 2) := by
          gcongr; rw [div_le_one hπ]; linarith [Real.pi_gt_three]
        _ = _ := by ring
    exact add_le_add_left (mul_le_mul_of_nonneg_right (by linarith) ht.le) C
  · filter_upwards [hκ ε hε] with y hy
    have h2 := (abs_le.1 hy).1
    have h3 : Real.pi * (2 / Real.pi * hullLength V) = 2 * κ := by rw [h1]; field_simp
    rw [h3]; linarith

/-! ### Sobolev regularity -/

/-- Sufficiency of the integral condition. -/
theorem CompactClass.sobolev_of (hV : CompactClass V) {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (hU : wU V = calU (res V) 0 m Q) (hA : Admissible (res V) 0 m Q fun x => x ^ 2)
    (hi : IntegrableOn (fun x : ℝ => x ^ (2 + 2 * ε) * logPot (res V) 0 m Q x) (Ioi 1)) :
    InSobolev ε V := by
  have hE := hV.em
  obtain ⟨-, -, -, hD, -, -⟩ := hV.direct
  have hG : GenSum 2 0 (res V) := hD.genSum zero_le_one (by norm_num)
  have hS : ∀ z, res V z ≠ 0 → z.im ≠ 0 := fun z => res_im_ne_zero hE
  have hs := res_symm hE
  obtain ⟨hm, hQ, hg, -⟩ := id hA
  set g := logPot (res V) 0 m Q
  obtain ⟨M, hM⟩ := bJ_bounded hE
  have hexp : ∀ x : ℝ, 1 < x → Real.exp (g x) ≤ 1 + M ^ 2 := fun x hx => by
    have hx0 : 0 < x := by linarith
    have h1 := norm_calU_sub hG hS hs hm hg hx0
    rw [← hU, norm_wU_sub hE] at h1
    have h2 : ‖bJ (cpx V) x‖ ^ 2 ≤ M ^ 2 := by gcongr; exact hM x
    have h3 : 0 ≤ Real.exp (g x) - 1 := by linarith [Real.one_le_exp (hg x hx0)]
    have h4 : 1 * (Real.exp (g x) - 1) ≤ 4 * x ^ 2 * (Real.exp (g x) - 1) :=
      mul_le_mul_of_nonneg_right (by nlinarith) h3
    linarith
  refine (inSobolev_iff hE hV.1 hε hε').2 ?_
  have hc : Continuous fun x : ℝ => (1 + x ^ 2) ^ ε * ‖bJ (cpx V) x‖ ^ 2 :=
    (continuous_weight ε).mul (((differentiable_bJ hE.ofReal).continuous.comp
      continuous_ofReal).norm.pow 2)
  have hpar : ∀ x : ℝ, ‖bJ (cpx V) (-x : ℝ)‖ = ‖bJ (cpx V) x‖ := fun x => by
    have := bJ_conj V x
    rw [conj_ofReal] at this
    rw [ofReal_neg, this, RCLike.norm_conj]
  refine integrable_of_even_tail hc (fun x => by rw [neg_sq, hpar]) ?_
  refine (hi.const_mul (8 * (1 + M ^ 2))).mono' hc.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx1 : 1 < x := hx
  have hx0 : 0 < x := by linarith
  have hg0 := hg x hx0
  have h1 := norm_calU_sub hG hS hs hm hg hx0
  rw [← hU, norm_wU_sub hE] at h1
  have h3 : Real.exp (g x) - 1 ≤ g x * (1 + M ^ 2) := by
    have h4 := Real.add_one_le_exp (-g x)
    have h5 : Real.exp (g x) * Real.exp (-g x) = 1 := by rw [← Real.exp_add]; simp
    have h6 : Real.exp (g x) - 1 ≤ g x * Real.exp (g x) := by nlinarith [Real.exp_pos (g x)]
    exact h6.trans (mul_le_mul_of_nonneg_left (hexp x hx1) hg0)
  rw [Real.norm_of_nonneg (by positivity), h1]
  calc _ ≤ (2 * x ^ (2 * ε)) * (4 * x ^ 2 * (g x * (1 + M ^ 2))) :=
        mul_le_mul (weight_le hx1 hε hε') (mul_le_mul_of_nonneg_left h3 (by positivity))
          (mul_nonneg (by positivity) (by linarith [Real.one_le_exp hg0])) (by positivity)
    _ = _ := by rw [Real.rpow_add hx0, Real.rpow_two]; ring

/-- **Proposition 10.5.** -/
theorem compact_more' (hV : CompactClass V) (h : Admissible (res V) 0 m Q fun x => x ^ 2) :
    m = ordZero V ∧
    (∀ x : ℝ, 0 < x → Real.exp (logPot (res V) 0 m Q x) = ‖jostFunction V x‖ ^ 2 / (4 * x ^ 2)) ∧
    (res V = 0 → ∀ᵐ x : ℝ, V x = 0) ∧
    (res V ≠ 0 → 0 < hullLength V) ∧
    Tendsto (fun r : ℝ => (countIn (res V) {z | ‖z‖ ≤ r}).toReal / r) atTop
      (𝓝 (2 / Real.pi * hullLength V)) ∧
    ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → (InSobolev ε V ↔
      IntegrableOn (fun x : ℝ => x ^ (2 + 2 * ε) * logPot (res V) 0 m Q x) (Ioi 1)) := by
  have hE := hV.em
  obtain ⟨Q', h1, h2, hD, h3, h4⟩ := hV.direct
  have hA := hV.admissible le_rfl zero_le_one hV.sobolev_zero h1 h2 h3
  obtain ⟨rfl, rfl⟩ := logPot_unique' h.2.2.2 (by simpa using hA.2.2.2)
  refine ⟨rfl, fun x hx => by rw [h4 x hx, jostFunction_eq hE], fun h0 => ?_, fun h0 => ?_,
    hV.density, fun ε hε hε' => ⟨fun h5 => (hV.admissible hε hε' h5 h1 h2 h3).2.2.2,
      fun h5 => hV.sobolev_of hε hε' h2 h h5⟩⟩
  · refine hV.ae_zero ?_
    have h5 := hV.density
    have h6 : Tendsto (fun r : ℝ => (countIn (res V) {z | ‖z‖ ≤ r}).toReal / r) atTop (𝓝 0) := by
      simp [h0, countIn]
    have h7 := tendsto_nhds_unique h5 h6
    have h8 : 0 < 2 / Real.pi := by have := Real.pi_pos; positivity
    exact ((mul_eq_zero.1 h7).resolve_left h8.ne').le
  · by_contra h5
    exact h0 (res_of_ae_zero hE (hV.ae_zero (not_lt.1 h5)))

end RapidDecay
