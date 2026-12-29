module

public import RapidDecay.HadamardAxis
public import RapidDecay.CompactSupport
public import RapidDecay.LogPoisson

/-!
# The canonical product of the resonances on the imaginary axis

For a potential with compact support, `∑ log (1 + y² / |λ|²)` over the nonzero zeros of the Jost
function is `2 κ y + o(y)` as `y → ∞`.
-/

@[expose] public section

noncomputable section

open Filter Topology Complex Set
open scoped ComplexConjugate

namespace RapidDecay

variable {V : ℝ → ℝ} {S : ℂ → ℕ}

/-- The Blaschke sum over all zeros of the Jost function. -/
theorem CompactClass.blaschke (hV : CompactClass V) :
    (∃ R : ℝ, 0 < R ∧ ∀ z, 0 ≤ z.im → res V z ≠ 0 → ‖z‖ ≤ R) ∧
      Summable fun z : ℂ => (res V z : ℝ) * (|z.im| / ‖z‖ ^ 2) := by
  have hE := hV.em
  have hg := expGrowth_of_compact hE hV.2
  have hD := discGrowth_res hE zero_le_one hg
  have oV : entireOrder (jostFunction V) < ⊤ :=
    (order_bounds' one_pos (hV.decayClass one_pos)).1.trans_lt (EReal.coe_lt_top _)
  obtain ⟨R, hR, h1⟩ := one_le_norm_wJ hE
  have hup : ∀ z, 0 ≤ z.im → res V z ≠ 0 → ‖z‖ ≤ max R 1 := fun z hz hz1 => by
    have hz0 : z ≠ 0 := by rintro rfl; exact hz1 (res_zero V)
    by_contra h2
    refine hz1 ((res_eq_zero_iff hE hz0).2 fun h3 => ?_)
    have h4 := h1 z hz ((le_max_left _ _).trans (not_le.1 h2).le)
    rw [h3, norm_zero] at h4
    linarith
  refine ⟨⟨max R 1, by positivity, hup⟩, ?_⟩
  have h2 := blaschke_of_discGrowth hE oV (hD.mono (resLow_le V))
  refine (summable_congr_cofinite ?_).1 h2
  filter_upwards [(hD.finite (max R 1)).compl_mem_cofinite] with z hz
  by_cases h3 : res V z = 0
  · have : resLow V z = 0 := Nat.le_zero.1 (h3 ▸ resLow_le V z)
    simp [h3, this]
  · have h4 : z.im < 0 := by
      by_contra h5
      exact hz ⟨hup z (not_lt.1 h5) h3, h3⟩
    rw [resLow, ite_eq_left h4, abs_of_neg h4]

/-- One term of the comparison. -/
theorem axis_term {a s t : ℝ} (ht : 0 ≤ t) (ha : a = t ^ 2) (hs : |s| ≤ 2 * t) (h : 0 ≤ s ∨ 2 ≤ t) :
    |Real.log (1 + a + s) - Real.log (1 + a)| ≤ 5 * |s| / (1 + a) := by
  have ha0 : 0 < 1 + a := by rw [ha]; positivity
  have h5 : (1 + a) / 5 ≤ 1 + a + s := by
    rcases h with h | h
    · linarith
    · have := neg_le_of_abs_le hs
      rw [ha]; nlinarith
  have hp : 0 < 1 + a + s := by linarith
  have key : ∀ x y : ℝ, 0 < x → 0 < y → Real.log x - Real.log y ≤ (x - y) / y := fun x y hx hy => by
    rw [← Real.log_div hx.ne' hy.ne']
    have := Real.log_le_sub_one_of_pos (div_pos hx hy)
    rwa [sub_div, div_self hy.ne']
  rw [abs_le]
  constructor
  · have h1 := key _ _ ha0 hp
    have h2 : (1 + a - (1 + a + s)) / (1 + a + s) ≤ 5 * |s| / (1 + a) := by
      rw [div_le_div_iff₀ hp ha0]
      calc _ = -s * (1 + a) := by ring
        _ ≤ |s| * (1 + a) := by gcongr; exact neg_le_abs s
        _ ≤ |s| * (5 * (1 + a + s)) := by gcongr; linarith
        _ = _ := by ring
    linarith
  · have h1 := key _ _ hp ha0
    refine h1.trans ?_
    gcongr
    have := le_abs_self s
    have := abs_nonneg s
    linarith

/-- The Blaschke sum with a cutoff tends to zero. -/
theorem blaschke_cut (hB : Summable fun z : ℂ => (S z : ℝ) * (|z.im| / ‖z‖ ^ 2)) (h0 : S 0 = 0) :
    Tendsto (fun y : ℝ => ∑' z : ℂ, (S z : ℝ) * (|z.im| / ‖z‖ ^ 2) / (1 + (y / ‖z‖) ^ 2))
      atTop (𝓝 0) := by
  have h1 := tendsto_tsum_of_dominated_convergence (𝓕 := (atTop : Filter ℝ))
    (f := fun y z => (S z : ℝ) * (|z.im| / ‖z‖ ^ 2) / (1 + (y / ‖z‖) ^ 2)) (g := fun _ : ℂ => (0 : ℝ))
    hB (fun z => ?_) (Eventually.of_forall fun y z => ?_)
  · simpa using h1
  · by_cases hz : z = 0
    · simp [hz, h0]
    have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
    refine tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ ?_)
    exact (tendsto_pow_atTop two_ne_zero).comp (tendsto_id.atTop_div_const hz0)
  · rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_self (by positivity) (by nlinarith [sq_nonneg (y / ‖z‖)])

theorem log_eventually (C : ℝ) (m : ℕ) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, 2 * (C + 2 * Real.log (1 + y)) + m * Real.log y + c ≤ ε / 2 * y := by
  obtain ⟨D, hD, h⟩ := log_one_add_sq_le (a := 1) (η := ε / (4 * (4 + m))) zero_le_one (by positivity)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop ((2 * C + c + (4 + m) * D) / (ε / 4))] with y hy hy'
  have h1 := h y (by linarith)
  have h2 : Real.log (1 + y) ≤ D + ε / (4 * (4 + m)) * y := by
    refine (Real.log_le_log (by linarith) ?_).trans h1
    nlinarith
  have h3 : Real.log y ≤ Real.log (1 + y) := Real.log_le_log (by linarith) (by linarith)
  rw [div_le_iff₀ (by positivity)] at hy'
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  have h4 : (4 + m) * Real.log (1 + y) ≤ (4 + m) * D + ε / 4 * y := by
    calc _ ≤ (4 + m) * (D + ε / (4 * (4 + m)) * y) := by gcongr
      _ = _ := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left h3 hm]

/-- **Asymptotics on the imaginary axis.** -/
theorem CompactClass.axis_asymp (hV : CompactClass V) :
    ∃ κ : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ y : ℝ in atTop, |logSum (res V) y - 2 * κ * y| ≤ ε * y := by
  have hE := hV.em
  have hg := expGrowth_of_compact hE hV.2
  have hD := discGrowth_res hE zero_le_one hg
  obtain ⟨⟨R, hR, hup⟩, hB⟩ := hV.blaschke
  obtain ⟨κ, -, m, c, h⟩ := hadamard_axis (S := res V) (F := wJ (cpx V)) (fun z hz => res_eq hE hz)
    (res_zero V) (differentiable_wJ hE.ofReal) (analyticOrderAt_wJ_ne_top hE) hg (wJ_conj V) hB
  obtain ⟨R', hR', h1⟩ := one_le_norm_wJ hE
  obtain ⟨C, hC, h2⟩ := expGrowth_upper hE
  obtain ⟨c', hc', hcount⟩ := hD.linear (res_zero V)
  refine ⟨κ, fun ε hε => ?_⟩
  set W : ℝ → ℝ := fun y => ∑' z : ℂ, (res V z : ℝ) * (|z.im| / ‖z‖ ^ 2) / (1 + (y / ‖z‖) ^ 2)
  have hW : ∀ᶠ y in atTop, W y ≤ ε / 20 :=
    (blaschke_cut hB (res_zero V)).eventually_le_const (by positivity)
  have hlog : ∀ᶠ y : ℝ in atTop, 2 * (C + 2 * Real.log (1 + y)) + m * Real.log y + |c| ≤
      ε / 2 * y := log_eventually C m |c| hε
  filter_upwards [hW, hlog, eventually_ge_atTop (max (2 * R) (max R' 1))] with y hy1 hy2 hy3
  have y1 : 1 ≤ y := (le_max_right _ _).trans ((le_max_right _ _).trans hy3)
  have y2 : 2 * R ≤ y := (le_max_left _ _).trans hy3
  have y3 : R' ≤ y := (le_max_left _ _).trans ((le_max_right _ _).trans hy3)
  have y0 : 0 < y := by linarith
  have hn : ‖(y : ℂ) * I‖ = y := by simp [abs_of_pos y0]
  have w1 := h1 (y * I) (by simp [y0.le]) (by rw [hn]; exact y3)
  have w2 := h2 (y * I) (by simp [y0.le])
  have w3 := h y y0 (norm_pos_iff.1 (by linarith))
  have w4 := (summable_logSum hc' hcount y0).hasSum
  have w5 := w4.sub w3
  have hWs : Summable fun z : ℂ => (res V z : ℝ) * (|z.im| / ‖z‖ ^ 2) / (1 + (y / ‖z‖) ^ 2) :=
    Summable.of_nonneg_of_le (fun z => by positivity)
      (fun z => div_le_self (by positivity) (by nlinarith [sq_nonneg (y / ‖z‖)])) hB
  have w6 := tsum_of_norm_bounded (hWs.hasSum.mul_left (10 * y)) (fun z => ?_) |>.trans
    (mul_le_mul_of_nonneg_left hy1 (by positivity)) |> fun h => (w5.tsum_eq ▸ h)
  · have w7 : 0 ≤ Real.log ‖wJ (cpx V) (y * I)‖ := Real.log_nonneg w1
    have w8 : Real.log ‖wJ (cpx V) (y * I)‖ ≤ C + 2 * Real.log (1 + y) := by
      rw [hn] at w2
      exact (Real.log_le_iff_le_exp (by linarith)).2 w2
    have w9 : 0 ≤ (m : ℝ) * Real.log y := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg y1)
    rw [Real.norm_eq_abs, abs_le] at w6
    have := abs_le.1 (le_refl |c|)
    change |(∑' z : ℂ, _) - _| ≤ _
    rw [abs_le]
    constructor <;> linarith [w6.1, w6.2]
  · by_cases hz : res V z = 0
    · simp [hz]
    have hz0 : 0 < ‖z‖ := norm_pos_iff.2 (by rintro rfl; exact hz (res_zero V))
    have := axis_term (a := (y / ‖z‖) ^ 2) (s := -(2 * y * z.im / ‖z‖ ^ 2)) (t := y / ‖z‖)
      (by positivity) rfl ?_ ?_
    · rw [← mul_sub, norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs, abs_sub_comm,
        ← div_pow, sub_eq_add_neg (1 + _)]
      refine (mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)).trans (le_of_eq ?_)
      rw [abs_neg, abs_div, abs_mul, abs_of_pos (show 0 < 2 * y by linarith),
        abs_of_pos (show 0 < ‖z‖ ^ 2 by positivity)]
      ring
    · rw [abs_neg, abs_div, abs_mul, abs_of_pos (show 0 < 2 * y by linarith),
        abs_of_pos (show 0 < ‖z‖ ^ 2 by positivity), div_le_iff₀ (by positivity)]
      have := abs_im_le_norm z
      calc _ ≤ 2 * y * ‖z‖ := by gcongr
        _ = _ := by field_simp
    · rcases le_or_gt 0 z.im with h3 | h3
      · right
        rw [le_div_iff₀ hz0]
        linarith [hup z h3 hz]
      · left
        rw [← neg_div]
        have : 0 ≤ -(2 * y * z.im) := by nlinarith
        positivity

end RapidDecay
