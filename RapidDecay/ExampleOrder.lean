module

public import RapidDecay.ExampleOneB
public import RapidDecay.SubsetNec

/-!
# Potentials whose Jost functions have a given order

For `ρ > 1` the potential of Theorem 1.4 is applied to the points `-in` with multiplicities
`⌈n^{ρ-1}⌉`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Complex Set Topology
open scoped ComplexConjugate ENNReal

namespace RapidDecay

variable {ρ a δ δ' : ℝ} {V : ℝ → ℝ}

open Classical in
/-- The points `-in` with multiplicities `⌈n^{ρ-1}⌉`. -/
def rayS (ρ : ℝ) (z : ℂ) : ℕ :=
  if ∃ n : ℕ, 1 ≤ n ∧ z = -(n * I) then ⌈|z.im| ^ (ρ - 1)⌉₊ else 0

theorem rayS_ne {z : ℂ} (h : rayS ρ z ≠ 0) : ∃ n : ℕ, 1 ≤ n ∧ z = -(n * I) := by
  by_contra h1; exact h (by rw [rayS, ite_eq_right h1])

theorem rayS_low : InLowerHalfPlane (rayS ρ) := fun z hz => by
  obtain ⟨n, hn, rfl⟩ := rayS_ne hz
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  simp; linarith

theorem rayS_apply {n : ℕ} (hn : 1 ≤ n) : rayS ρ (-(n * I)) = ⌈(n : ℝ) ^ (ρ - 1)⌉₊ := by
  rw [rayS, ite_eq_left ⟨n, hn, rfl⟩]; simp

theorem rayS_rect (hρ : 1 < ρ) : RectGrowth (rayS ρ) ρ := by
  classical
  refine ⟨2, fun Y hY x => ?_⟩
  have Y0 : 0 < Y := by linarith
  refine (countIn_le_iff (by positivity)).2 fun F hF => ?_
  have h1 : ∀ z ∈ F, rayS ρ z ≠ 0 → (rayS ρ z : ℝ) ≤ 2 * Y ^ (ρ - 1) := fun z hz h0 => by
    obtain ⟨n, hn, rfl⟩ := rayS_ne h0
    have h2 : (n : ℝ) ≤ Y := by simpa using (hF _ hz).2
    rw [rayS_apply hn]
    have h3 : (n : ℝ) ^ (ρ - 1) ≤ Y ^ (ρ - 1) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) h2 (by linarith)
    have h4 : 1 ≤ Y ^ (ρ - 1) := Real.one_le_rpow hY (by linarith)
    linarith [Nat.ceil_lt_add_one (show 0 ≤ (n : ℝ) ^ (ρ - 1) by positivity)]
  have h2 : ({z ∈ F | rayS ρ z ≠ 0} : Finset ℂ) ⊆
      (Finset.Icc 1 ⌊Y⌋₊).image fun n : ℕ => -((n : ℂ) * I) := fun z hz => by
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hz
    obtain ⟨n, hn, rfl⟩ := rayS_ne h4
    refine Finset.mem_image_of_mem _ (Finset.mem_Icc.2 ⟨hn, Nat.le_floor ?_⟩)
    simpa using (hF _ h3).2
  have h3 : (({z ∈ F | rayS ρ z ≠ 0} : Finset ℂ).card : ℝ) ≤ Y := by
    calc _ ≤ (((Finset.Icc 1 ⌊Y⌋₊).image fun n : ℕ => -((n : ℂ) * I)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card h2
      _ ≤ ((Finset.Icc 1 ⌊Y⌋₊).card : ℝ) := by exact_mod_cast Finset.card_image_le
      _ = ⌊Y⌋₊ := by simp
      _ ≤ Y := Nat.floor_le Y0.le
  calc ∑ z ∈ F, (rayS ρ z : ℝ) = ∑ z ∈ F with rayS ρ z ≠ 0, (rayS ρ z : ℝ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun z _ => ?_
        split_ifs with h
        · rfl
        · rw [not_not.1 h, Nat.cast_zero]
    _ ≤ ∑ z ∈ F with rayS ρ z ≠ 0, 2 * Y ^ (ρ - 1) := Finset.sum_le_sum fun z hz =>
        h1 z (Finset.mem_filter.1 hz).1 (Finset.mem_filter.1 hz).2
    _ = ({z ∈ F | rayS ρ z ≠ 0} : Finset ℂ).card * (2 * Y ^ (ρ - 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Y * (2 * Y ^ (ρ - 1)) := by gcongr
    _ = 2 * Y ^ ρ := by
        rw [Real.rpow_sub_one Y0.ne']; field_simp

theorem rayS_depth (hρ : 1 < ρ) : LogDepth (rayS ρ) (1 / ρ) := by
  refine logDepth_of_log hρ.le (by field_simp) (rayS_rect hρ).disc.finite
    (fun z hz => (rayS_low z hz).ne) zero_le_one fun z hz => ?_
  obtain ⟨n, hn, rfl⟩ := rayS_ne hz
  have e1 : ‖-((n : ℂ) * I)‖ = n := by simp
  have e2 : |(-((n : ℂ) * I)).im| = n := by simp
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  rw [e1, e2, one_mul]
  calc Real.log (1 + n) ≤ 1 + n := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    _ ≤ _ := Real.self_le_rpow_of_one_le (by linarith) hρ.le

/-- Divergence of the sums of powers. -/
theorem rayS_summable (h : Summable fun z : ℂ => (rayS ρ z : ℝ) * ‖z‖ ^ (-a)) : ρ < a := by
  have inj : Function.Injective fun n : ℕ => -(((n + 1 : ℕ) : ℂ) * I) := fun m n h => by
    simpa using h
  have h1 := h.comp_injective inj
  have h2 : Summable fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (ρ - 1 - a) := by
    refine h1.of_nonneg_of_le (fun n => by positivity) fun n => ?_
    simp only [Function.comp]
    rw [rayS_apply (by omega)]
    have e1 : ‖-(((n + 1 : ℕ) : ℂ) * I)‖ = ((n + 1 : ℕ) : ℝ) := by
      rw [norm_neg, norm_mul, norm_I, mul_one, Complex.norm_natCast]
    rw [e1, sub_eq_add_neg (ρ - 1), Real.rpow_add (by positivity)]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
  have h3 := (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (ρ - 1 - a)) 1).1 h2
  linarith [Real.summable_nat_rpow.1 h3]

theorem PointwiseDecay.anti (h : PointwiseDecay δ' V) (hd : δ ≤ δ') : PointwiseDecay δ V := by
  obtain ⟨C, ν, x₀, hν, h⟩ := h
  refine ⟨|C|, ν, max x₀ 1, hν, fun x hx => (h x ((le_max_left _ _).trans hx)).trans ?_⟩
  refine mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg _)
  have := Real.rpow_le_rpow_of_exponent_le ((le_max_right x₀ 1).trans hx)
    (show 1 + δ ≤ 1 + δ' by linarith)
  nlinarith

/-- **Section 6.1**, the orders in `[1, ρ_δ]`. -/
theorem exists_order' (hδ : 0 < δ) (h1 : 1 ≤ ρ) (h2 : ρ ≤ rho δ) :
    ∃ V : ℝ → ℝ, Continuous V ∧ DecayClass δ V ∧ PointwiseDecay δ V ∧ NoEigenvalues V ∧
      ¬ EssCompactSupport V ∧ entireOrder (jostFunction V) = (ρ : ℝ) := by
  rcases h1.eq_or_lt with rfl | hρ
  · obtain ⟨V, cV, nV, nC, ⟨C, c, hc, hb⟩, hord, -⟩ := exists_order_one'
    have pV : PointwiseDecay δ V := pointwise_of_double hc hb
    exact ⟨V, cV, pV.decayClass hδ cV, pV, nV, nC, by rw [hord]; rfl⟩
  have r0 : 0 < ρ - 1 := by linarith
  set δ' := 1 / (ρ - 1) with hδ'
  have d0 : 0 < δ' := by positivity
  have er : rho δ' = ρ := by rw [rho, hδ', one_div_one_div]; ring
  have hd : δ ≤ δ' := by
    rw [rho] at h2
    rw [hδ', le_div_iff₀ r0]
    have : (ρ - 1) * δ ≤ 1 / δ * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
    rw [one_div_mul_cancel hδ.ne'] at this
    linarith
  obtain ⟨V, cV, dV, pV, nV, hS⟩ := subset_decay_continuous' d0 rayS_low
    (S := rayS ρ) (by rw [er]; exact rayS_depth hρ) (by rw [er]; exact rayS_rect hρ)
  have eV := dV.em d0
  have hr : rayS ρ ≤ resLow V := fun z => by
    by_cases h : rayS ρ z = 0
    · rw [h]; exact Nat.zero_le _
    · rw [resLow, ite_eq_left (rayS_low z h)]; exact hS z
  have t := compactSupport_tfae' d0 dV
  have nC : ¬ EssCompactSupport V := fun h => by
    have h4 : DiscGrowth (resLow V) 1 := (t.out 3 4).1 h
    have h3 := h4.mono hr
    exact lt_irrefl _ (rayS_summable (h3.summable zero_le_one hρ))
  have h0 : ¬ ∀ᵐ x : ℝ, V x = 0 := fun h => nC ⟨0, h.mono fun x hx _ => hx⟩
  have hord := (order_bounds' d0 dV).1
  rw [er] at hord
  obtain ⟨c1, -, -⟩ := convExponent_eq_order' eV h0 (hord.trans_lt (EReal.coe_lt_top _))
  refine ⟨V, cV, (pV.anti hd).decayClass hδ cV, pV.anti hd, nV, nC, le_antisymm hord ?_⟩
  rw [← c1, convExponent]
  refine le_sInf ?_
  rintro _ ⟨a, ⟨a0, ha⟩, rfl⟩
  have h3 : Summable fun z : ℂ => (rayS ρ z : ℝ) * ‖z‖ ^ (-a) := by
    refine ha.of_nonneg_of_le (fun z => by positivity) fun z => ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr z) (by positivity)
  exact EReal.coe_le_coe (rayS_summable h3).le

end RapidDecay
