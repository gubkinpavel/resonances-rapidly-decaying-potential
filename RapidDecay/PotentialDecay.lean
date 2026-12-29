module

public import RapidDecay.PotentialB
public import RapidDecay.Classes

/-!
# Decay of potentials from bounds of the numerator

If `|b(k)| ≤ D (1 + |k|)^{-4} exp(E (1 + |Im k|)^σ)` with `σ = ρ_δ`, then the potential satisfies (1.4).
For `σ = 1` it has compact support.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Complex Set Topology
open scoped ComplexConjugate

namespace RapidDecay

variable {b : ℂ → ℂ} {V : ℝ → ℝ} {δ σ D E : ℝ}

/-- The bound of the numerator. -/
def NumBound (b : ℂ → ℂ) (σ D E : ℝ) : Prop :=
  ∀ k, ‖b k‖ ≤ D * ((1 + ‖k‖) ^ 4)⁻¹ * Real.exp (E * (1 + |k.im|) ^ σ)

theorem NumBound.strip (h : NumBound b σ D E) (hσ : 0 ≤ σ) (hD : 0 ≤ D) (hE : 0 ≤ E) :
    StripDecay b := .of_four fun Y => by
  refine ⟨D * Real.exp (E * (1 + |Y|) ^ σ), fun k hk => (h k).trans ?_⟩
  rw [mul_right_comm]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hD)
    (by positivity)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    (by linarith [le_abs_self Y]) hσ) hE

/-- A continuous function satisfying (1.4) belongs to `𝒲_δ`. -/
theorem PointwiseDecay.decayClass (hδ : 0 < δ) (h : PointwiseDecay δ V) (hc : Continuous V) :
    DecayClass δ V := by
  obtain ⟨C, ν, x₀, hν, h⟩ := h
  obtain ⟨N, hN⟩ := (isCompact_Icc (a := -|x₀|) (b := |x₀|)).exists_bound_of_continuousOn
    hc.continuousOn
  have N0 : 0 ≤ N := (norm_nonneg _).trans (hN 0 (by simp))
  set p := 1 + δ with hp
  have hp1 : 0 < p := by positivity
  set G : ℝ → ℝ := fun x => (C ^ 2 + N ^ 2 * Real.exp (2 * ν * |x₀| ^ p)) *
    Real.exp (-ν * |x| ^ p) with hG
  have iG : Integrable G := by
    refine Integrable.const_mul ?_ _
    obtain ⟨K, -, hK⟩ := linear_le_rpow hδ (a := 1) zero_le_one hν
    have cw : Continuous fun x : ℝ => |x| ^ p := Continuous.rpow_const (by fun_prop)
      fun x => .inr hp1.le
    refine (integrable_exp_neg_abs'.const_mul (Real.exp K)).mono'
      (by fun_prop : Continuous fun x : ℝ => Real.exp (-ν * |x| ^ p)).aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [hK |x| (abs_nonneg x)])
  have key : ∀ x, V x ^ 2 * Real.exp (ν * |x| ^ p) ≤ G x := fun x => by
    rcases le_total |x₀| |x| with hx | hx
    · have h1 := h x ((le_abs_self _).trans hx)
      have h2 : V x ^ 2 ≤ C ^ 2 * Real.exp (-(2 * ν * |x| ^ p)) := by
        rw [← sq_abs]
        calc |V x| ^ 2 ≤ (C * Real.exp (-ν * |x| ^ p)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          _ = _ := by rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; push_cast; ring
      calc _ ≤ C ^ 2 * Real.exp (-(2 * ν * |x| ^ p)) * Real.exp (ν * |x| ^ p) :=
            mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ = C ^ 2 * Real.exp (-ν * |x| ^ p) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
            (Real.exp_pos _).le
    · have h1 := hN x (abs_le.1 hx)
      have h2 : V x ^ 2 ≤ N ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have h3 : |x| ^ p ≤ |x₀| ^ p := Real.rpow_le_rpow (abs_nonneg _) hx hp1.le
      calc _ ≤ N ^ 2 * (Real.exp (2 * ν * |x₀| ^ p) * Real.exp (-ν * |x| ^ p)) := by
            refine mul_le_mul h2 ?_ (Real.exp_pos _).le (by positivity)
            rw [← Real.exp_add]
            exact Real.exp_le_exp.2 (by nlinarith)
        _ = N ^ 2 * Real.exp (2 * ν * |x₀| ^ p) * Real.exp (-ν * |x| ^ p) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
            (Real.exp_pos _).le
  have cw : Continuous fun x : ℝ => |x| ^ p := Continuous.rpow_const (by fun_prop)
    fun x => .inr hp1.le
  refine ⟨(memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2 (iG.mono'
    (hc.pow 2).aestronglyMeasurable (.of_forall fun x => ?_)), ν, hν, iG.mono'
    (by fun_prop : Continuous fun x => V x ^ 2 * Real.exp (ν * |x| ^ p)).aestronglyMeasurable
    (.of_forall fun x => ?_)⟩
  · rw [Real.norm_of_nonneg (by positivity)]
    exact (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))).trans (key x)
  · rw [Real.norm_of_nonneg (by positivity)]; exact key x

/-- The estimate on lines given by `NumBound`. -/
theorem NumBound.line (h : NumBound b σ D E) (hD : 0 ≤ D) (Y : ℝ) (hY : 1 ≤ Y) :
    (∀ u, ‖b (ln Y u)‖ ≤ D * Real.exp (E * (1 + Y) ^ σ) * ((1 + ‖ln Y u‖) ^ 3)⁻¹) ∧
    ∀ u, ‖b (-ln Y u)‖ ≤ D * Real.exp (E * (1 + Y) ^ σ) * ((1 + ‖ln Y u‖) ^ 3)⁻¹ := by
  constructor <;> intro u
  · calc _ ≤ D * Real.exp (E * (1 + Y) ^ σ) * ((1 + ‖ln Y u‖) ^ 4)⁻¹ := by
          refine (h _).trans_eq ?_
          rw [ln_im, abs_of_pos (by linarith)]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (inv_pow_four_le _) (by positivity)
  · calc _ ≤ D * Real.exp (E * (1 + Y) ^ σ) * ((1 + ‖ln Y u‖) ^ 4)⁻¹ := by
          refine (h _).trans_eq ?_
          rw [norm_neg, neg_im, ln_im, abs_neg, abs_of_pos (by linarith)]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (inv_pow_four_le _) (by positivity)

/-- The bound (1.4) from the values on lines. -/
theorem pointwise_of_lines (hδ : 0 < δ) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (h : ∀ Y S : ℝ, 1 ≤ Y → 0 ≤ S → S = D * Real.exp (E * (1 + Y) ^ rho δ) →
      ∀ x, S * Real.exp (-2 * Y * x) ≤ 1 / 4 →
          |V x| ≤ 16 * Real.pi * (S * Real.exp (-2 * Y * x)) ∧
          |V (-x)| ≤ 16 * Real.pi * (S * Real.exp (-2 * Y * x))) : PointwiseDecay δ V := by
  have hρ : 0 < rho δ := by unfold rho; positivity
  set E₁ := max 1 (E * 2 ^ rho δ) with hE₁
  have E1 : 1 ≤ E₁ := le_max_left _ _
  have E0 : 0 < E₁ := by linarith
  set ν := (E₁ ^ δ)⁻¹ with hν
  have ν0 : 0 < ν := by positivity
  have t : Tendsto (fun x : ℝ => D * Real.exp (-ν * x ^ (1 + δ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => -ν * x ^ (1 + δ)) atTop atBot :=
      (tendsto_rpow_atTop (by linarith : 0 < 1 + δ)).const_mul_atTop_of_neg (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul D
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.1 (t.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  refine ⟨16 * Real.pi * D, ν, max E₁ x₁, ν0, fun x hx => ?_⟩
  set y := |x| with hy
  have y1 : E₁ ≤ y := (le_max_left _ _).trans hx
  have y0 : 0 < y := by linarith
  set Y := (y / E₁) ^ δ with hY
  have Y1 : 1 ≤ Y := Real.one_le_rpow ((one_le_div E0).2 y1) hδ.le
  have e1 : E₁ * Y ^ rho δ = y * Y := by
    have : δ * rho δ = δ + 1 := by unfold rho; field_simp
    rw [hY, ← Real.rpow_mul (by positivity), this, Real.rpow_add (by positivity), Real.rpow_one]
    field_simp
  have e2 : y * Y = ν * y ^ (1 + δ) := by
    rw [hY, hν, Real.div_rpow y0.le E0.le, Real.rpow_add y0, Real.rpow_one]; field_simp
  have b1 : E * (1 + Y) ^ rho δ ≤ y * Y := by
    rw [← e1]
    calc E * (1 + Y) ^ rho δ ≤ E * (2 * Y) ^ rho δ :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) (by linarith) hρ.le) hE
      _ = E * 2 ^ rho δ * Y ^ rho δ := by rw [Real.mul_rpow (by norm_num) (by linarith)]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have b2 : D * Real.exp (E * (1 + Y) ^ rho δ) * Real.exp (-2 * Y * y) ≤
      D * Real.exp (-ν * y ^ (1 + δ)) := by
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hD
  have h1 := h Y _ Y1 (by positivity) rfl y (b2.trans (hx₁ y ((le_max_right _ _).trans hx)).le)
  have b3 := mul_le_mul_of_nonneg_left b2 (by positivity : 0 ≤ 16 * Real.pi)
  rw [mul_assoc (16 * Real.pi)]
  rcases abs_choice x with hc | hc
  · rw [← hy] at hc; rw [← hc]; exact h1.1.trans b3
  · rw [← hy] at hc
    have : x = -y := by linarith
    rw [this]; exact h1.2.trans b3

/-- For a numerator of exponential type the support is compact. -/
theorem compact_of_lines (hc : Continuous V) (hD : 0 ≤ D)
    (h : ∀ Y S : ℝ, 1 ≤ Y → 0 ≤ S → S = D * Real.exp (E * (1 + Y) ^ (1 : ℝ)) →
      ∀ x, S * Real.exp (-2 * Y * x) ≤ 1 / 4 →
          |V x| ≤ 16 * Real.pi * (S * Real.exp (-2 * Y * x)) ∧
          |V (-x)| ≤ 16 * Real.pi * (S * Real.exp (-2 * Y * x))) : CompactClass V := by
  have key : ∀ x, |E| + 1 ≤ x → V x = 0 ∧ V (-x) = 0 := fun x hx => by
    have t : Tendsto (fun Y : ℝ => D * Real.exp (E * (1 + Y) ^ (1 : ℝ)) * Real.exp (-2 * Y * x))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun Y : ℝ => E + -(2 * x - E) * Y) atTop atBot := by
        refine tendsto_atBot_add_const_left _ _ (tendsto_id.const_mul_atTop_of_neg ?_)
        linarith [le_abs_self E, abs_nonneg E]
      have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul D
      rw [mul_zero] at h2
      refine h2.congr fun Y => ?_
      rw [Function.comp_apply, mul_assoc, ← Real.exp_add, Real.rpow_one]; congr 2; ring
    have t2 := t.const_mul (16 * Real.pi)
    rw [mul_zero] at t2
    have ev : ∀ᶠ Y : ℝ in atTop, |V x| ≤ 16 * Real.pi * (D * Real.exp (E * (1 + Y) ^ (1 : ℝ)) *
        Real.exp (-2 * Y * x)) ∧ |V (-x)| ≤ 16 * Real.pi * (D * Real.exp (E * (1 + Y) ^ (1 : ℝ)) *
        Real.exp (-2 * Y * x)) := by
      filter_upwards [eventually_ge_atTop 1, t.eventually (gt_mem_nhds (by norm_num :
        (0 : ℝ) < 1 / 4))] with Y hY h3
      exact h Y _ hY (by positivity) rfl x h3.le
    exact ⟨abs_nonpos_iff.1 (ge_of_tendsto t2 (ev.mono fun Y h => h.1)),
      abs_nonpos_iff.1 (ge_of_tendsto t2 (ev.mono fun Y h => h.2))⟩
  have z : ∀ x, |E| + 1 ≤ |x| → V x = 0 := fun x hx => by
    rcases abs_choice x with hc | hc
    · exact (key x (by rwa [hc] at hx)).1
    · have := (key (-x) (by rwa [hc] at hx)).2
      rwa [neg_neg] at this
  refine ⟨hc.memLp_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -(|E| + 1)) (b := |E| + 1)) fun x hx => ?_), |E| + 1, .of_forall z⟩
  by_contra h1
  refine hx (z x ?_)
  by_contra h2
  exact h1 (abs_le.1 (not_le.1 h2).le)

end RapidDecay
