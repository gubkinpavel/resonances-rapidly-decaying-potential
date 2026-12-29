module

public import RapidDecay.RowRes
public import RapidDecay.PotentialDecay

/-!
# The rate of decay for numerators of size `exp(d|y|^ρ + A|y|)`

The choice `Y = (x/π)^δ` in the bound of the potential by the values of `b` on the line `Im k = Y`
gives `|V(±x)| ≤ C exp(-ν x^{1+δ})` for every `ν < 2^{1+δ}/((1+δ)(2π)^δ)`.
-/

@[expose] public section

noncomputable section

open Filter Complex Set Topology

namespace RapidDecay

variable {δ : ℝ} {V : ℝ → ℝ}

/-- The critical rate. -/
def nuS (δ : ℝ) : ℝ := 2 ^ (1 + δ) / ((1 + δ) * (2 * Real.pi) ^ δ)

theorem nuS_pos (hδ : 0 < δ) : 0 < nuS δ := by
  have := Real.pi_pos
  unfold nuS; positivity

theorem rate_identity (hδ : 0 < δ) {x : ℝ} (hx : 0 < x) :
    dd δ * ((x / Real.pi) ^ δ) ^ rho δ + -2 * (x / Real.pi) ^ δ * x = -nuS δ * x ^ (1 + δ) := by
  have hpi := Real.pi_pos
  have hq : 0 < x / Real.pi := by positivity
  have e1 : δ * rho δ = δ + 1 := by unfold rho; field_simp
  rw [← Real.rpow_mul hq.le, e1, Real.rpow_add hq, Real.rpow_one, Real.div_rpow hx.le hpi.le,
    nuS, dd, rho, Real.rpow_add two_pos, Real.rpow_add hx, Real.rpow_one, Real.rpow_one,
    Real.mul_rpow two_pos.le hpi.le]
  have : 0 < Real.pi ^ δ := by positivity
  have : 0 < (2 : ℝ) ^ δ := by positivity
  field_simp; ring

/-- The rate of decay from the values on lines. -/
theorem rate_of_lines (hδ : 0 < δ) (hc : Continuous V) {D A : ℝ} (hD : 0 ≤ D) (hA : 0 ≤ A)
    (h : ∀ Y S : ℝ, 1 ≤ Y → 0 ≤ S → S = D * Real.exp (dd δ * Y ^ rho δ + A * Y) →
      ∀ x, S * Real.exp (-2 * Y * x) ≤ 1 / 4 →
          |V x| ≤ 16 * Real.pi * (S * Real.exp (-2 * Y * x)) ∧
          |V (-x)| ≤ 16 * Real.pi * (S * Real.exp (-2 * Y * x))) {ν : ℝ} (h0 : 0 < ν)
    (h1 : ν < nuS δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |V x| ≤ C * Real.exp (-ν * |x| ^ (1 + δ)) := by
  have hpi := Real.pi_pos
  have t : Tendsto (fun x : ℝ => D * Real.exp (-ν * x ^ (1 + δ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => -ν * x ^ (1 + δ)) atTop atBot :=
      (tendsto_rpow_atTop (by linarith : 0 < 1 + δ)).const_mul_atTop_of_neg (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul D
  have ev : ∀ᶠ x : ℝ in atTop, |V x| ≤ 16 * Real.pi * D * Real.exp (-ν * x ^ (1 + δ)) ∧
      |V (-x)| ≤ 16 * Real.pi * D * Real.exp (-ν * x ^ (1 + δ)) := by
    filter_upwards [t.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4),
      eventually_ge_atTop Real.pi, eventually_ge_atTop (A / (nuS δ - ν))] with x a b c
    have x0 : 0 < x := by linarith
    set Y := (x / Real.pi) ^ δ
    have Y1 : 1 ≤ Y := Real.one_le_rpow ((one_le_div hpi).2 b) hδ.le
    have Yx : Y ≤ x ^ δ :=
      Real.rpow_le_rpow (by positivity) (div_le_self x0.le (by linarith [Real.pi_gt_three])) hδ.le
    have e2 : A * Y ≤ (nuS δ - ν) * x ^ (1 + δ) := by
      rw [div_le_iff₀ (by linarith)] at c
      rw [Real.rpow_add x0, Real.rpow_one]
      calc A * Y ≤ A * x ^ δ := by gcongr
        _ ≤ x * (nuS δ - ν) * x ^ δ := by gcongr
        _ = _ := by ring
    have e3 : D * Real.exp (dd δ * Y ^ rho δ + A * Y) * Real.exp (-2 * Y * x) ≤
        D * Real.exp (-ν * x ^ (1 + δ)) := by
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hD
      linarith [rate_identity hδ x0]
    obtain ⟨v1, v2⟩ := h Y _ Y1 (by positivity) rfl x (e3.trans a)
    have p : 0 ≤ 16 * Real.pi := by positivity
    rw [mul_assoc (16 * Real.pi)]
    exact ⟨v1.trans (mul_le_mul_of_nonneg_left e3 p), v2.trans (mul_le_mul_of_nonneg_left e3 p)⟩
  obtain ⟨X, hX⟩ := eventually_atTop.1 ev
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -|X|) (b := |X|)).exists_bound_of_continuousOn
    hc.continuousOn
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  refine ⟨16 * Real.pi * D + M * Real.exp (ν * |X| ^ (1 + δ)), by positivity, fun x => ?_⟩
  rw [add_mul]
  rcases le_total X |x| with hx | hx
  · have : |V x| ≤ 16 * Real.pi * D * Real.exp (-ν * |x| ^ (1 + δ)) := by
      rcases abs_choice x with e | e
      · have := (hX |x| hx).1; rwa [congrArg V e] at this
      · have := (hX |x| hx).2; rwa [show -|x| = x by rw [e, neg_neg]] at this
    exact this.trans (le_add_of_nonneg_right (by positivity))
  · have h2 := hM x (abs_le.1 (hx.trans (le_abs_self X)))
    rw [Real.norm_eq_abs] at h2
    refine h2.trans (le_trans ?_ (le_add_of_nonneg_left (by positivity)))
    rw [mul_assoc, ← Real.exp_add]
    refine le_mul_of_one_le_right M0 (Real.one_le_exp ?_)
    have : |x| ^ (1 + δ) ≤ |X| ^ (1 + δ) :=
      Real.rpow_le_rpow (abs_nonneg _) (hx.trans (le_abs_self X)) (by linarith)
    nlinarith

end RapidDecay
