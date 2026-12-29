module

public import RapidDecay.Growth
public import RapidDecay.Count
public import RapidDecay.ResUpper

/-!
# Theorem 1.3

The order of the Jost function, the counting function of the resonances and the resonance-free region
for potentials of the class `𝒲_δ`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

variable {V : ℝ → ℝ} {δ : ℝ}

theorem res_zero (V : ℝ → ℝ) : res V 0 = 0 := by simp [res]

theorem resLow_le (V : ℝ → ℝ) (z : ℂ) : resLow V z ≤ res V z := by
  unfold resLow; split_ifs <;> simp

theorem wJ_eq_zero_of_resLow (hV : EM V) {z : ℂ} (hz : resLow V z ≠ 0) :
    z.im < 0 ∧ wJ (cpx V) z = 0 := by
  unfold resLow at hz
  split_ifs at hz with h1
  · refine ⟨h1, ?_⟩
    have h0 : z ≠ 0 := by rintro rfl; simp at h1
    by_contra h2
    exact hz ((res_eq_zero_iff hV h0).2 h2)
  · exact absurd rfl hz

/-- The counting function of all zeros of the Jost function. -/
theorem discGrowth_res (hV : EM V) {a : ℝ} (ha : 0 ≤ a) (hg : ExpGrowth (wJ (cpx V)) a) :
    DiscGrowth (res V) a :=
  discGrowth_of_expGrowth (differentiable_wJ hV.ofReal) (analyticOrderAt_wJ_ne_top hV) ha hg
    (res_zero V) fun _ hz => (res_eq hV hz).le

theorem DiscGrowth.mono {S T : ℂ → ℕ} {a : ℝ} (h : DiscGrowth T a) (hST : S ≤ T) :
    DiscGrowth S a := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun r hr => (tsum_le_tsum (fun z => by exact_mod_cast hST z)).trans (hC r hr)⟩

/-- (1.10) for zeros of the Jost function. -/
theorem DecayClass.depth (hδ : 0 < δ) (h : DecayClass δ V) :
    ∃ c C : ℝ, 0 < c ∧ ∀ z : ℂ, wJ (cpx V) z = 0 → 1 ≤ ‖z‖ →
        c * Real.log ‖z‖ ^ (1 / rho δ) - C ≤ |z.im| := by
  obtain ⟨C, hC, hb⟩ := h.wJ_bound hδ
  have hρ := one_lt_rho hδ
  have hρ0 : 0 < rho δ := by linarith
  set D := (C + 1) ^ (1 / rho δ)
  have hD : 0 < D := by positivity
  refine ⟨D⁻¹, 1, by positivity, fun z hz h1 => ?_⟩
  have h2 := hb z
  rw [hz, zero_sub, norm_neg, norm_mul, norm_mul, norm_I, norm_ofNat] at h2
  have h3 : Real.log ‖z‖ ≤ (C + 1) * (1 + |z.im|) ^ rho δ := by
    rw [Real.log_le_iff_le_exp (by linarith)]
    have h4 : Real.exp (C * (1 + max 0 (-z.im)) ^ rho δ) ≤
        Real.exp ((C + 1) * (1 + |z.im|) ^ rho δ) := by
      gcongr
      · linarith
      · exact max_le (abs_nonneg _) (neg_le_abs _)
    linarith
  have h4 : Real.log ‖z‖ ^ (1 / rho δ) ≤ D * (1 + |z.im|) := by
    calc _ ≤ ((C + 1) * (1 + |z.im|) ^ rho δ) ^ (1 / rho δ) := by
          have := Real.log_nonneg h1
          gcongr
      _ = _ := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
            mul_one_div_cancel hρ0.ne', Real.rpow_one]
  rw [inv_mul_eq_div, sub_le_iff_le_add, div_le_iff₀ hD]
  linarith

/-- **Theorem 1.3.** -/
theorem order_bounds' (hδ : 0 < δ) (hV : DecayClass δ V) :
    entireOrder (jostFunction V) ≤ (rho δ : ℝ) ∧ DiscGrowth (resLow V) (rho δ) ∧
      ∃ c C : ℝ, 0 < c ∧ ∀ z : ℂ, resLow V z ≠ 0 → 1 ≤ ‖z‖ →
        c * Real.log ‖z‖ ^ (1 / rho δ) - C ≤ |z.im| := by
  have hem := hV.em hδ
  have hρ : 0 ≤ rho δ := by linarith [one_lt_rho hδ]
  have hg := hV.expGrowth_wJ hδ
  refine ⟨by rw [jostFunction_eq hem]; exact order_le_of_expGrowth hρ hg,
    (discGrowth_res hem hρ hg).mono (resLow_le V), ?_⟩
  obtain ⟨c, C, hc, h⟩ := hV.depth hδ
  exact ⟨c, C, hc, fun z hz => h z (wJ_eq_zero_of_resLow hem hz).2⟩

end RapidDecay
