module

public import RapidDecay.LogSum

/-!
# The kernel relating `∑ log (1 + y² / |λ|²)` and `∑ log⁺ (t / |λ|)`

For `ρ, y > 0` one has `log (1 + y² / ρ²) = ∫_0^∞ log⁺ (t / ρ) k_y(t) dt` with the positive kernel
`k_y(t) = 4 y² t / (t² + y²)²`, and `∫_0^∞ k_y = 2`, `∫_0^∞ t k_y(t) dt = π y`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set MeasureTheory
open Real (posLog)

namespace RapidDecay

/-- The kernel. -/
def tk (y t : ℝ) : ℝ := 4 * y ^ 2 * t / (t ^ 2 + y ^ 2) ^ 2

variable {y ρ t : ℝ}

theorem tk_nonneg (y : ℝ) (ht : 0 ≤ t) : 0 ≤ tk y t := by unfold tk; positivity

theorem hasDerivAt_quot (hy : 0 < y) (t : ℝ) : HasDerivAt (fun t : ℝ => (t ^ 2 + y ^ 2)⁻¹)
    (-(2 * t) / (t ^ 2 + y ^ 2) ^ 2) t := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + y ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).add_const (y ^ 2)
  exact h1.fun_inv (by positivity)

theorem tendsto_quot (y : ℝ) : Tendsto (fun t : ℝ => (t ^ 2 + y ^ 2)⁻¹) atTop (𝓝 0) :=
  (tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop two_ne_zero)).inv_tendsto_atTop

theorem integral_tk (hy : 0 < y) : IntegrableOn (tk y) (Ioi 0) ∧ ∫ t in Ioi 0, tk y t = 2 := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => -2 * y ^ 2 * (t ^ 2 + y ^ 2)⁻¹) (tk y t) t := fun t =>
    ((hasDerivAt_quot hy t).const_mul (-2 * y ^ 2)).congr_deriv (by unfold tk; ring)
  have hl : Tendsto (fun t : ℝ => -2 * y ^ 2 * (t ^ 2 + y ^ 2)⁻¹) atTop (𝓝 0) := by
    have h := (tendsto_quot y).const_mul (-2 * y ^ 2)
    rwa [mul_zero] at h
  have h1 := integrableOn_Ioi_deriv_of_nonneg' (a := 0) (fun t _ => hd t)
    (fun t ht => tk_nonneg y (le_of_lt ht)) hl
  refine ⟨h1, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hd t) h1 hl]
  field_simp; ring

theorem integral_mul_tk (hy : 0 < y) :
    IntegrableOn (fun t => t * tk y t) (Ioi 0) ∧ ∫ t in Ioi 0, t * tk y t = Real.pi * y := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => 2 * y * Real.arctan (t / y) -
      2 * y ^ 2 * (t * (t ^ 2 + y ^ 2)⁻¹)) (t * tk y t) t := fun t => by
    have h1 := ((hasDerivAt_id t).div_const y).arctan.const_mul (2 * y)
    have h2 := ((hasDerivAt_id t).mul (hasDerivAt_quot hy t)).const_mul (2 * y ^ 2)
    refine (h1.sub h2).congr_deriv ?_
    unfold tk
    simp only [id]
    have h3 : (t ^ 2 + y ^ 2) ≠ 0 := by positivity
    have h4 : 1 + (t / y) ^ 2 ≠ 0 := by positivity
    field_simp; ring
  have hl : Tendsto (fun t : ℝ => 2 * y * Real.arctan (t / y) - 2 * y ^ 2 * (t * (t ^ 2 + y ^ 2)⁻¹))
      atTop (𝓝 (Real.pi * y)) := by
    have h1 := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (tendsto_id.atTop_div_const hy)).const_mul (2 * y)
    have h2 : Tendsto (fun t : ℝ => t * (t ^ 2 + y ^ 2)⁻¹) atTop (𝓝 0) := by
      refine squeeze_zero' (g := fun t : ℝ => t⁻¹) ?_ ?_ tendsto_inv_atTop_zero
      · filter_upwards [eventually_ge_atTop 0] with t ht; positivity
      · filter_upwards [eventually_gt_atTop 0] with t ht
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ ht]
        nlinarith [sq_nonneg y]
    have h3 := h1.sub (h2.const_mul (2 * y ^ 2))
    simp only [mul_zero, sub_zero] at h3
    rw [show Real.pi * y = 2 * y * (Real.pi / 2) by ring]
    exact h3
  have h1 := integrableOn_Ioi_deriv_of_nonneg' (a := 0) (fun t _ => hd t)
    (fun t ht => mul_nonneg (le_of_lt ht) (tk_nonneg y (le_of_lt ht))) hl
  refine ⟨h1, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hd t) h1 hl]
  simp

theorem integral_posLog_tk (hy : 0 < y) (hρ : 0 < ρ) :
    IntegrableOn (fun t => posLog (t / ρ) * tk y t) (Ioi 0) ∧
      ∫ t in Ioi 0, posLog (t / ρ) * tk y t = Real.log (1 + (y / ρ) ^ 2) := by
  have hz : ∀ t ∈ Ioc 0 ρ, posLog (t / ρ) * tk y t = 0 := fun t ht => by
    rw [Real.posLog_eq_zero_iff _ |>.2, zero_mul]
    rw [abs_of_nonneg (div_nonneg ht.1.le hρ.le), div_le_one hρ]; exact ht.2
  have hp : ∀ t ∈ Ioi ρ, posLog (t / ρ) * tk y t = Real.log (t / ρ) * tk y t := fun t ht => by
    rw [Real.posLog_eq_log]
    have h0 : ρ < t := ht
    rw [abs_of_nonneg (div_nonneg (by linarith) hρ.le), le_div_iff₀ hρ]; linarith
  have hd : ∀ t ∈ Ici ρ, HasDerivAt (fun t : ℝ => -2 * y ^ 2 * (Real.log (t / ρ) * (t ^ 2 + y ^ 2)⁻¹) -
      Real.log (1 + y ^ 2 / t ^ 2)) (Real.log (t / ρ) * tk y t) t := fun t ht => by
    have ht0 : 0 < t := hρ.trans_le ht
    have h1 : HasDerivAt (fun t : ℝ => Real.log (t / ρ)) t⁻¹ t := by
      refine (((hasDerivAt_id t).div_const ρ).log (by simp only [id]; positivity)).congr_deriv ?_
      simp only [id]; field_simp
    have h2 : HasDerivAt (fun t : ℝ => 1 + y ^ 2 / t ^ 2) (-(2 * y ^ 2) / t ^ 3) t := by
      have h3 := (((hasDerivAt_pow 2 t).fun_inv (by positivity)).const_mul (y ^ 2)).const_add 1
      refine (h3.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      · push_cast; field_simp
      · change 1 + y ^ 2 / s ^ 2 = 1 + y ^ 2 * (s ^ 2)⁻¹
        rw [div_eq_mul_inv]
    refine (((h1.mul (hasDerivAt_quot hy t)).const_mul (-2 * y ^ 2)).sub
      (h2.log (by positivity))).congr_deriv ?_
    unfold tk
    have h3 : (t ^ 2 + y ^ 2) ≠ 0 := by positivity
    have h4 : 1 + y ^ 2 / t ^ 2 = (t ^ 2 + y ^ 2) / t ^ 2 := by field_simp
    rw [h4]
    field_simp; ring
  have hl : Tendsto (fun t : ℝ => -2 * y ^ 2 * (Real.log (t / ρ) * (t ^ 2 + y ^ 2)⁻¹) -
      Real.log (1 + y ^ 2 / t ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => Real.log (t / ρ) * (t ^ 2 + y ^ 2)⁻¹) atTop (𝓝 0) := by
      refine squeeze_zero' (g := fun t : ℝ => ρ⁻¹ * t⁻¹) ?_ ?_
        (by simpa using tendsto_inv_atTop_zero.const_mul ρ⁻¹)
      · filter_upwards [eventually_ge_atTop ρ] with t ht
        have : 0 ≤ Real.log (t / ρ) := Real.log_nonneg ((one_le_div hρ).2 ht)
        positivity
      · filter_upwards [eventually_ge_atTop ρ] with t ht
        have ht0 : 0 < t := hρ.trans_le ht
        have h2 : Real.log (t / ρ) ≤ t / ρ := (Real.log_le_sub_one_of_pos (by positivity)).trans
          (by linarith)
        calc _ ≤ t / ρ * (t ^ 2)⁻¹ := by gcongr; nlinarith
          _ = _ := by field_simp
    have h2 : Tendsto (fun t : ℝ => Real.log (1 + y ^ 2 / t ^ 2)) atTop (𝓝 0) := by
      have h3 : Tendsto (fun t : ℝ => 1 + y ^ 2 / t ^ 2) atTop (𝓝 (1 + 0)) :=
        (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)).const_add 1
      have h4 := h3.log (by norm_num)
      simpa using h4
    have h := (h1.const_mul (-2 * y ^ 2)).sub h2
    rwa [mul_zero, sub_zero] at h
  have h1 : IntegrableOn (fun t => Real.log (t / ρ) * tk y t) (Ioi ρ) :=
    integrableOn_Ioi_deriv_of_nonneg' hd (fun t ht => mul_nonneg (Real.log_nonneg
      ((one_le_div hρ).2 (le_of_lt ht))) (tk_nonneg y (hρ.trans ht).le)) hl
  have h2 := integral_Ioi_of_hasDerivAt_of_tendsto' hd h1 hl
  have h3 : IntegrableOn (fun t => posLog (t / ρ) * tk y t) (Ioi ρ) :=
    h1.congr_fun (fun t ht => (hp t ht).symm) measurableSet_Ioi
  have h4 : IntegrableOn (fun t => posLog (t / ρ) * tk y t) (Ioc 0 ρ) :=
    integrableOn_zero.congr_fun (fun t ht => (hz t ht).symm) measurableSet_Ioc
  rw [← Ioc_union_Ioi_eq_Ioi hρ.le]
  refine ⟨h4.union h3, ?_⟩
  rw [setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi h4 h3,
    setIntegral_congr_fun measurableSet_Ioi hp, h2,
    setIntegral_eq_zero_of_forall_eq_zero hz, div_self hρ.ne', Real.log_one, div_pow]
  ring

end RapidDecay
