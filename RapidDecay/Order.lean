module

public import RapidDecay.Defs

/-!
# The order of an entire function

The order is defined through a `limsup`. Here it is related to bounds of the form
`‖F k‖ ≤ exp (C (1 + ‖k‖)^a)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set

namespace RapidDecay

/-- `‖F k‖ ≤ exp (C (1 + ‖k‖)^a)`. -/
def ExpGrowth (F : ℂ → ℂ) (a : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℂ, ‖F k‖ ≤ Real.exp (C * (1 + ‖k‖) ^ a)

theorem sphere_nonempty {r : ℝ} (hr : 0 ≤ r) : (Metric.sphere (0 : ℂ) r).Nonempty :=
  ⟨(r : ℂ), by simp [abs_of_nonneg hr]⟩

/-- The maximum modulus on the circle of radius `r`. -/
def maxMod (F : ℂ → ℂ) (r : ℝ) : ℝ := sSup ((fun z => ‖F z‖) '' Metric.sphere 0 r)

theorem norm_le_maxMod {F : ℂ → ℂ} (hF : Continuous F) (z : ℂ) : ‖F z‖ ≤ maxMod F ‖z‖ :=
  le_csSup ((isCompact_sphere 0 ‖z‖).bddAbove_image hF.norm.continuousOn) ⟨z, by simp, rfl⟩

theorem maxMod_le {F : ℂ → ℂ} {r M : ℝ} (hr : 0 ≤ r) (h : ∀ z : ℂ, ‖z‖ = r → ‖F z‖ ≤ M) :
    maxMod F r ≤ M := by
  refine csSup_le ((sphere_nonempty hr).image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact h z (by simpa using hz)

theorem maxMod_nonneg (F : ℂ → ℂ) (r : ℝ) : 0 ≤ maxMod F r := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨z, _, rfl⟩
  exact norm_nonneg _

theorem maxMod_attained {F : ℂ → ℂ} (hF : Continuous F) {r : ℝ} (hr : 0 ≤ r) :
    ∃ z : ℂ, ‖z‖ = r ∧ ‖F z‖ = maxMod F r := by
  obtain ⟨z, hz, h⟩ := (isCompact_sphere (0 : ℂ) r).exists_isMaxOn (sphere_nonempty hr)
    hF.norm.continuousOn
  have hz' : ‖z‖ = r := by simpa using hz
  refine ⟨z, hz', le_antisymm (hz' ▸ norm_le_maxMod hF z) (maxMod_le hr fun y hy => h ?_)⟩
  simpa using hy

theorem entireOrder_eq (F : ℂ → ℂ) : entireOrder F =
    limsup (fun r : ℝ => ((Real.log (Real.log (Real.exp 1 + maxMod F r)) / Real.log r : ℝ) :
      EReal)) atTop := rfl

theorem one_le_log_maxMod (F : ℂ → ℂ) (r : ℝ) : 1 ≤ Real.log (Real.exp 1 + maxMod F r) := by
  rw [Real.le_log_iff_exp_le (by have := maxMod_nonneg F r; positivity)]
  linarith [maxMod_nonneg F r]

theorem entireOrder_nonneg (F : ℂ → ℂ) : 0 ≤ entireOrder F := by
  rw [entireOrder_eq]
  refine le_limsup_of_frequently_le (Eventually.frequently ?_) (by isBoundedDefault)
  filter_upwards [eventually_ge_atTop 1] with r hr
  exact_mod_cast div_nonneg (Real.log_nonneg (one_le_log_maxMod F r)) (Real.log_nonneg hr)

/-- A function whose order is less than `a` satisfies the bound with the exponent `a`. -/
theorem expGrowth_of_order {F : ℂ → ℂ} (hF : Continuous F) {a : ℝ} (h : entireOrder F < (a : ℝ)) :
    ExpGrowth F a := by
  have ha : 0 < a := by exact_mod_cast (entireOrder_nonneg F).trans_lt h
  rw [entireOrder_eq] at h
  obtain ⟨R, hR⟩ := eventually_atTop.1 ((eventually_lt_of_limsup_lt h).and
    (eventually_gt_atTop (1 : ℝ)))
  have hR1 : 1 < R := (hR R le_rfl).2
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hF.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp; linarith))
  refine ⟨1 + M, by positivity, fun k => ?_⟩
  have h1 : 1 ≤ (1 + ‖k‖) ^ a := Real.one_le_rpow (by linarith [norm_nonneg k]) ha.le
  rcases le_total ‖k‖ R with hk | hk
  · calc ‖F k‖ ≤ M := hM k (by simpa using hk)
      _ ≤ Real.exp M := by linarith [Real.add_one_le_exp M]
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  · obtain ⟨h2, h3⟩ := hR _ hk
    have h4 : Real.log (Real.log (Real.exp 1 + maxMod F ‖k‖)) / Real.log ‖k‖ < a := by
      exact_mod_cast h2
    rw [div_lt_iff₀ (Real.log_pos h3), ← Real.log_rpow (by linarith),
      Real.log_lt_log_iff (by linarith [one_le_log_maxMod F ‖k‖]) (by positivity),
      Real.log_lt_iff_lt_exp (by have := maxMod_nonneg F ‖k‖; positivity)] at h4
    calc ‖F k‖ ≤ Real.exp (‖k‖ ^ a) := by
          linarith [norm_le_maxMod hF k, Real.exp_pos 1]
      _ ≤ _ := Real.exp_le_exp.2 (by
        have : ‖k‖ ^ a ≤ (1 + ‖k‖) ^ a := Real.rpow_le_rpow (norm_nonneg k) (by linarith) ha.le
        nlinarith)

/-- The bound with the exponent `a` implies that the order is at most `a`. -/
theorem order_le_of_expGrowth {F : ℂ → ℂ} {a : ℝ} (ha : 0 ≤ a) (h : ExpGrowth F a) :
    entireOrder F ≤ (a : ℝ) := by
  obtain ⟨C, hC, h⟩ := h
  rw [entireOrder_eq]
  have h1 : Tendsto (fun r : ℝ => ((Real.log (2 + C * 2 ^ a) / Real.log r + a : ℝ) : EReal)) atTop
      (𝓝 ((a : ℝ) : EReal)) := by
    have := (Real.tendsto_log_atTop.const_div_atTop (Real.log (2 + C * 2 ^ a))).add_const a
    rw [zero_add] at this
    exact (continuous_coe_real_ereal.tendsto _).comp this
  rw [← h1.limsup_eq]
  refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [eventually_gt_atTop 1] with r hr
  have hl := Real.log_pos hr
  have h2 : 1 ≤ r ^ a := Real.one_le_rpow hr.le ha
  have h2' : 0 < (2 : ℝ) ^ a := by positivity
  have h3 : maxMod F r ≤ Real.exp (C * (2 ^ a * r ^ a)) := maxMod_le (by linarith) fun z hz => by
    refine (h z).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hC))
    rw [← Real.mul_rpow (by norm_num) (by linarith), hz]
    exact Real.rpow_le_rpow (by linarith) (by linarith) ha
  have h4 : Real.log (Real.exp 1 + maxMod F r) ≤ (2 + C * 2 ^ a) * r ^ a := by
    have h5 : 0 ≤ C * (2 ^ a * r ^ a) := by positivity
    rw [Real.log_le_iff_le_exp (by have := maxMod_nonneg F r; positivity)]
    calc Real.exp 1 + maxMod F r ≤ Real.exp (1 + C * (2 ^ a * r ^ a)) +
          Real.exp (1 + C * (2 ^ a * r ^ a)) := by
          gcongr
          · linarith
          · exact h3.trans (Real.exp_le_exp.2 (by linarith))
      _ ≤ Real.exp 1 * Real.exp (1 + C * (2 ^ a * r ^ a)) := by
          nlinarith [Real.add_one_le_exp (1 : ℝ), Real.exp_pos (1 + C * (2 ^ a * r ^ a))]
      _ = Real.exp (2 + C * (2 ^ a * r ^ a)) := by rw [← Real.exp_add]; ring_nf
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  have h6 : (Real.log (Real.log (Real.exp 1 + maxMod F r))) ≤
      Real.log (2 + C * 2 ^ a) + a * Real.log r := by
    rw [← Real.log_rpow (by linarith), ← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by linarith [one_le_log_maxMod F r]) h4
  have : Real.log (Real.log (Real.exp 1 + maxMod F r)) / Real.log r ≤
      Real.log (2 + C * 2 ^ a) / Real.log r + a := by
    rw [div_add' _ _ _ hl.ne']
    gcongr
  exact_mod_cast this

/-- Finite order, as a bound with an integer exponent. -/
theorem expGrowth_nat {F : ℂ → ℂ} (hF : Continuous F) (h : entireOrder F < ⊤) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ k : ℂ, ‖F k‖ ≤ Real.exp (C * (1 + ‖k‖) ^ N) := by
  obtain ⟨x, hx, -⟩ := EReal.lt_iff_exists_real_btwn.1 h
  obtain ⟨N, hN⟩ := exists_nat_gt x
  obtain ⟨C, hC, h1⟩ := expGrowth_of_order hF
    (hx.trans (show ((x : ℝ) : EReal) < ((N : ℝ) : ℝ) from by exact_mod_cast hN))
  exact ⟨N, C, hC, fun k => by simpa using h1 k⟩

theorem ExpGrowth.mono {F : ℂ → ℂ} {a b : ℝ} (h : ExpGrowth F a) (hab : a ≤ b) :
    ExpGrowth F b := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC, fun k => (h k).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg k]) hab) hC))⟩

end RapidDecay
