module

public import RapidDecay.Riccati

/-!
# The trace inequality

`∫ V² ≤ liminf_{y → ∞} 4y² (∫ V - 2y log D(iy))` for a continuous potential tending to zero.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

variable {V : ℝ → ℝ}

theorem abs_rq_le (hV : EM V) (hc : Continuous V) {B : ℝ} (hB : ∀ x, |V x| ≤ B) {y : ℝ}
    (hy : 1 ≤ y) (x : ℝ) :
    |2 * y * rq V y x| ≤ B * (1 + (∫ t, |V t|) * Real.exp (∫ t, |V t|)) := by
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  rw [rq_eq hV hc hB hy, abs_neg, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((integrableOn_exp_neg_Ioi 0).mul_const
    (B * (1 + (∫ t, |V t|) * Real.exp (∫ t, |V t|)))) (Eventually.of_forall fun s => ?_)).trans ?_
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    gcongr
    · exact hB _
    · exact abs_ra_le hV hy _
  · rw [integral_mul_const, integral_exp_neg_Ioi]; simp

/-- `a₊(x, iy) → D(iy)` as `x → -∞`. -/
theorem tendsto_ra_atBot (hV : EM V) (hc : Continuous V) (h0 : Tendsto V atBot (𝓝 0)) {B : ℝ}
    (hB : ∀ x, |V x| ≤ B) {y : ℝ} (hy : 1 ≤ y) :
    Tendsto (ra V y) atBot (𝓝 (-(wJ (cpx V) (y * I)).re / (2 * y))) := by
  have hr := em_refl hV.ofReal
  set A : ℝ → ℂ := fun x => jostA (refl (cpx V)) (y * I) (-x)
  set J : ℝ → ℂ := fun x => jostJ (refl (cpx V)) (y * I) (-x)
  have a1 : Tendsto A atBot (𝓝 1) := (tendsto_jostA hr _).comp tendsto_neg_atBot_atTop
  have a2 : Tendsto J atBot (𝓝 0) := (tendsto_jostJ hr _).comp tendsto_neg_atBot_atTop
  have q1 : Tendsto (fun x => (rq V y x : ℂ)) atBot (𝓝 0) := by
    have := (continuous_ofReal.tendsto 0).comp (tendsto_rq_atBot hV hc h0 hB hy)
    rw [ofReal_zero] at this; exact this
  have e : ∀ x, wJ (cpx V) (y * I) = (ra V y x : ℂ) * (-(2 * y) - J x) + A x * rq V y x := by
    intro x
    rw [wJ, (sol_fM hV.ofReal (y * I)).wr_const (sol_fP hV.ofReal (y * I)) 0 x]
    have h1 : cexp (I * (y * I) * (-x : ℝ)) * cexp (I * (y * I) * x) = 1 := by
      rw [← Complex.exp_add]; push_cast; ring_nf; simp
    simp only [wr, fM, fM', fP, fP', rq, ofReal_sub, ofReal_mul, rj_coe, ra_coe, A, J]
    push_cast at h1 ⊢
    linear_combination (jostA (refl (cpx V)) (y * I) (-x) * (I * (y * I) - I * (y * I) *
      (jostA (cpx V) (y * I) x - 1) - jostJ (cpx V) (y * I) x) +
      (I * (y * I) - I * (y * I) * (jostA (refl (cpx V)) (y * I) (-x) - 1) -
      jostJ (refl (cpx V)) (y * I) (-x)) * jostA (cpx V) (y * I) x) * h1 +
      (2 * y * jostA (cpx V) (y * I) x + 2 * y * jostA (refl (cpx V)) (y * I) (-x) *
        (1 - jostA (cpx V) (y * I) x)) * I_sq
  have t : Tendsto (fun x => (wJ (cpx V) (y * I) - A x * rq V y x) / (-(2 * y) - J x)) atBot
      (𝓝 ((wJ (cpx V) (y * I) - 1 * 0) / (-(2 * y) - 0))) := by
    refine ((a1.mul q1).const_sub _).div (a2.const_sub _) ?_
    have : (y : ℂ) ≠ 0 := by exact_mod_cast (by linarith : y ≠ 0)
    simpa using this
  have hn : ∀ᶠ x in atBot, (-(2 * y) - J x) ≠ 0 := by
    refine (a2.const_sub (-(2 * y : ℂ))).eventually_ne ?_
    have : (y : ℂ) ≠ 0 := by exact_mod_cast (by linarith : y ≠ 0)
    simpa using this
  have t2 : Tendsto (fun x => (ra V y x : ℂ)) atBot (𝓝 (wJ (cpx V) (y * I) / (-(2 * y)))) := by
    rw [mul_zero, sub_zero, sub_zero] at t
    refine t.congr' ?_
    filter_upwards [hn] with x hx
    rw [div_eq_iff hx, e x]; ring
  have t3 := (continuous_re.tendsto _).comp t2
  have e3 : (wJ (cpx V) (y * I) / (-(2 * y))).re = -(wJ (cpx V) (y * I)).re / (2 * y) := by
    rw [show -(2 * (y : ℂ)) = ((-(2 * y) : ℝ) : ℂ) by push_cast; ring, div_ofReal_re, div_neg,
      neg_div]
  rw [e3] at t3
  exact t3.congr fun x => ofReal_re _

/-- The trace inequality. -/
theorem trace_le (hV : EM V) (hc : Continuous V) (h0 : Tendsto V atBot (𝓝 0)) {B : ℝ}
    (hB : ∀ x, |V x| ≤ B) {T : ℝ}
    (h : ∀ᶠ y : ℝ in atTop, 4 * y ^ 2 * ((∫ x, V x) -
      2 * y * Real.log (-(wJ (cpx V) (y * I)).re / (2 * y))) ≤ T) :
    Integrable (fun x => V x ^ 2) ∧ ∫ x, V x ^ 2 ≤ T := by
  set N := (∫ t, |V t|) * Real.exp (∫ t, |V t|)
  have N0 : 0 ≤ N := mul_nonneg (integral_nonneg fun _ => abs_nonneg _) (Real.exp_pos _).le
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have rac : ∀ y, Continuous (ra V y) := fun y =>
    continuous_iff_continuousAt.2 fun x => (hasDerivAt_ra hV y x).continuousAt
  have rqc : ∀ y, Continuous (rq V y) := fun y =>
    continuous_iff_continuousAt.2 fun x => (hasDerivAt_rq hV hc y x).continuousAt
  have half : ∀ y, max 1 (2 * N) ≤ y → ∀ x, 1 / 2 ≤ ra V y x := fun y hy x => by
    have h1 : 1 ≤ y := (le_max_left _ _).trans hy
    have h2 : 2 * N ≤ y := (le_max_right _ _).trans hy
    have h3 := (abs_le.1 (abs_ra_sub_le hV h1 x)).1
    have h4 : N / y ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have key : ∀ R : ℝ, 0 ≤ R → ∫ x in (-R)..R, V x ^ 2 ≤ T := fun R hR => by
    have t1 : Tendsto (fun y : ℝ => ∫ x in (-R)..R, (2 * y * rq V y x / ra V y x) ^ 2) atTop
        (𝓝 (∫ x in (-R)..R, V x ^ 2)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ => (2 * (B * (1 + N))) ^ 2) ?_ ?_ intervalIntegrable_const ?_
      · filter_upwards [eventually_ge_atTop (max 1 (2 * N))] with y hy
        exact (((continuous_const.mul (rqc y)).div (rac y) fun x => by
          have := half y hy x; positivity).pow 2).aestronglyMeasurable
      · filter_upwards [eventually_ge_atTop (max 1 (2 * N))] with y hy
        refine Eventually.of_forall fun x _ => ?_
        have h1 := half y hy x
        have h2 := abs_rq_le hV hc hB ((le_max_left _ _).trans hy) x
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, abs_div, abs_of_pos (by linarith : 0 < ra V y x)]
        gcongr
        rw [div_le_iff₀ (by linarith)]
        have : 0 ≤ B * (1 + N) := by positivity
        nlinarith
      · refine Eventually.of_forall fun x _ => ?_
        have h1 : Tendsto (fun y => ra V y x) atTop (𝓝 1) := by
          rw [tendsto_iff_norm_sub_tendsto_zero]
          exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
            ((eventually_ge_atTop 1).mono fun y hy => abs_ra_sub_le hV hy _)
            (tendsto_const_nhds.div_atTop tendsto_id)
        have := ((tendsto_rq_y hV hc hB x).div h1 one_ne_zero).pow 2
        simpa using this
    refine le_of_tendsto t1 ?_
    filter_upwards [h, eventually_ge_atTop (max 1 (2 * N))] with y hy hy1
    have h1 : 1 ≤ y := (le_max_left _ _).trans hy1
    have hD := tendsto_ra_atBot hV hc h0 hB h1
    have a1 : Tendsto (ra V y) atTop (𝓝 1) := by
      have := (continuous_re.tendsto _).comp (tendsto_jostA hV.ofReal (y * I))
      rw [one_re] at this; exact this
    have := riccati_le hV.integrable hc (hasDerivAt_ra hV y) (hasDerivAt_rq hV hc y)
      (fun x => by have := half y hy1 x; linarith) (tendsto_rq_atTop hV y)
      (tendsto_rq_atBot hV hc h0 hB h1) a1 hD
      (lt_of_lt_of_le one_half_pos (ge_of_tendsto' hD (half y hy1))) R
    refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_left this
      (by positivity : 0 ≤ 4 * y ^ 2)) hy)
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext x; ring
  have i : Integrable fun x => V x ^ 2 := by
    refine integrable_of_intervalIntegral_norm_bounded T (a := fun n : ℕ => -(n : ℝ))
      (b := fun n : ℕ => (n : ℝ)) (l := atTop) (fun n => (hc.pow 2).integrableOn_Ioc)
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
      (Eventually.of_forall fun n => ?_)
    refine le_trans (le_of_eq ?_) (key n n.cast_nonneg)
    congr 1; ext x; rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine ⟨i, le_of_tendsto (intervalIntegral_tendsto_integral i tendsto_neg_atTop_atBot tendsto_id)
    ((eventually_ge_atTop 0).mono key)⟩

end RapidDecay
