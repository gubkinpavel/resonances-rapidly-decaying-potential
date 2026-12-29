module

public import RapidDecay.Bounds

/-!
# The Riccati equation and the square norm of the potential

For `k = iy` with large `y` the function `a = a₊(·, iy)` is real and close to one. The logarithmic
derivative `u = a'/a` satisfies `u' + u² - 2yu = V`, hence `∫ u² = ∫ V - 2y log D(iy)`, and
`2yu → -V` as `y → ∞`. By Fatou's lemma `∫ V²` does not exceed the lower limit of
`4y² (∫ V - 2y log D(iy))`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

/-- The integrated Riccati equation. -/
theorem riccati_le {V a q : ℝ → ℝ} {y D : ℝ} (hV : Integrable V) (hc : Continuous V)
    (ha : ∀ x, HasDerivAt a (q x) x) (hq : ∀ x, HasDerivAt q (2 * y * q x + V x * a x) x)
    (a0 : ∀ x, 0 < a x) (qt : Tendsto q atTop (𝓝 0)) (qb : Tendsto q atBot (𝓝 0))
    (at1 : Tendsto a atTop (𝓝 1)) (ab : Tendsto a atBot (𝓝 D)) (hD : 0 < D) (R : ℝ) :
    ∫ x in (-R)..R, (q x / a x) ^ 2 ≤ (∫ x, V x) - 2 * y * Real.log D := by
  have ac : Continuous a := continuous_iff_continuousAt.2 fun x => (ha x).continuousAt
  have qc : Continuous q := continuous_iff_continuousAt.2 fun x => (hq x).continuousAt
  have uc : Continuous fun x => (q x / a x) ^ 2 := (qc.div ac fun x => (a0 x).ne').pow 2
  have h1 : ∀ r : ℝ, ∫ x in (-r)..r, (q x / a x) ^ 2 =
      (∫ x in (-r)..r, V x) - (q r / a r - q (-r) / a (-r)) +
        2 * y * (Real.log (a r) - Real.log (a (-r))) := fun r => by
    have d : ∀ x ∈ uIcc (-r) r, HasDerivAt (fun x => q x / a x - 2 * y * Real.log (a x))
        (V x - (q x / a x) ^ 2) x := fun x _ => by
      refine (((hq x).fun_div (ha x) (a0 x).ne').sub
        (((ha x).log (a0 x).ne').const_mul (2 * y))).congr_deriv ?_
      have := (a0 x).ne'
      field_simp
      ring
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt d
      ((hc.sub uc).intervalIntegrable _ _)
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (uc.intervalIntegrable _ _)] at this
    linarith
  have mono : Monotone fun r : ℝ => ∫ x in (-r)..r, (q x / a x) ^ 2 := fun r s hrs => by
    have e : ∫ x in (-s)..s, (q x / a x) ^ 2 = (∫ x in (-s)..(-r), (q x / a x) ^ 2) +
        (∫ x in (-r)..r, (q x / a x) ^ 2) + ∫ x in r..s, (q x / a x) ^ 2 := by
      rw [intervalIntegral.integral_add_adjacent_intervals (uc.intervalIntegrable _ _)
        (uc.intervalIntegrable _ _), intervalIntegral.integral_add_adjacent_intervals
        (uc.intervalIntegrable _ _) (uc.intervalIntegrable _ _)]
    have e1 : 0 ≤ ∫ x in (-s)..(-r), (q x / a x) ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun x _ => sq_nonneg _
    have e2 : 0 ≤ ∫ x in r..s, (q x / a x) ^ 2 :=
      intervalIntegral.integral_nonneg hrs fun x _ => sq_nonneg _
    simp only; linarith
  refine mono.ge_of_tendsto ?_ R
  simp only [h1]
  have l1 : Tendsto (fun r : ℝ => ∫ x in (-r)..r, V x) atTop (𝓝 (∫ x, V x)) :=
    intervalIntegral_tendsto_integral hV tendsto_neg_atTop_atBot tendsto_id
  have l2 := (qt.div at1 one_ne_zero).sub
    ((qb.comp tendsto_neg_atTop_atBot).div (ab.comp tendsto_neg_atTop_atBot) hD.ne')
  have l3 := ((at1.log one_ne_zero).sub ((ab.comp tendsto_neg_atTop_atBot).log hD.ne')).const_mul
    (2 * y)
  have := (l1.sub l2).add l3
  simp only [zero_div, sub_zero, Real.log_one, zero_sub] at this
  rw [show (∫ x, V x) - 2 * y * Real.log D = (∫ x, V x) + 2 * y * -Real.log D by ring]
  exact this

variable {V : ℝ → ℝ}

/-- `a₊(·, iy)` as a real function. -/
def ra (V : ℝ → ℝ) (y x : ℝ) : ℝ := (jostA (cpx V) (y * I) x).re

/-- The derivative of `ra`. -/
def rq (V : ℝ → ℝ) (y x : ℝ) : ℝ := 2 * y * (ra V y x - 1) - (jostJ (cpx V) (y * I) x).re

theorem conj_yI (y : ℝ) : -(starRingEnd ℂ) (y * I) = y * I := by simp

theorem ra_coe (V : ℝ → ℝ) (y x : ℝ) : (ra V y x : ℂ) = jostA (cpx V) (y * I) x := by
  have := jostA_conj V (y * I) x
  rw [conj_yI] at this
  exact conj_eq_iff_re.1 this.symm

theorem rj_coe (V : ℝ → ℝ) (y x : ℝ) :
    ((jostJ (cpx V) (y * I) x).re : ℂ) = jostJ (cpx V) (y * I) x := by
  have := jostJ_conj V (y * I) x
  rw [conj_yI] at this
  exact conj_eq_iff_re.1 this.symm

theorem hasDerivAt_of_ofReal {f : ℝ → ℝ} {f' : ℝ} {x : ℝ}
    (h : HasDerivAt (fun x => (f x : ℂ)) (f' : ℂ) x) : HasDerivAt f f' x := by
  have := (reCLM.hasFDerivAt (x := (f x : ℂ))).comp_hasDerivAt x h
  simpa [Function.comp_def] using this

theorem hasDerivAt_ra (hV : EM V) (y x : ℝ) :
    HasDerivAt (ra V y) (rq V y x) x := by
  refine hasDerivAt_of_ofReal ?_
  simp only [ra_coe, rq, ofReal_sub, ofReal_mul, rj_coe]
  have := (isPrim_jostA hV.ofReal (y * I)).hasDerivAt (by
    have h1 := continuous_jostA hV.ofReal (y * I)
    have h2 := (isPrim_jostJ hV.ofReal (y * I)).continuous
    fun_prop) x
  refine this.congr_deriv ?_
  push_cast
  linear_combination (-2 * y * (jostA (cpx V) (y * I) x - 1)) * I_sq

theorem hasDerivAt_rq (hV : EM V) (hc : Continuous V) (y x : ℝ) :
    HasDerivAt (rq V y) (2 * y * rq V y x + V x * ra V y x) x := by
  have hq : Continuous (cpx V) := continuous_ofReal.comp hc
  have h3 : HasDerivAt (fun x => (jostJ (cpx V) (y * I) x).re) (-(V x * ra V y x)) x := by
    refine hasDerivAt_of_ofReal ?_
    simp only [rj_coe, ofReal_neg, ofReal_mul, ra_coe]
    exact (isPrim_jostJ hV.ofReal (y * I)).hasDerivAt
      (hq.mul (continuous_jostA hV.ofReal _)).neg x
  exact ((((hasDerivAt_ra hV y x).sub_const 1).const_mul (2 * y)).sub h3).congr_deriv (by ring)

/-- `|a - 1| ≤ N/y`. -/
theorem abs_ra_sub_le (hV : EM V) {y : ℝ} (hy : 1 ≤ y) (x : ℝ) :
    |ra V y x - 1| ≤ (∫ t, |V t|) * Real.exp (∫ t, |V t|) / y := by
  have h0 : 0 < y := by linarith
  have hk : ((y : ℂ) * I) ≠ 0 := by simp [h0.ne']
  have hn : ‖(y : ℂ) * I‖ = y := by simp [abs_of_pos h0]
  have h1 := norm_jostA_sub_one_le hV.ofReal (K := ‖(y : ℂ) * I‖⁻¹) (c := 0) (fun s hs =>
    norm_kap_le_inv hk le_rfl (by simp [h0.le]) hs) x
  have h2 := wtail_zero_le hV.ofReal x
  have h3 := wtail_nonneg (cpx V) 0 x
  have e : ∫ t, ‖(V t : ℂ)‖ = ∫ t, |V t| := by simp
  rw [e] at h2
  have h4 : ((ra V y x - 1 : ℝ) : ℂ) = jostA (cpx V) (y * I) x - 1 := by
    rw [ofReal_sub, ra_coe, ofReal_one]
  rw [← Real.norm_eq_abs, ← norm_real, h4]
  refine h1.trans ?_
  rw [hn, neg_zero, zero_mul, Real.exp_zero, mul_one]
  have h5 : y⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hy
  calc _ ≤ y⁻¹ * (∫ t, |V t|) * Real.exp (1 * ∫ t, |V t|) := by gcongr
    _ = _ := by rw [one_mul]; field_simp

theorem tendsto_rq_atTop (hV : EM V) (y : ℝ) : Tendsto (rq V y) atTop (𝓝 0) := by
  have h1 := (continuous_re.tendsto _).comp (tendsto_jostA hV.ofReal (y * I))
  have h2 := (continuous_re.tendsto _).comp (tendsto_jostJ hV.ofReal (y * I))
  have := ((h1.sub_const 1).const_mul (2 * y)).sub h2
  simp only [one_re, zero_re, sub_self, mul_zero] at this
  exact this

/-- `2y a'(x) = -∫_0^∞ e^{-s} V a (x + s/(2y)) ds`. -/
theorem rq_eq (hV : EM V) (hc : Continuous V) {B : ℝ} (hB : ∀ x, |V x| ≤ B) {y : ℝ} (hy : 1 ≤ y)
    (x : ℝ) : 2 * y * rq V y x =
      -∫ s in Ioi (0 : ℝ), Real.exp (-s) * (V (x + s / (2 * y)) * ra V y (x + s / (2 * y))) := by
  have h0 : 0 < 2 * y := by linarith
  set N := (∫ t, |V t|) * Real.exp (∫ t, |V t|)
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have N0 : 0 ≤ N := mul_nonneg (integral_nonneg fun _ => abs_nonneg _) (Real.exp_pos _).le
  have rac : Continuous (ra V y) :=
    continuous_iff_continuousAt.2 fun x => (hasDerivAt_ra hV y x).continuousAt
  have rb : ∀ x, |ra V y x| ≤ 1 + N := fun x => by
    have h1 := (abs_ra_sub_le hV hy x).trans (div_le_self N0 hy)
    have h2 := abs_add_le (ra V y x - 1) 1
    rw [sub_add_cancel, abs_one] at h2; linarith
  have hd : ∀ s ∈ Ici (0 : ℝ), HasDerivAt
      (fun s => Real.exp (-s) * (2 * y * rq V y (x + s / (2 * y))))
      (Real.exp (-s) * (V (x + s / (2 * y)) * ra V y (x + s / (2 * y)))) s := fun s _ => by
    have d1 : HasDerivAt (fun s => x + s / (2 * y)) (1 / (2 * y)) s :=
      ((hasDerivAt_id s).div_const _).const_add x
    have d2 := (hasDerivAt_rq hV hc y (x + s / (2 * y))).comp s d1
    have d3 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-s)) s := by
      simpa using (hasDerivAt_neg s).exp
    refine (d3.mul (d2.const_mul (2 * y))).congr_deriv ?_
    simp only [Function.comp_apply]
    field_simp; ring
  have i1 : IntegrableOn (fun s : ℝ => Real.exp (-s) *
      (V (x + s / (2 * y)) * ra V y (x + s / (2 * y)))) (Ioi 0) := by
    refine ((integrableOn_exp_neg_Ioi 0).mul_const (B * (1 + N))).mono' (by fun_prop)
      (Eventually.of_forall fun s => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    gcongr
    · exact hB _
    · exact rb _
  have t1 : Tendsto (fun s : ℝ => x + s / (2 * y)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_id.atTop_div_const h0)
  have t2 : Tendsto (fun s : ℝ => Real.exp (-s) * (2 * y * rq V y (x + s / (2 * y)))) atTop
      (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).mul
      (((tendsto_rq_atTop hV y).comp t1).const_mul (2 * y))
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd i1 t2]
  simp

/-- Bounds and limits of `a'` for a potential tending to zero. -/
theorem abs_ra_le (hV : EM V) {y : ℝ} (hy : 1 ≤ y) (x : ℝ) :
    |ra V y x| ≤ 1 + (∫ t, |V t|) * Real.exp (∫ t, |V t|) := by
  have N0 : 0 ≤ (∫ t, |V t|) * Real.exp (∫ t, |V t|) :=
    mul_nonneg (integral_nonneg fun _ => abs_nonneg _) (Real.exp_pos _).le
  have h1 := (abs_ra_sub_le hV hy x).trans (div_le_self N0 hy)
  have h2 := abs_add_le (ra V y x - 1) 1
  rw [sub_add_cancel, abs_one] at h2; linarith

theorem rq_dct (hV : EM V) (hc : Continuous V) {B : ℝ} (hB : ∀ x, |V x| ≤ B) {ι : Type*}
    {l : Filter ι} [l.IsCountablyGenerated] {y x : ι → ℝ} (hy : ∀ᶠ i in l, 1 ≤ y i) {c : ℝ}
    (h : ∀ s : ℝ, 0 < s → Tendsto (fun i => V (x i + s / (2 * y i)) *
      ra V (y i) (x i + s / (2 * y i))) l (𝓝 c)) :
    Tendsto (fun i => 2 * y i * rq V (y i) (x i)) l (𝓝 (-c)) := by
  set N := (∫ t, |V t|) * Real.exp (∫ t, |V t|)
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have e : -c = -∫ s in Ioi (0 : ℝ), Real.exp (-s) * c := by
    rw [integral_mul_const, integral_exp_neg_Ioi_zero, one_mul]
  rw [e]
  have : Tendsto (fun i => ∫ s in Ioi (0 : ℝ), Real.exp (-s) *
      (V (x i + s / (2 * y i)) * ra V (y i) (x i + s / (2 * y i)))) l
      (𝓝 (∫ s in Ioi (0 : ℝ), Real.exp (-s) * c)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s => Real.exp (-s) * (B * (1 + N))) ?_ ?_
      ((integrableOn_exp_neg_Ioi 0).mul_const (B * (1 + N))) ?_
    · refine Eventually.of_forall fun i => Continuous.aestronglyMeasurable ?_
      have rac : Continuous (ra V (y i)) :=
        continuous_iff_continuousAt.2 fun x => (hasDerivAt_ra hV (y i) x).continuousAt
      fun_prop
    · filter_upwards [hy] with i hi
      refine Eventually.of_forall fun s => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      gcongr
      · exact hB _
      · exact abs_ra_le hV hi _
    · exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs =>
        (h s hs).const_mul _)
  refine this.neg.congr' ?_
  filter_upwards [hy] with i hi
  rw [rq_eq hV hc hB hi]
where
  integral_exp_neg_Ioi_zero : ∫ s in Ioi (0 : ℝ), Real.exp (-s) = 1 := by
    rw [integral_exp_neg_Ioi]; simp

/-- `a' → 0` at `-∞`. -/
theorem tendsto_rq_atBot (hV : EM V) (hc : Continuous V) (h0 : Tendsto V atBot (𝓝 0)) {B : ℝ}
    (hB : ∀ x, |V x| ≤ B) {y : ℝ} (hy : 1 ≤ y) : Tendsto (rq V y) atBot (𝓝 0) := by
  have h := rq_dct hV hc hB (l := atBot) (y := fun _ => y) (x := fun x => x) (c := 0)
    (Eventually.of_forall fun _ => hy) fun s _ => by
      have t1 : Tendsto (fun x : ℝ => x + s / (2 * y)) atBot atBot :=
        tendsto_atBot_add_const_right _ _ tendsto_id
      have t2 := (h0.comp t1).abs.mul_const (1 + (∫ t, |V t|) * Real.exp (∫ t, |V t|))
      rw [abs_zero, zero_mul] at t2
      refine squeeze_zero_norm (fun x => ?_) t2
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (abs_ra_le hV hy _) (abs_nonneg _)
  have h2 := h.const_mul (2 * y)⁻¹
  rw [neg_zero, mul_zero] at h2
  refine h2.congr fun x => ?_
  have : 2 * y ≠ 0 := by linarith
  field_simp

/-- `2y a'(x, iy) → -V(x)` as `y → ∞`. -/
theorem tendsto_rq_y (hV : EM V) (hc : Continuous V) {B : ℝ} (hB : ∀ x, |V x| ≤ B) (x : ℝ) :
    Tendsto (fun y => 2 * y * rq V y x) atTop (𝓝 (-V x)) := by
  refine rq_dct hV hc hB (l := atTop) (y := fun y => y) (x := fun _ => x) (eventually_ge_atTop 1)
    fun s _ => ?_
  have t0 : Tendsto (fun y : ℝ => 2 * y) atTop atTop := tendsto_id.const_mul_atTop two_pos
  have t1 : Tendsto (fun y : ℝ => x + s / (2 * y)) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds.div_atTop t0).const_add x
  have t2 := (hc.tendsto x).comp t1
  have t3 : Tendsto (fun y : ℝ => ra V y (x + s / (2 * y))) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ((eventually_ge_atTop 1).mono fun y hy => abs_ra_sub_le hV hy _)
      (tendsto_const_nhds.div_atTop tendsto_id)
  simpa using t2.mul t3

end RapidDecay
