module

public import RapidDecay.Order
public import RapidDecay.ZeroType
public import RapidDecay.ResUpper
public import RapidDecay.CircleLog
public import RapidDecay.CanonicalProduct

/-!
# The quotient of two Jost functions of finite order

If the resonance sets of two potentials with Jost functions of finite order differ by finite
multisets, then the quotient of the Jost functions is a rational function.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

/-- `∏_{a ∈ A} (k - a)`. -/
def msProd (A : Multiset ℂ) (k : ℂ) : ℂ := (A.map fun a => k - a).prod

theorem msProd_eq (A : Multiset ℂ) (k : ℂ) :
    msProd A k = ∏ z ∈ A.toFinset, (k - z) ^ A.count z := Finset.prod_multiset_map_count _ _

theorem msProd_cons (a : ℂ) (A : Multiset ℂ) (k : ℂ) : msProd (a ::ₘ A) k = (k - a) * msProd A k := by
  simp [msProd]

theorem differentiable_msProd (A : Multiset ℂ) : Differentiable ℂ (msProd A) := by
  induction A using Multiset.induction_on with
  | empty => simp [show msProd 0 = fun _ => 1 from funext fun k => by simp [msProd]]
  | cons a A ih =>
    rw [show msProd (a ::ₘ A) = fun k => (k - a) * msProd A k from funext (msProd_cons a A)]
    fun_prop

theorem msProd_eq_zero {A : Multiset ℂ} {k : ℂ} : msProd A k = 0 ↔ k ∈ A := by
  simp [msProd, Multiset.prod_eq_zero_iff, sub_eq_zero]

theorem msProd_order (A : Multiset ℂ) (z : ℂ) : analyticOrderAt (msProd A) z = A.count z := by
  induction A using Multiset.induction_on with
  | empty =>
    rw [((differentiable_msProd 0).analyticAt z).analyticOrderAt_eq_zero.2 (by simp [msProd])]
    simp
  | cons a A ih =>
    have e : msProd (a ::ₘ A) = (fun k => k - a) * msProd A := funext (msProd_cons a A)
    rw [e, analyticOrderAt_mul (by fun_prop) ((differentiable_msProd A).analyticAt z), ih]
    rcases eq_or_ne z a with rfl | h
    · rw [analyticOrderAt_id_sub_const_self, Multiset.count_cons_self]; push_cast; ring
    · rw [analyticOrderAt_id_sub_const_of_ne h, Multiset.count_cons_of_ne h, zero_add]

theorem msProd_eq_mul {A : Multiset ℂ} {k : ℂ} (hk : k ≠ 0) :
    msProd A k = k ^ A.card * (A.map fun a => 1 - a / k).prod := by
  induction A using Multiset.induction_on with
  | empty => simp [msProd]
  | cons a A ih =>
    rw [msProd_cons, ih, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    generalize (A.map fun a => 1 - a / k).prod = P
    field_simp
    ring

theorem norm_msProd_le (A : Multiset ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℂ, ‖msProd A k‖ ≤ Real.exp (C * (1 + ‖k‖)) := by
  induction A using Multiset.induction_on with
  | empty => exact ⟨0, le_rfl, fun k => by simp [msProd]⟩
  | cons a A ih =>
    obtain ⟨C, hC, h⟩ := ih
    refine ⟨C + (1 + ‖a‖), by positivity, fun k => ?_⟩
    rw [msProd_cons, norm_mul, add_mul, Real.exp_add, mul_comm]
    gcongr
    · exact h k
    · refine (norm_sub_le _ _).trans ?_
      have := Real.add_one_le_exp ((1 + ‖a‖) * (1 + ‖k‖))
      nlinarith [norm_nonneg a, norm_nonneg k, mul_nonneg (norm_nonneg a) (norm_nonneg k)]

/-- `a / k → 0` along the imaginary axis. -/
theorem tendsto_prod_one_sub (A : Multiset ℂ) :
    Tendsto (fun y : ℝ => (A.map fun a => 1 - a / ((y : ℂ) * I)).prod) atTop (𝓝 1) := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a A ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    have h1 : Tendsto (fun y : ℝ => a / ((y : ℂ) * I)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have : Tendsto (fun y : ℝ => ‖a‖ / |y|) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_abs_atTop_atTop
      simpa using this
    simpa using (h1.const_sub 1).mul ih

variable {w b w' b' : ℂ → ℂ} {K K' : Finset ℝ}

/-- `w(iy) / (iy) → 2i`. -/
theorem ScatData.tendsto_div (h : ScatData w b K) :
    Tendsto (fun y : ℝ => w (y * I) / ((y : ℂ) * I)) atTop (𝓝 (2 * I)) := by
  obtain ⟨C, hC⟩ := h.asym
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun y : ℝ => C / y) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
  filter_upwards [eventually_gt_atTop 0] with y hy
  have hy0 : (y : ℂ) * I ≠ 0 := by simp [hy.ne']
  have e : w (y * I) / ((y : ℂ) * I) - 2 * I = (w (y * I) - 2 * I * (y * I)) / (y * I) := by
    field_simp
  rw [e, norm_div]
  have : ‖(y : ℂ) * I‖ = y := by simp [hy.le]
  rw [this]
  gcongr
  exact hC _ (by simp [hy.le])

theorem analyticOrderAt_pow_zero (m : ℕ) (z : ℂ) :
    analyticOrderAt (fun k : ℂ => k ^ m) z = if z = 0 then (m : ℕ∞) else 0 := by
  have e : (fun k : ℂ => k ^ m) = msProd (Multiset.replicate m 0) := by
    funext k; simp [msProd]
  rw [e, msProd_order, Multiset.count_replicate]
  rcases eq_or_ne z 0 with rfl | h
  · simp
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), Nat.cast_zero]

/-- A product `k^m w(k) ∏ (k - a)`. -/
theorem order_product (dw : Differentiable ℂ w) (m : ℕ) (A : Multiset ℂ) (z : ℂ) :
    analyticOrderAt (fun k => k ^ m * w k * msProd A k) z =
      (if z = 0 then (m : ℕ∞) else 0) + analyticOrderAt w z + A.count z := by
  rw [← msProd_order A z, ← analyticOrderAt_pow_zero m z]
  have e : (fun k => k ^ m * w k * msProd A k) = ((fun k : ℂ => k ^ m) * w) * msProd A := rfl
  rw [e, analyticOrderAt_mul (AnalyticAt.mul (by fun_prop) (dw.analyticAt z))
    ((differentiable_msProd A).analyticAt z), analyticOrderAt_mul (by fun_prop) (dw.analyticAt z)]

/-- The logarithmic derivative of `k^m w(k) ∏ (k - a)` on the imaginary axis. -/
theorem ScatData.logDeriv_product (h : ScatData w b K) (m : ℕ) (A : Multiset ℂ) :
    ∃ C R : ℝ, ∀ y : ℝ, R ≤ y → (y * I : ℂ) ^ m * w (y * I) * msProd A (y * I) ≠ 0 ∧
      ‖logDeriv (fun k => k ^ m * w k * msProd A k) (y * I)‖ ≤ C / y := by
  obtain ⟨C, R, hC0, hC⟩ := h.logDeriv_bound
  obtain ⟨R', hR', hw⟩ := h.norm_w_ge
  obtain ⟨ρ, hρ0, hρ⟩ : ∃ ρ : ℝ, 0 ≤ ρ ∧ ∀ z ∈ A.toFinset, ‖z‖ ≤ ρ :=
    ⟨∑ z ∈ A.toFinset, ‖z‖, by positivity, fun z hz =>
      Finset.single_le_sum (f := fun z : ℂ => ‖z‖) (fun _ _ => norm_nonneg _) hz⟩
  refine ⟨m + C + 2 * ∑ z ∈ A.toFinset, (A.count z : ℝ), max (max R R') (2 * ρ + 1), fun y hy => ?_⟩
  have hy1 : 1 ≤ y := by linarith [le_max_right (max R R') (2 * ρ + 1)]
  have hyR : R ≤ y := ((le_max_left _ _).trans (le_max_left _ _)).trans hy
  have hyR' : R' ≤ y := ((le_max_right _ _).trans (le_max_left _ _)).trans hy
  have hn : ‖(y : ℂ) * I‖ = y := by simp; linarith
  have h1 := hC (y * I) (by simpa using hy1) (by rw [hn]; exact hyR)
  have h2 := hw (y * I) (by simp; linarith) (by rw [hn]; exact hyR')
  rw [hn] at h1 h2
  have hk0 : (y : ℂ) * I ≠ 0 := by simp; linarith
  have hw0 : w (y * I) ≠ 0 := fun h0 => by rw [h0, norm_zero] at h2; linarith
  obtain ⟨h3, h4⟩ := logDeriv_prod_bound (fun z => A.count z) hρ0 hρ (k := y * I)
    (by rw [hn]; exact (le_max_right _ _).trans hy)
  rw [← msProd_eq] at h3
  rw [← funext (msProd_eq A), hn] at h4
  refine ⟨mul_ne_zero (mul_ne_zero (pow_ne_zero _ hk0) hw0) h3, ?_⟩
  rw [logDeriv_fun_mul (f := fun k => k ^ m * w k) _ (mul_ne_zero (pow_ne_zero _ hk0) hw0) h3
    (((differentiable_id.pow m).mul h.dw) _) (differentiable_msProd A _),
    logDeriv_fun_mul (f := fun k => k ^ m) _ (pow_ne_zero _ hk0) hw0
    (by fun_prop) (h.dw _)]
  have h5 : ‖logDeriv (fun k : ℂ => k ^ m) (y * I)‖ = m / y := by
    rw [logDeriv_fun_pow (f := fun k : ℂ => k) (by fun_prop), logDeriv_apply]
    simp [abs_of_pos (show 0 < y by linarith), div_eq_mul_inv]
  rw [add_div, add_div]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h5.le h1)) h4)

/-- If two functions with the same zeros have finite order and logarithmic derivatives that decay on
the imaginary axis, then they are proportional. -/
theorem proportional {F G : ℂ → ℂ} (dF : Differentiable ℂ F) (dG : Differentiable ℂ G)
    (h0 : ∀ z, analyticOrderAt G z ≠ ⊤) (he : ∀ z, analyticOrderAt F z = analyticOrderAt G z)
    {N : ℕ} {C : ℝ} (hC : 0 ≤ C) (gF : ∀ k, ‖F k‖ ≤ Real.exp (C * (1 + ‖k‖) ^ N))
    (gG : ∀ k, ‖G k‖ ≤ Real.exp (C * (1 + ‖k‖) ^ N))
    (lF : Tendsto (fun y : ℝ => logDeriv F (y * I)) atTop (𝓝 0))
    (lG : Tendsto (fun y : ℝ => logDeriv G (y * I)) atTop (𝓝 0))
    (nG : ∀ᶠ y : ℝ in atTop, G (y * I) ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ k, F k = c * G k := by
  obtain ⟨g, dg, hg0, hg⟩ := exists_quotient dF dG h0 he
  obtain ⟨φ, dφ, hφ⟩ := exists_entire_log dg hg0
  obtain ⟨p, -, hp⟩ := log_quotient_poly dF dG dφ h0 (fun k => by rw [hg, hφ]) hC gF gG
  have e : φ = fun k => p.eval k := funext fun k => (hp k).symm
  have h1 : Tendsto (fun y : ℝ => p.derivative.eval ((y : ℂ) * I)) atTop (𝓝 0) := by
    have h2 := lF.sub lG
    rw [sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [nG] with y hy
    have h3 : F = fun k => G k * cexp (p.eval k) := funext fun k => by rw [hg, hφ, e]
    rw [h3, logDeriv_fun_mul (f := G) (g := fun k => cexp (p.eval k)) _ hy (Complex.exp_ne_zero _)
      (dG _) (by fun_prop), logDeriv_apply (fun k => cexp (p.eval k)),
      (p.hasDerivAt _).cexp.deriv, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
    ring
  have h2 : p.derivative.degree ≤ 0 := by
    by_contra h4
    have h5 := p.derivative.tendsto_norm_atTop (not_le.1 h4) (z := fun y : ℝ => (y : ℂ) * I)
      (l := atTop) (by simpa using tendsto_abs_atTop_atTop)
    exact not_tendsto_nhds_of_tendsto_atTop h5 _ h1.norm
  rw [Polynomial.degree_le_zero_iff] at h2
  rw [h2] at h1
  simp only [Polynomial.eval_C] at h1
  have h3 : p.derivative.coeff 0 = 0 := tendsto_nhds_unique tendsto_const_nhds h1
  rw [h3, map_zero] at h2
  have h4 := Polynomial.eq_C_of_derivative_eq_zero h2
  refine ⟨cexp (p.coeff 0), Complex.exp_ne_zero _, fun k => ?_⟩
  rw [hg, hφ, ← hp k]
  conv_lhs => rw [h4, Polynomial.eval_C]
  ring

end RapidDecay
