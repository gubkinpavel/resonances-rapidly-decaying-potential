module

public import RapidDecay.CalU
public import Mathlib.Analysis.Calculus.LogDerivUniformlyOn

/-!
# Termwise differentiation of the logarithm of a canonical product

The derivatives of the logarithmic derivative of the product in (8.1) are sums of inverse powers.
-/

@[expose] public section

noncomputable section

open Filter Topology Complex Set Metric

namespace RapidDecay

variable {S : ℂ → ℕ} {q : ℕ}

/-- Termwise iterated derivatives of a normally convergent series. -/
theorem hasSum_iteratedDeriv {ι : Type*} (n : ℕ) : ∀ {F : ι → ℂ → ℂ} {u : ι → ℝ} {U : Set ℂ} {x : ℂ},
    Summable u → IsOpen U → (∀ i, DifferentiableOn ℂ (F i) U) →
    (∀ i, ∀ w ∈ U, ‖F i w‖ ≤ u i) → x ∈ U →
    HasSum (fun i => iteratedDeriv n (F i) x) (iteratedDeriv n (fun w => ∑' i, F i w) x) := by
  induction n with
  | zero =>
    intro F u U x hu _ _ hb hx
    simp only [iteratedDeriv_zero]
    exact (Summable.of_norm_bounded hu fun i => hb i x hx).hasSum
  | succ n ih =>
    intro F u U x hu hU hF hb hx
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU x hx
    have hsub : ∀ w ∈ ball x (r / 2), closedBall w (r / 4) ⊆ U := fun w hw z hz => by
      refine hrU ?_
      rw [mem_ball] at hw ⊢; rw [mem_closedBall] at hz
      linarith [dist_triangle z w x]
    have h1 := ih (F := fun i => deriv (F i)) (u := fun i => u i / (r / 4)) (U := ball x (r / 2))
      (x := x) (hu.div_const _) isOpen_ball
      (fun i w hw => ((hF i).deriv hU w (hrU (ball_subset_ball (by linarith) hw))).mono
        fun z hz => hrU (ball_subset_ball (by linarith) hz))
      (fun i w hw => norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
        (((hF i).mono (hsub w hw)).diffContOnCl_ball subset_rfl)
        fun z hz => hb i z (hsub w hw (sphere_subset_closedBall hz)))
      (mem_ball_self (by linarith))
    simp only [iteratedDeriv_succ']
    have h2 : (fun w => ∑' i, deriv (F i) w) =ᶠ[𝓝 x] deriv fun w => ∑' i, F i w := by
      filter_upwards [hU.mem_nhds hx] with w hw
      exact (hasSum_deriv_of_summable_norm hu hF hU hb hw).tsum_eq
    rwa [h2.iteratedDeriv_eq n] at h1

theorem iteratedDeriv_poly (P : Polynomial ℂ) (n : ℕ) :
    iteratedDeriv n (fun k => P.eval k) = fun k => (Polynomial.derivative^[n] P).eval k := by
  induction n generalizing P with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ', show deriv (fun k => P.eval k) = fun k => P.derivative.eval k from
      funext fun k => P.deriv, ih, Function.iterate_succ_apply]

theorem iteratedDeriv_poly_zero {P : Polynomial ℂ} {n : ℕ} (h : P.natDegree < n) (k : ℂ) :
    iteratedDeriv n (fun k => P.eval k) k = 0 := by
  simp [iteratedDeriv_poly, Polynomial.iterate_derivative_eq_zero h]

theorem contDiff_polyEval (P : Polynomial ℂ) {n : ℕ∞} : ContDiff ℂ n fun k => P.eval k := by
  simpa [Polynomial.aeval_def] using P.contDiff_aeval (𝕜 := ℂ) n

/-- The logarithmic derivative of one factor. -/
def psiFac (q : ℕ) (z k : ℂ) : ℂ := logDeriv (fun k => primE q ((k / z) ^ 2)) k

theorem logDeriv_primE (q : ℕ) {v : ℂ} (hv : v ≠ 1) : logDeriv (primE q) v = -v ^ q / (1 - v) := by
  have h1 : (1 : ℂ) - v ≠ 0 := sub_ne_zero.2 hv.symm
  have h2 : HasDerivAt (fun v : ℂ => ∑ j ∈ Finset.Icc 1 q, v ^ j / j)
      (∑ j ∈ Finset.Icc 1 q, v ^ (j - 1)) v := by
    refine HasDerivAt.fun_sum fun j hj => ?_
    have hj0 : (j : ℂ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 (Finset.mem_Icc.1 hj).1)
    have := (hasDerivAt_pow j v).div_const (j : ℂ)
    rwa [mul_div_cancel_left₀ _ hj0] at this
  have h3 : HasDerivAt (primE q) (-1 * cexp (∑ j ∈ Finset.Icc 1 q, v ^ j / j) +
      (1 - v) * (cexp (∑ j ∈ Finset.Icc 1 q, v ^ j / j) * ∑ j ∈ Finset.Icc 1 q, v ^ (j - 1))) v :=
    ((hasDerivAt_id v).const_sub 1).mul h2.cexp
  have h4 : ∑ j ∈ Finset.Icc 1 q, v ^ (j - 1) = ∑ j ∈ Finset.range q, v ^ j := by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_eq_sum_range, ← Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_Ico_eq_sum_range]
    simp
  have h5 := mul_neg_geom_sum v q
  rw [logDeriv_apply, h3.deriv, h4, primE]
  have h6 := Complex.exp_ne_zero (∑ j ∈ Finset.Icc 1 q, v ^ j / j)
  field_simp
  linear_combination h5

theorem psiFac_eq (q : ℕ) {z k : ℂ} (h : (k / z) ^ 2 ≠ 1) :
    psiFac q z k = -((k / z) ^ 2) ^ q / (1 - (k / z) ^ 2) * (2 * k / z ^ 2) := by
  have h1 : HasDerivAt (fun k : ℂ => (k / z) ^ 2) (2 * k / z ^ 2) k := by
    have := ((hasDerivAt_id k).div_const z).pow 2
    refine this.congr_deriv ?_
    simp; ring
  have h2 := logDeriv_comp (f := primE q) (g := fun k : ℂ => (k / z) ^ 2) (x := k)
    (differentiable_primE q _) h1.differentiableAt
  rw [h1.deriv, logDeriv_primE q h] at h2
  exact h2

/-- The bound for the points far from `k`. -/
theorem norm_psiFac_le (q : ℕ) {z k : ℂ} {R : ℝ} (hR : 1 ≤ R) (hk : ‖k‖ ≤ R) (hz : 2 * R ≤ ‖z‖) :
    ‖psiFac q z k‖ ≤ 4 * R ^ (2 * q + 1) * (‖z‖ ^ (2 * (q + 1)))⁻¹ := by
  have hz0 : 0 < ‖z‖ := by linarith
  have h1 : ‖k / z‖ ≤ R / ‖z‖ := by rw [norm_div]; gcongr
  have h2 : ‖(k / z) ^ 2‖ ≤ 1 / 2 := by
    rw [norm_pow]
    have : ‖k / z‖ ≤ 1 / 2 := h1.trans (by rw [div_le_iff₀ hz0]; linarith)
    calc _ ≤ (1 / 2 : ℝ) ^ 2 := by gcongr
      _ ≤ _ := by norm_num
  have h3 : 1 / 2 ≤ ‖1 - (k / z) ^ 2‖ := by
    have := norm_sub_norm_le (1 : ℂ) ((k / z) ^ 2)
    rw [norm_one] at this; linarith
  rw [psiFac_eq q fun h => by rw [h, norm_one] at h2; norm_num at h2]
  have e1 : ‖2 * k / z ^ 2‖ = 2 * ‖k‖ / ‖z‖ ^ 2 := by
    rw [norm_div, norm_mul, norm_pow, norm_ofNat]
  rw [norm_mul, norm_div, norm_neg, e1, norm_pow, norm_pow, norm_div]
  calc _ ≤ ((R / ‖z‖) ^ 2) ^ q / (1 / 2) * (2 * R / ‖z‖ ^ 2) := by gcongr
    _ = _ := by rw [div_pow, div_pow, ← pow_mul, ← pow_mul]; field_simp; ring

/-- The partial fractions. -/
theorem psiFac_partial (q : ℕ) {z k : ℂ} (hz : z ≠ 0) (h1 : k ≠ z) (h2 : k ≠ -z) :
    psiFac q z k = (1 * k - z)⁻¹ + (1 * k + z)⁻¹ +
      (∑ j ∈ Finset.range q, Polynomial.C (2 * (z ^ (2 * j + 2))⁻¹) * Polynomial.X ^ (2 * j + 1)).eval k := by
  have h3 : (k / z) ^ 2 ≠ 1 := by
    rw [div_pow, Ne, div_eq_one_iff_eq (pow_ne_zero 2 hz), sq_eq_sq_iff_eq_or_eq_neg]
    tauto
  have a1 := sub_ne_zero.2 h1
  have a2 : k + z ≠ 0 := fun h => h2 (eq_neg_of_add_eq_zero_left h)
  have a3 := sub_ne_zero.2 h3.symm
  rw [psiFac_eq q h3, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, one_mul]
  have e : ∑ j ∈ Finset.range q, 2 * (z ^ (2 * j + 2))⁻¹ * k ^ (2 * j + 1) =
      2 * k / z ^ 2 * ∑ j ∈ Finset.range q, ((k / z) ^ 2) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [div_pow, div_pow, ← pow_mul, ← pow_mul]
    field_simp
    ring
  have h5 := mul_neg_geom_sum ((k / z) ^ 2) q
  set G := ∑ j ∈ Finset.range q, ((k / z) ^ 2) ^ j
  have e2 : G = (1 - ((k / z) ^ 2) ^ q) / (1 - (k / z) ^ 2) := by
    rw [eq_div_iff a3, ← h5]; ring
  rw [e, e2]
  have e3 : (k - z)⁻¹ + (k + z)⁻¹ = -(2 * k / z ^ 2) / (1 - (k / z) ^ 2) := by
    have : (1 : ℂ) - (k / z) ^ 2 = -((k - z) * (k + z)) / z ^ 2 := by field_simp; ring
    rw [this]; field_simp; ring
  rw [e3]
  ring

theorem natDegree_partial_lt (q : ℕ) (z : ℂ) {n : ℕ} (hn : 2 * q ≤ n) (hn0 : 0 < n) :
    (∑ j ∈ Finset.range q, Polynomial.C (2 * (z ^ (2 * j + 2))⁻¹) *
      Polynomial.X ^ (2 * j + 1) : Polynomial ℂ).natDegree < n := by
  refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le (n := n - 1) _ _ fun j hj => ?_)
    (by omega)
  have := Finset.mem_range.1 hj
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

/-- The high derivatives of one term. -/
theorem iteratedDeriv_psiFac {n : ℕ} (hn : 2 * q ≤ n) (hn0 : 0 < n) {z x : ℂ} (hz : z ≠ 0) (h1 : x ≠ z)
    (h2 : x ≠ -z) : iteratedDeriv n (psiFac q z) x =
      (-1) ^ n * n.factorial * (((x - z) ^ (n + 1))⁻¹ + ((x + z) ^ (n + 1))⁻¹) := by
  have a1 : x - z ≠ 0 := sub_ne_zero.2 h1
  have a2 : x + z ≠ 0 := fun h => h2 (eq_neg_of_add_eq_zero_left h)
  have e : psiFac q z =ᶠ[𝓝 x] fun k => (1 * k - z)⁻¹ + (1 * k + z)⁻¹ +
      (∑ j ∈ Finset.range q, Polynomial.C (2 * (z ^ (2 * j + 2))⁻¹) *
        Polynomial.X ^ (2 * j + 1)).eval k := by
    filter_upwards [isOpen_ne.mem_nhds h1, isOpen_ne.mem_nhds h2] with k hk1 hk2
    exact psiFac_partial q hz hk1 hk2
  have c1 : ContDiffAt ℂ n (fun k : ℂ => (1 * k - z)⁻¹) x :=
    ContDiffAt.inv (by fun_prop) (by rwa [one_mul])
  have c2 : ContDiffAt ℂ n (fun k : ℂ => (1 * k + z)⁻¹) x :=
    ContDiffAt.inv (by fun_prop) (by rwa [one_mul])
  have hzp : ∀ a : ℂ, a ^ (-1 - n : ℤ) = (a ^ (n + 1))⁻¹ := fun a => by
    rw [show (-1 - n : ℤ) = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
  rw [e.iteratedDeriv_eq n, iteratedDeriv_fun_add (c1.add c2) (contDiff_polyEval _).contDiffAt,
    iteratedDeriv_poly_zero (natDegree_partial_lt q z hn hn0), iteratedDeriv_fun_add c1 c2,
    iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iter_deriv_inv_linear, iter_deriv_inv_linear_sub]
  simp only [one_pow, mul_one, one_mul, add_zero, hzp]
  ring

end RapidDecay
