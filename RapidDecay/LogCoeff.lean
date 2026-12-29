module

public import RapidDecay.LogTermwise
public import RapidDecay.Transmission

/-!
# The Taylor coefficients of `g`

Off its zeros `𝒰(k) = 4k² e^{g(k)}`. The function `lamU = g'` is analytic near `(0,∞)`, and its high
derivatives are given by the sums of inverse powers (formula (1.17)).
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open Filter Topology Complex Set Metric

namespace RapidDecay

variable {S : ℂ → ℕ} {q m : ℕ} {Q : Polynomial ℝ}

/-- The logarithmic derivative of `𝒰(k)/(4k²)`. -/
def lamU (S : ℂ → ℕ) (q m : ℕ) (Q : Polynomial ℝ) (k : ℂ) : ℂ := logDeriv (calU S q m Q) k - 2 / k

theorem calU_ne_zero (h : GenSum 2 q S) (hS : ∀ z, S z ≠ 0 → z.im ≠ 0) (hm : m ≤ 1)
    (Q : Polynomial ℝ) {x : ℝ} (hx : 0 < x) : calU S q m Q x ≠ 0 := by
  rw [← norm_pos_iff, ← exp_logPot h hS hm Q hx]; positivity

theorem genProd_ne_zero (h : GenSum 2 q S) (hS : ∀ z, S z ≠ 0 → z.im ≠ 0) {x : ℝ} (hx : 0 < x) :
    genProd 2 q S x ≠ 0 := fun h0 => by
  refine calU_ne_zero h hS (m := 0) (by norm_num) 0 hx ?_
  rw [calU_eq, h0, mul_zero]

/-- `Q(k²)` as a polynomial. -/
def polySq (Q : Polynomial ℝ) : Polynomial ℂ := (Q.map (algebraMap ℝ ℂ)).comp (Polynomial.X ^ 2)

theorem polySq_eval (Q : Polynomial ℝ) (k : ℂ) : (polySq Q).eval k = Polynomial.aeval (k ^ 2) Q := by
  rw [polySq, Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_map_algebraMap]

theorem polySq_natDegree (hQ : Q.natDegree ≤ q) : (polySq Q).natDegree ≤ 2 * q := by
  refine (Polynomial.natDegree_comp_le).trans ?_
  have := Polynomial.natDegree_map_le (f := algebraMap ℝ ℂ) (p := Q)
  rw [Polynomial.natDegree_X_pow]
  omega

theorem lamU_eq (h : GenSum 2 q S) {k : ℂ} (hk : k ≠ 0) (hG : genProd 2 q S k ≠ 0) :
    lamU S q m Q k = (2 * m - 2) * (1 * k - 0)⁻¹ + (polySq Q).derivative.eval k +
      logDeriv (genProd 2 q S) k := by
  have h1 : HasDerivAt (fun k : ℂ => cexp ((polySq Q).eval k))
      (cexp ((polySq Q).eval k) * (polySq Q).derivative.eval k) k := ((polySq Q).hasDerivAt k).cexp
  have h2 : HasDerivAt (fun k : ℂ => 4 * k ^ (2 * m)) (4 * ((2 * m : ℕ) * k ^ (2 * m - 1))) k :=
    (hasDerivAt_pow _ _).const_mul 4
  have e : calU S q m Q = fun k => 4 * k ^ (2 * m) * cexp ((polySq Q).eval k) * genProd 2 q S k :=
    funext fun k => by rw [calU_eq, polySq_eval]
  have h3 : HasDerivAt (fun k => 4 * k ^ (2 * m) * cexp ((polySq Q).eval k) * genProd 2 q S k) _ k :=
    (h2.mul h1).mul (h.differentiable k).hasDerivAt
  have h4 : k ^ (2 * m - 1) = if m = 0 then k ^ (2 * m - 1) else k ^ (2 * m) / k := by
    split_ifs with hm
    · rfl
    · rw [eq_div_iff hk, ← pow_succ]; congr 1; omega
  rw [lamU, e, logDeriv_apply, h3.deriv, logDeriv_apply]
  have h5 := Complex.exp_ne_zero ((polySq Q).eval k)
  have h6 := pow_ne_zero (2 * m) hk
  simp only [Pi.mul_apply]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [mul_zero, pow_zero, Nat.cast_zero, zero_mul, mul_one, zero_add, one_mul, sub_zero]
    field_simp
    ring
  · rw [ite_eq_right hm.ne'] at h4
    rw [h4]
    push_cast
    field_simp
    ring

theorem analyticAt_logDeriv {f : ℂ → ℂ} (hf : Differentiable ℂ f) {k : ℂ} (hk : f k ≠ 0) :
    AnalyticAt ℂ (logDeriv f) k :=
  (hf.deriv.analyticAt k).div (hf.analyticAt k) hk

theorem analyticAt_lamU (h : GenSum 2 q S) (hS : ∀ z, S z ≠ 0 → z.im ≠ 0) (hm : m ≤ 1)
    (Q : Polynomial ℝ) {x : ℝ} (hx : 0 < x) : AnalyticAt ℂ (lamU S q m Q) x :=
  (analyticAt_logDeriv (differentiable_calU h m Q) (calU_ne_zero h hS hm Q hx)).sub
    (analyticAt_const.div analyticAt_id (ofReal_ne_zero.2 hx.ne'))

/-- **Formula (1.17)**: the high derivatives of `g`. -/
theorem iteratedDeriv_lamU (h : GenSum 2 q S) (hS : ∀ z, S z ≠ 0 → z.im ≠ 0) (hs : IsSymmetric S)
    (hQ : Q.natDegree ≤ q) {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 2 * q ≤ n) (hn0 : 0 < n)
    (hsum : Summable fun z : ℂ => (S z : ℂ) / ((x : ℂ) - z) ^ (n + 1)) :
    iteratedDeriv n (lamU S q m Q) x = (((-1) ^ n * n.factorial * 2 *
      ((∑' z : ℂ, (S z : ℂ) / ((x : ℂ) - z) ^ (n + 1)).re - (1 - m) * (x ^ (n + 1))⁻¹) : ℝ) : ℂ) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hG := genProd_ne_zero h hS hx
  have h0 : S 0 = 0 := not_ne_iff.1 fun h1 => hS 0 h1 rfl
  have e : lamU S q m Q =ᶠ[𝓝 (x : ℂ)] fun k => (2 * m - 2) * (1 * k - 0)⁻¹ +
      (polySq Q).derivative.eval k + logDeriv (genProd 2 q S) k := by
    filter_upwards [isOpen_ne.mem_nhds hx0, h.differentiable.continuous.continuousAt.eventually_ne hG]
      with k h1 h2
    exact lamU_eq h h1 h2
  have c0 : ContDiffAt ℂ n (fun k : ℂ => (1 * k - 0)⁻¹) x :=
    ContDiffAt.inv (by fun_prop) (by simpa using hx0)
  have c1 : ContDiffAt ℂ n (fun k : ℂ => (2 * m - 2 : ℂ) * (1 * k - 0)⁻¹) x := contDiffAt_const.mul c0
  have c2 : ContDiffAt ℂ n (fun k : ℂ => (polySq Q).derivative.eval k) x := (contDiff_polyEval _).contDiffAt
  have hd : (polySq Q).derivative.natDegree < n := by
    have h1 := Polynomial.natDegree_derivative_le (polySq Q)
    have h2 := polySq_natDegree hQ
    omega
  rw [e.iteratedDeriv_eq n, iteratedDeriv_fun_add (c1.add c2)
      (analyticAt_logDeriv h.differentiable hG).contDiffAt, iteratedDeriv_fun_add c1 c2,
    iteratedDeriv_poly_zero hd, iteratedDeriv_const_mul_field, h.iteratedDeriv_real h0 hs hG hn hn0 hsum,
    iteratedDeriv_eq_iterate, iter_deriv_inv_linear_sub]
  have hzp : ((1 : ℂ) * x - 0) ^ (-1 - n : ℤ) = (((x ^ (n + 1))⁻¹ : ℝ) : ℂ) := by
    rw [one_mul, sub_zero, show (-1 - n : ℤ) = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg,
      zpow_natCast]
    push_cast; rfl
  simp only [hzp]
  push_cast; ring

end RapidDecay
