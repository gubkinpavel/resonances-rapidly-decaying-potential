module

public import RapidDecay.GenProduct
public import RapidDecay.Defs

/-!
# The function `𝒰`

The function (8.1) is expressed through the canonical product with `d = 2`. We record its symmetries,
its zeros and the formula `𝒰(x) = 4x² e^{g(x)}` for `x > 0`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open Filter Topology Complex Set

namespace RapidDecay

variable {S : ℂ → ℕ} {q m : ℕ} {Q : Polynomial ℝ}

theorem calU_eq (S : ℂ → ℕ) (q m : ℕ) (Q : Polynomial ℝ) (k : ℂ) : calU S q m Q k =
    4 * k ^ (2 * m) * cexp (Polynomial.aeval (k ^ 2) Q) * genProd 2 q S k := by
  simp only [calU, genProd, genFac, primE, div_pow]

theorem calU_neg (S : ℂ → ℕ) (q m : ℕ) (Q : Polynomial ℝ) (k : ℂ) :
    calU S q m Q (-k) = calU S q m Q k := by
  simp [calU, (even_two_mul m).neg_pow]

theorem differentiable_calU (h : GenSum 2 q S) (m : ℕ) (Q : Polynomial ℝ) :
    Differentiable ℂ (calU S q m Q) := by
  rw [show calU S q m Q = fun k => 4 * k ^ (2 * m) * cexp (Polynomial.aeval (k ^ 2) Q) *
    genProd 2 q S k from funext (calU_eq S q m Q)]
  have h1 : Differentiable ℂ fun k : ℂ => Polynomial.aeval (k ^ 2) Q :=
    Q.differentiable_aeval.comp (by fun_prop)
  exact ((differentiable_const _).mul (by fun_prop)).mul h1.cexp |>.mul h.differentiable

theorem primE_conj (p : ℕ) (v : ℂ) : primE p (conj v) = conj (primE p v) := by
  simp [primE, ← Complex.exp_conj, map_sum]

theorem genProd_conj (d p : ℕ) (S : ℂ → ℕ) (k : ℂ) :
    genProd d p S (conj k) = conj (genProd d p (fun z => S (conj z)) k) := by
  have e : conj (genProd d p (fun z => S (conj z)) k) =
      ∏' z, conj (genFac d p (fun z => S (conj z)) z k) :=
    (Function.LeftInverse.map_tprod (g := (starRingEnd ℂ)) (g' := (starRingEnd ℂ)) _
      continuous_conj continuous_conj conj_conj)
  rw [e, genProd, ← (Equiv.tprod_eq (starRingAut (R := ℂ)).toEquiv _)]
  refine tprod_congr fun z => ?_
  change genFac d p S (conj z) (conj k) = _
  simp only [genFac, map_pow, ← primE_conj, map_div₀]

theorem genProd_two_neg (p : ℕ) (S : ℂ → ℕ) (k : ℂ) :
    genProd 2 p (fun z => S (-z)) k = genProd 2 p S k := by
  rw [genProd, genProd, ← (Equiv.tprod_eq (Equiv.neg ℂ) _)]
  refine tprod_congr fun z => ?_
  simp [genFac, div_pow]

theorem genProd_two_conj (hS : IsSymmetric S) (p : ℕ) (k : ℂ) :
    genProd 2 p S (conj k) = conj (genProd 2 p S k) := by
  rw [genProd_conj]
  congr 1
  rw [← genProd_two_neg p S k]
  congr 1
  funext z
  have := hS (-z)
  simpa using this

theorem calU_conj (hS : IsSymmetric S) (q m : ℕ) (Q : Polynomial ℝ) (k : ℂ) :
    calU S q m Q (conj k) = conj (calU S q m Q k) := by
  rw [calU_eq, calU_eq, genProd_two_conj hS]
  simp only [map_mul, map_pow, ← Complex.exp_conj, map_ofNat]
  congr 3
  rw [← map_pow, Polynomial.aeval_conj]

/-- The zeros of `𝒰` outside the origin. -/
theorem calU_order (h : GenSum 2 q S) (m : ℕ) (Q : Polynomial ℝ) {k : ℂ} (hk : k ≠ 0) :
    analyticOrderAt (calU S q m Q) k = (S k + S (-k) : ℕ) := by
  have hne : k ≠ -k := fun h1 => hk (self_eq_neg.1 h1)
  have h1 : analyticOrderAt (genProd 2 q S) k = (S k + S (-k) : ℕ) := by
    rw [h.order two_ne_zero k {k, -k} (fun z hz => by
      rcases Finset.mem_insert.1 hz with rfl | hz
      · simp [hk]
      · rw [Finset.mem_singleton.1 hz, div_neg, div_self hk]; norm_num) fun z _ hz => by
      have hz0 : z ≠ 0 := by rintro rfl; simp at hz
      rw [div_pow, div_eq_one_iff_eq (pow_ne_zero 2 hz0)] at hz
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hz with h2 | h2 <;> simp [h2], Finset.sum_pair hne]
    push_cast; rfl
  have h2 : Differentiable ℂ fun k : ℂ => Polynomial.aeval (k ^ 2) Q :=
    Q.differentiable_aeval.comp (by fun_prop)
  set G : ℂ → ℂ := fun k => 4 * k ^ (2 * m) * cexp (Polynomial.aeval (k ^ 2) Q)
  have dG : Differentiable ℂ G := ((differentiable_const _).mul (by fun_prop)).mul h2.cexp
  have e : calU S q m Q = G * genProd 2 q S := funext (calU_eq S q m Q)
  rw [e, analyticOrderAt_mul (dG.analyticAt k) (h.differentiable.analyticAt k), h1,
    (dG.analyticAt k).analyticOrderAt_eq_zero.2 (by simp [G, hk]), zero_add]

/-- `|𝒰(x)| = 4x² e^{g(x)}` for `x > 0`. -/
theorem exp_logPot (h : GenSum 2 q S) (hS : ∀ z, S z ≠ 0 → z.im ≠ 0) (hm : m ≤ 1)
    (Q : Polynomial ℝ) {x : ℝ} (hx : 0 < x) :
    4 * x ^ 2 * Real.exp (logPot S q m Q x) = ‖calU S q m Q x‖ := by
  have hne : ∀ z, S z ≠ 0 → ((x : ℂ) / z) ^ 2 ≠ 1 := fun z hz h1 => by
    have hz0 : z ≠ 0 := by rintro rfl; simp at h1
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero 2 hz0)] at h1
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h2 | h2
    · exact hS z hz (by rw [← h2]; simp)
    · exact hS z hz (by rw [show z = -(x : ℂ) by rw [h2, neg_neg]]; simp)
  have hf : ∀ z, 0 < ‖genFac 2 q S z x‖ := fun z => norm_pos_iff.2 (genFac_ne_zero (hne z))
  have e1 : ∀ z, Real.log ‖genFac 2 q S z x‖ = (S z : ℝ) * (Real.log ‖1 - (x : ℂ) ^ 2 / z ^ 2‖ +
      ∑ j ∈ Finset.Icc 1 q, x ^ (2 * j) / j * ((z ^ (2 * j))⁻¹).re) := fun z => by
    by_cases hz : S z = 0
    · simp [genFac, hz]
    rw [genFac, norm_pow, Real.log_pow]
    congr 1
    have h0 : 1 - ((x : ℂ) / z) ^ 2 ≠ 0 := sub_ne_zero.2 (Ne.symm (hne z hz))
    rw [primE, norm_mul, Real.log_mul (norm_ne_zero_iff.2 h0) (norm_ne_zero_iff.2
      (Complex.exp_ne_zero _)), Complex.norm_exp, Real.log_exp, div_pow, re_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have : ((x : ℂ) ^ 2 / z ^ 2) ^ j / j = ((x ^ (2 * j) / j : ℝ) : ℂ) * (z ^ (2 * j))⁻¹ := by
      push_cast; rw [div_pow, ← pow_mul, ← pow_mul]; ring
    rw [this, re_ofReal_mul]
  have hsum : Summable fun z => Real.log ‖genFac 2 q S z x‖ := by
    refine Summable.of_norm_bounded_eventually (h.mul_left (2 * ‖(x : ℂ)‖ ^ (2 * (q + 1)))) ?_
    filter_upwards [h.tail ‖(x : ℂ)‖] with z hz
    obtain ⟨r, h1, h2, -⟩ := hz x le_rfl
    rw [h1, Complex.norm_exp, Real.log_exp]
    exact (abs_re_le_norm r).trans h2
  have e2 : Real.exp (∑' z, Real.log ‖genFac 2 q S z x‖) = ‖genProd 2 q S x‖ := by
    rw [Real.rexp_tsum_eq_tprod hf hsum, genProd, (h.multipliable (x : ℂ)).norm_tprod]
  have hx2 : x ^ (2 * m) = x ^ 2 * Real.exp (-(2 * (1 - (m : ℝ)) * Real.log x)) := by
    interval_cases m
    · have : Real.exp (-(2 * (1 - ((0 : ℕ) : ℝ)) * Real.log x)) = (x ^ 2)⁻¹ := by
        rw [Real.exp_neg, Nat.cast_zero, sub_zero, mul_one, ← Real.log_rpow hx,
          Real.exp_log (by positivity)]
        norm_num
      rw [this]; field_simp; simp
    · simp
  have hQ : ‖cexp (Polynomial.aeval ((x : ℂ) ^ 2) Q)‖ = Real.exp (Q.eval (x ^ 2)) := by
    have : Polynomial.aeval ((x : ℂ) ^ 2) Q = ((Q.eval (x ^ 2) : ℝ) : ℂ) := by
      rw [← ofReal_pow]; exact Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) (x ^ 2) Q
    rw [this, Complex.norm_exp, ofReal_re]
  rw [calU_eq, norm_mul, norm_mul, norm_mul, ← e2, hQ, norm_pow, norm_real, Real.norm_of_nonneg hx.le,
    norm_ofNat, hx2, logPot, ← tsum_congr e1, sub_eq_add_neg, Real.exp_add, Real.exp_add]
  ring

end RapidDecay
