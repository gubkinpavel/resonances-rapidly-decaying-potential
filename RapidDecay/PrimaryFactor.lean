module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Primary factors

`E_p(v) = (1 - v) exp(v + v²/2 + ... + v^p/p)`, with the bounds `|log E_p(v)| ≤ 2|v|^{p+1}` for
`|v| ≤ 1/2` and `log|E_p(v)| ≤ C |v|^a` for `p ≤ a ≤ p + 1`, `a > 0`.
-/

@[expose] public section

noncomputable section

open Complex

namespace RapidDecay

/-- The primary factor of genus `p`. -/
def primE (p : ℕ) (v : ℂ) : ℂ := (1 - v) * cexp (∑ j ∈ Finset.Icc 1 p, v ^ j / j)

theorem primE_zero (p : ℕ) : primE p 0 = 1 := by
  have : ∑ j ∈ Finset.Icc 1 p, (0 : ℂ) ^ j / j = 0 := Finset.sum_eq_zero fun j hj => by
    rw [zero_pow (by have := (Finset.mem_Icc.1 hj).1; omega), zero_div]
  simp [primE, this]

theorem primE_eq_zero {p : ℕ} {v : ℂ} : primE p v = 0 ↔ v = 1 := by
  rw [primE, mul_eq_zero, or_iff_left (Complex.exp_ne_zero _), sub_eq_zero, eq_comm]

theorem differentiable_primE (p : ℕ) : Differentiable ℂ (primE p) := by
  unfold primE; fun_prop

theorem sum_Icc_eq_logTaylor (p : ℕ) (v : ℂ) :
    ∑ j ∈ Finset.Icc 1 p, v ^ j / j = -logTaylor (p + 1) (-v) := by
  rw [logTaylor, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), Nat.cast_zero,
    div_zero, zero_add, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr (by ext j; simp) fun j _ => ?_
  rw [neg_pow v, ← mul_assoc, ← pow_add, show j + 1 + j = 2 * j + 1 by ring, pow_succ, pow_mul]
  simp; ring

/-- `E_p(v) = e^{r}` with `|r| ≤ 2|v|^{p+1}` for `|v| ≤ 1/2`. -/
theorem primE_eq_exp (p : ℕ) {v : ℂ} (hv : ‖v‖ ≤ 1 / 2) :
    ∃ r : ℂ, primE p v = cexp r ∧ ‖r‖ ≤ 2 * ‖v‖ ^ (p + 1) := by
  have h1 : ‖-v‖ < 1 := by rw [norm_neg]; linarith
  refine ⟨log (1 + -v) - logTaylor (p + 1) (-v), ?_, ?_⟩
  · have h0 : 1 + -v ≠ 0 := fun h => by
      have : v = 1 := by linear_combination -h
      rw [this, norm_one] at hv; norm_num at hv
    rw [Complex.exp_sub, Complex.exp_log h0, primE, sum_Icc_eq_logTaylor, Complex.exp_neg]
    ring
  · refine (norm_log_sub_logTaylor_le p h1).trans ?_
    rw [norm_neg] at h1 ⊢
    have h2 : (1 - ‖v‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have h3 : 0 ≤ (1 - ‖v‖)⁻¹ := inv_nonneg.2 (by linarith)
    have h4 : (1 : ℝ) ≤ p + 1 := by have : (0 : ℝ) ≤ p := p.cast_nonneg; linarith
    calc _ ≤ ‖v‖ ^ (p + 1) * (1 - ‖v‖)⁻¹ := div_le_self (by positivity) h4
      _ ≤ ‖v‖ ^ (p + 1) * 2 := by gcongr
      _ = _ := by ring

theorem norm_primE_sub_one_le (p : ℕ) {v : ℂ} (hv : ‖v‖ ≤ 1 / 2) :
    ‖primE p v - 1‖ ≤ 4 * ‖v‖ ^ (p + 1) := by
  obtain ⟨r, h1, h2⟩ := primE_eq_exp p hv
  have h3 : ‖v‖ ^ (p + 1) ≤ 1 / 2 := by
    calc ‖v‖ ^ (p + 1) ≤ ‖v‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg _) (by linarith) (by omega)
      _ ≤ _ := by simpa using hv
  rw [h1]
  have := norm_exp_sub_one_le (x := r) (by linarith)
  linarith

/-- `|log|E_p(v)|| ≤ 2|v|^{p+1}` for `|v| ≤ 1/2`. -/
theorem abs_log_norm_primE_le (p : ℕ) {v : ℂ} (hv : ‖v‖ ≤ 1 / 2) :
    |Real.log ‖primE p v‖| ≤ 2 * ‖v‖ ^ (p + 1) := by
  obtain ⟨r, h1, h2⟩ := primE_eq_exp p hv
  rw [h1, Complex.norm_exp, Real.log_exp]
  exact (abs_re_le_norm r).trans h2

/-- A global upper bound for the primary factor. -/
theorem norm_primE_le (p : ℕ) {a : ℝ} (ha : 0 < a) (h1 : p ≤ a) (h2 : a ≤ p + 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ℂ, ‖primE p v‖ ≤ Real.exp (C * ‖v‖ ^ a) := by
  set D : ℝ := 1 + 1 / a + p
  have hD : 0 ≤ D := by positivity
  refine ⟨2 + D * 2 ^ a, by positivity, fun v => ?_⟩
  have h0 := norm_nonneg v
  have hva : 0 ≤ ‖v‖ ^ a := by positivity
  rcases le_total ‖v‖ (1 / 2) with hv | hv
  · obtain ⟨r, h3, h4⟩ := primE_eq_exp p hv
    rw [h3, Complex.norm_exp]
    refine Real.exp_le_exp.2 ((re_le_norm r).trans (h4.trans ?_))
    have h5 : ‖v‖ ^ (p + 1) ≤ ‖v‖ ^ a := by
      rcases h0.eq_or_lt with h | h
      · rw [← h, zero_pow (by omega), Real.zero_rpow ha.ne']
      · rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge h (by linarith) (by push_cast; exact h2)
    have : 0 ≤ D * 2 ^ a * ‖v‖ ^ a := by positivity
    nlinarith
  · set t := 2 * ‖v‖ with ht
    have h1t : 1 ≤ t := by linarith
    have hta : 1 ≤ t ^ a := Real.one_le_rpow h1t ha.le
    have e0 : D * t ^ a ≤ (2 + D * 2 ^ a) * ‖v‖ ^ a := by
      rw [ht, Real.mul_rpow (by norm_num) h0]; nlinarith
    refine le_trans ?_ (Real.exp_le_exp.2 e0)
    have e1 : ‖1 - v‖ ≤ Real.exp (t ^ a) * Real.exp (1 / a * t ^ a) := by
      have h3 : t ≤ Real.exp (1 / a * t ^ a) := by
        rw [← Real.log_le_iff_le_exp (by linarith)]
        calc Real.log t = 1 / a * Real.log (t ^ a) := by
              rw [Real.log_rpow (by linarith)]; field_simp
          _ ≤ _ := by
              gcongr
              linarith [Real.log_le_sub_one_of_pos (show 0 < t ^ a by linarith)]
      have h4 : 2 ≤ Real.exp (t ^ a) := by linarith [Real.add_one_le_exp (t ^ a)]
      calc ‖1 - v‖ ≤ 1 + ‖v‖ := (norm_sub_le _ _).trans (by rw [norm_one])
        _ ≤ 2 * t := by linarith
        _ ≤ _ := by gcongr
    have e2 : ‖cexp (∑ j ∈ Finset.Icc 1 p, v ^ j / j)‖ ≤ Real.exp (p * t ^ a) := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.2 ((re_le_norm _).trans ((norm_sum_le _ _).trans ?_))
      calc _ ≤ ∑ j ∈ Finset.Icc 1 p, t ^ a := Finset.sum_le_sum fun j hj => by
            obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.1 hj
            rw [norm_div, norm_pow, Complex.norm_natCast]
            calc ‖v‖ ^ j / j ≤ ‖v‖ ^ j := div_le_self (by positivity) (by exact_mod_cast hj1)
              _ ≤ t ^ j := by gcongr; linarith
              _ ≤ t ^ a := by
                  rw [← Real.rpow_natCast]
                  exact Real.rpow_le_rpow_of_exponent_le h1t
                    ((Nat.cast_le.2 hj2).trans h1)
        _ = _ := by simp
    rw [primE, norm_mul]
    calc _ ≤ Real.exp (t ^ a) * Real.exp (1 / a * t ^ a) * Real.exp (p * t ^ a) := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; simp only [D]; ring

end RapidDecay
