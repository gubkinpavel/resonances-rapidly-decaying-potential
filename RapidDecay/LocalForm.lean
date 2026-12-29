module

public import RapidDecay.CalU
public import RapidDecay.PolyNorm

/-!
# The local form of the logarithm of `𝒰`

In the disc `|k - x| ≤ R` the function `log |𝒰(k)|` is the sum of the real part of a polynomial of
bounded degree, the logarithms of the distances to the zeros at distance at most `2R`, and a small
remainder. This is (8.3) in the proof of Lemma 8.1.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set Finset

namespace RapidDecay

/-- `1` for the points at distance at most `2R` from `x`. -/
def nearW (x R : ℝ) (w : ℂ) : ℝ := if ‖w - x‖ ≤ 2 * R then 1 else 0

/-- `(R / |w - x|)^p` for the points at distance more than `2R` from `x`. -/
def farW (p : ℕ) (x R : ℝ) (w : ℂ) : ℝ := if ‖w - x‖ ≤ 2 * R then 0 else (R / ‖w - x‖) ^ p

theorem nearW_nonneg (x R : ℝ) (w : ℂ) : 0 ≤ nearW x R w := by unfold nearW; split_ifs <;> norm_num

theorem farW_nonneg {R : ℝ} (hR : 0 < R) (p : ℕ) (x : ℝ) (w : ℂ) : 0 ≤ farW p x R w := by
  unfold farW; split_ifs <;> positivity

/-- One linear factor. -/
theorem local_factor {p : ℕ} (hp : 0 < p) {R : ℝ} (hR : 0 < R) (x : ℝ) {w : ℂ} (hw : w ≠ 0) :
    ∃ P : Polynomial ℂ, P.natDegree < p ∧ ∀ z : ℂ, ‖z‖ ≤ 1 → 1 - (x + R * z) / w ≠ 0 →
      |Real.log ‖1 - (x + R * z) / w‖ - (P.eval z).re -
        nearW x R w * Real.log ‖z - (w - x) / R‖| ≤ 2 * farW p x R w := by
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  by_cases h : ‖w - x‖ ≤ 2 * R
  · refine ⟨Polynomial.C (Real.log (R / ‖w‖) : ℂ), by simpa using hp, fun z hz hne => ?_⟩
    have e : 1 - (x + R * z) / w = -(R / w) * (z - (w - x) / R) := by field_simp; ring
    have h1 : z - (w - x) / R ≠ 0 := fun h0 => hne (by rw [e, h0, mul_zero])
    rw [e, norm_mul, Real.log_mul (by simp [hw, hR.ne']) (norm_ne_zero_iff.2 h1)]
    simp only [nearW, farW, h, ite_true, Polynomial.eval_C, ofReal_re, norm_neg, norm_div, norm_real,
      Real.norm_of_nonneg hR.le]
    simp
  · push Not at h
    have hwx : w - x ≠ 0 := norm_pos_iff.1 (by linarith)
    have hn : 0 < ‖w - x‖ := norm_pos_iff.2 hwx
    refine ⟨Polynomial.C (Real.log (‖w - x‖ / ‖w‖) : ℂ) -
      ∑ j ∈ Finset.Icc 1 (p - 1), Polynomial.monomial j ((R / (w - x)) ^ j / j), ?_, fun z hz hne => ?_⟩
    · refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt (by simpa using hp) ?_)
      refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le (n := p - 1) _ _ fun j hj => ?_)
        (by omega)
      exact (Polynomial.natDegree_monomial_le _).trans (Finset.mem_Icc.1 hj).2
    · set v : ℂ := R / (w - x) * z
      have e : 1 - (x + R * z) / w = (w - x) / w * (1 - v) := by simp only [v]; field_simp; ring
      have hv1 : ‖v‖ ≤ R / ‖w - x‖ := by
        simp only [v, norm_mul, norm_div, norm_real, Real.norm_of_nonneg hR.le]
        exact mul_le_of_le_one_right (by positivity) hz
      have hv : ‖v‖ ≤ 1 / 2 := hv1.trans (by rw [div_le_iff₀ hn]; linarith)
      have h1 : 1 - v ≠ 0 := fun h0 => hne (by rw [e, h0, mul_zero])
      have h2 := abs_log_norm_primE_le (p - 1) hv
      rw [primE, norm_mul, Real.log_mul (norm_ne_zero_iff.2 h1) (norm_ne_zero_iff.2
        (Complex.exp_ne_zero _)), Complex.norm_exp, Real.log_exp, Nat.sub_add_cancel hp] at h2
      rw [e, norm_mul, Real.log_mul (by simp [hw, hwx]) (norm_ne_zero_iff.2 h1), norm_div]
      simp only [nearW, farW, not_le.2 h, ite_false, Polynomial.eval_sub, Polynomial.eval_C,
        Polynomial.eval_finsetSum, Polynomial.eval_monomial, sub_re, ofReal_re, zero_mul, sub_zero]
      have e2 : ∑ j ∈ Finset.Icc 1 (p - 1), (R / (w - x)) ^ j / j * z ^ j =
          ∑ j ∈ Finset.Icc 1 (p - 1), v ^ j / j := Finset.sum_congr rfl fun j _ => by
        simp only [v, mul_pow]; ring
      rw [e2]
      calc _ = |Real.log ‖1 - v‖ + (∑ j ∈ Finset.Icc 1 (p - 1), v ^ j / j).re| := by congr 1; ring
        _ ≤ 2 * ‖v‖ ^ p := h2
        _ ≤ _ := by gcongr

/-- The functions that are equal to the real part of a polynomial of degree less than `p`. -/
theorem local_sum {ι : Type*} {p : ℕ} (hp : 0 < p) (F : Finset ι) (c : ι → ℝ) {f : ι → ℂ → ℝ}
    (h : ∀ i ∈ F, ∃ P : Polynomial ℂ, P.natDegree < p ∧ ∀ z, f i z = (P.eval z).re) :
    ∃ P : Polynomial ℂ, P.natDegree < p ∧ ∀ z, ∑ i ∈ F, c i * f i z = (P.eval z).re := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0, by simpa using hp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨P, h1, h2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨P', h3, h4⟩ := h a (Finset.mem_insert_self a s)
    refine ⟨Polynomial.C (c a : ℂ) * P' + P, ?_, fun z => ?_⟩
    · refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ h1)
      exact (Polynomial.natDegree_C_mul_le _ _).trans_lt h3
    · rw [Finset.sum_insert ha, h2, h4]
      simp

end RapidDecay
