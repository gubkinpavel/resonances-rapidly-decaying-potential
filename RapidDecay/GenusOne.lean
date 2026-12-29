module

public import RapidDecay.LogSum

/-!
# Canonical products of genus one

With `s(r) = ∑_{z ∈ S, |z| < 2r} 1/z` we have `log|Π(k)| ≤ Re(k s(|k|)) + 4 ∑_{z ∈ S} log(1+|k|²/|z|²)`.
-/

@[expose] public section

noncomputable section

open Filter Topology Complex Set
open scoped ComplexConjugate

namespace RapidDecay

variable {S : ℂ → ℕ}

/-- `s(r) = ∑_{z ∈ S, |z| < 2r} 1/z`. -/
def invSum (S : ℂ → ℕ) (r : ℝ) : ℂ := ∑' z : ℂ, if ‖z‖ < 2 * r then (S z : ℂ) / z else 0

theorem norm_primE_one_le (v : ℂ) :
    ‖primE 1 v‖ ≤ Real.exp ((if 1 / 2 < ‖v‖ then v.re else 0) + 4 * Real.log (1 + ‖v‖ ^ 2)) := by
  have h0 : 0 < 1 + ‖v‖ ^ 2 := by positivity
  split_ifs with h
  · have e : primE 1 v = (1 - v) * cexp v := by simp [primE]
    rw [e, norm_mul, Complex.norm_exp, add_comm, Real.exp_add]
    gcongr
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ← Real.log_pow, Real.exp_log (by positivity)]
    calc ‖1 - v‖ ≤ 1 + ‖v‖ := by simpa using norm_sub_le 1 v
      _ ≤ (1 + ‖v‖ ^ 2) ^ 2 := by nlinarith [sq_nonneg (‖v‖ ^ 2)]
      _ ≤ _ := pow_le_pow_right₀ (by nlinarith [sq_nonneg ‖v‖]) (by norm_num)
  · obtain ⟨r, h1, h2⟩ := primE_eq_exp 1 (not_lt.1 h)
    rw [h1, Complex.norm_exp, zero_add]
    refine Real.exp_le_exp.2 ((re_le_norm r).trans (h2.trans ?_))
    have h3 : 1 - (1 + ‖v‖ ^ 2)⁻¹ ≤ Real.log (1 + ‖v‖ ^ 2) := Real.one_sub_inv_le_log_of_pos h0
    have h4 : ‖v‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg v]
    have h5 : ‖v‖ ^ 2 / 2 ≤ 1 - (1 + ‖v‖ ^ 2)⁻¹ := by
      rw [show 1 - (1 + ‖v‖ ^ 2)⁻¹ = ‖v‖ ^ 2 / (1 + ‖v‖ ^ 2) by field_simp; ring]
      gcongr
      linarith
    norm_num at h2 ⊢
    linarith

theorem norm_tprod_le_exp {ι : Type*} {f : ι → ℂ} {c : ι → ℝ} (hf : Multipliable f)
    (h : ∀ i, ‖f i‖ ≤ Real.exp (c i)) (hc : Summable c) :
    ‖∏' i, f i‖ ≤ Real.exp (∑' i, c i) := by
  refine le_of_tendsto_of_tendsto hf.hasProd.norm (hc.hasSum.rexp) (Eventually.of_forall fun F => ?_)
  simp only [Function.comp_def]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => h i

theorem GenSum.finite_ball (h : GenSum 1 1 S) (R : ℝ) :
    {z : ℂ | z ≠ 0 ∧ ‖z‖ < R ∧ S z ≠ 0}.Finite := by
  rcases le_or_gt R 0 with hR | hR
  · refine finite_empty.subset fun z hz => ?_
    linarith [hz.2.1, norm_nonneg z]
  have h1 := h.tendsto_cofinite_zero.eventually_lt_const (show (0 : ℝ) < (R ^ 2)⁻¹ by positivity)
  refine (eventually_cofinite.1 h1).subset fun z hz => ?_
  simp only [mem_ofPred_eq, not_lt]
  have h2 : 0 < ‖z‖ := norm_pos_iff.2 hz.1
  have h3 : (1 : ℝ) ≤ S z := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hz.2.2
  calc (R ^ 2)⁻¹ ≤ 1 * (‖z‖ ^ (1 * (1 + 1)))⁻¹ := by
        rw [one_mul]
        gcongr
        exact hz.2.1.le
    _ ≤ _ := by gcongr

theorem GenSum.summable_inv (h : GenSum 1 1 S) (r : ℝ) :
    Summable fun z : ℂ => if ‖z‖ < 2 * r then (S z : ℂ) / z else 0 := by
  refine summable_of_ne_finset_zero (s := (h.finite_ball (2 * r)).toFinset) fun z hz => ?_
  rw [Finite.mem_toFinset, mem_ofPred_eq] at hz
  split_ifs with h1
  · rcases eq_or_ne z 0 with rfl | h0
    · simp
    · have : S z = 0 := by by_contra h2; exact hz ⟨h0, h1, h2⟩
      simp [this]
  · rfl

theorem norm_genProd_one_le (h : GenSum 1 1 S) {k : ℂ} (hk : k ≠ 0)
    (hs : Summable fun z : ℂ => (S z : ℝ) * Real.log (1 + (‖k‖ / ‖z‖) ^ 2)) :
    ‖genProd 1 1 S k‖ ≤ Real.exp ((k * invSum S ‖k‖).re + 4 * logSum S ‖k‖) := by
  have h1 := ((h.summable_inv ‖k‖).mul_left k)
  have h2 := (hasSum_re h1.hasSum).summable
  have e : (k * invSum S ‖k‖).re + 4 * logSum S ‖k‖ = ∑' z : ℂ,
      ((k * if ‖z‖ < 2 * ‖k‖ then (S z : ℂ) / z else 0).re +
        4 * ((S z : ℝ) * Real.log (1 + (‖k‖ / ‖z‖) ^ 2))) := by
    rw [h2.tsum_add (hs.mul_left 4), invSum, logSum, ← tsum_mul_left, ← tsum_mul_left,
      ← (hasSum_re h1.hasSum).tsum_eq]
  rw [e]
  refine norm_tprod_le_exp (h.multipliable k) (fun z => ?_) (h2.add (hs.mul_left 4))
  rw [genFac, norm_pow, pow_one]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_primE_one_le (k / z)) (S z)).trans ?_
  rw [← Real.exp_natCast_mul, norm_div]
  refine Real.exp_le_exp.2 (le_of_eq ?_)
  have hk0 : 0 < ‖k‖ := norm_pos_iff.2 hk
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h3 : 1 / 2 < ‖k‖ / ‖z‖ ↔ ‖z‖ < 2 * ‖k‖ := by
    rw [lt_div_iff₀ hz0]; constructor <;> intro h <;> linarith
  simp only [h3]
  split_ifs
  · have : k * ((S z : ℂ) / z) = ((S z : ℝ) : ℂ) * (k / z) := by push_cast; ring
    rw [this, re_ofReal_mul]; ring
  · simp; ring

/-- For a symmetric multiset the sum is imaginary. -/
theorem invSum_re (hS : IsSymmetric S) (r : ℝ) : (invSum S r).re = 0 := by
  have h1 : conj (invSum S r) = -invSum S r := by
    rw [invSum, conj_tsum, ← tsum_neg, ← ((Equiv.neg ℂ).trans (starRingAut (R := ℂ)).toEquiv).tsum_eq]
    refine tsum_congr fun z => ?_
    have h2 : S (conj (-z)) = S z := by rw [map_neg]; exact hS z
    simp only [Equiv.trans_apply, Equiv.neg_apply]
    change conj (if ‖conj (-z)‖ < 2 * r then (S (conj (-z)) : ℂ) / conj (-z) else 0) = _
    rw [h2, norm_conj, norm_neg]
    split_ifs
    · simp [div_neg]
    · simp
  have h2 := congrArg Complex.re h1
  rw [conj_re, neg_re] at h2
  linarith

theorem invSum_im (h : GenSum 1 1 S) (r : ℝ) :
    (invSum S r).im = ∑' z : ℂ, if ‖z‖ < 2 * r then (S z : ℝ) * (-z.im / ‖z‖ ^ 2) else 0 := by
  rw [invSum, ← (hasSum_im (h.summable_inv r).hasSum).tsum_eq]
  refine tsum_congr fun z => ?_
  split_ifs
  · rw [div_eq_mul_inv, ← ofReal_natCast, im_ofReal_mul, inv_im, normSq_eq_norm_sq]
  · simp

end RapidDecay
