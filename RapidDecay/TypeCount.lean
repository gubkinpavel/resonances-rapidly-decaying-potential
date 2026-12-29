module

public import RapidDecay.JostType

/-!
# Exponential type, the counting function and the Blaschke condition

For Jost functions of finite order: exponential type, `n(r) = O(r)` and
`∑ |Im λ|/|λ|² < ∞` are equivalent. This file contains all implications except the one from the Blaschke
condition to exponential type.
-/

@[expose] public section

noncomputable section

open Filter Topology Complex Set
open scoped ComplexConjugate

namespace RapidDecay

variable {S : ℂ → ℕ} {V : ℝ → ℝ} {f : ℂ → ℂ} {a : ℝ}

theorem expType_iff_expGrowth : ExpType f ↔ ExpGrowth f 1 := by
  constructor
  · rintro ⟨C, A, h⟩
    refine ⟨|C| + |A|, by positivity, fun k => (h k).trans ?_⟩
    rw [Real.rpow_one]
    calc _ ≤ Real.exp |C| * Real.exp (|A| * ‖k‖) := by
          gcongr
          · exact (le_abs_self C).trans (by linarith [Real.add_one_le_exp |C|])
          · exact le_abs_self A
      _ = Real.exp (|C| + |A| * ‖k‖) := by rw [Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith [abs_nonneg C, abs_nonneg A, norm_nonneg k])
  · rintro ⟨C, -, h⟩
    refine ⟨Real.exp C, C, fun k => (h k).trans (le_of_eq ?_)⟩
    rw [Real.rpow_one, ← Real.exp_add]; ring_nf

/-- It suffices to check the growth outside a disc. -/
theorem expGrowth_of_large (hf : Continuous f) (ha : 0 ≤ a) {C R : ℝ}
    (h : ∀ k, R ≤ ‖k‖ → ‖f k‖ ≤ Real.exp (C * (1 + ‖k‖) ^ a)) : ExpGrowth f a := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨|C| + |M|, by positivity, fun k => ?_⟩
  have h1 : 1 ≤ (1 + ‖k‖) ^ a := Real.one_le_rpow (by linarith [norm_nonneg k]) ha
  rcases le_total R ‖k‖ with hk | hk
  · refine (h k hk).trans (Real.exp_le_exp.2 ?_)
    gcongr
    linarith [le_abs_self C, abs_nonneg M]
  · refine (hM k (by simpa using hk)).trans ?_
    calc M ≤ |M| := le_abs_self M
      _ ≤ (|C| + |M|) * (1 + ‖k‖) ^ a := by nlinarith [abs_nonneg C, abs_nonneg M]
      _ ≤ _ := by linarith [Real.add_one_le_exp ((|C| + |M|) * (1 + ‖k‖) ^ a)]

theorem log_le_self {r : ℝ} (hr : 0 ≤ r) : Real.log (1 + r) ≤ r := by
  linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + r by linarith)]

theorem resLow_im {k : ℂ} (hS : resLow V k ≠ 0) : k.im < 0 := by
  unfold resLow at hS; split_ifs at hS with h
  · exact h
  · exact absurd rfl hS

theorem resLow_zero (V : ℝ → ℝ) : resLow V 0 = 0 :=
  Nat.le_zero.1 ((resLow_le V 0).trans (res_zero V).le)

theorem expGrowth_upper (hV : EM V) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℂ, 0 ≤ k.im →
    ‖wJ (cpx V) k‖ ≤ Real.exp (C + 2 * Real.log (1 + ‖k‖)) := by
  obtain ⟨C, h⟩ := wJ_asym hV.ofReal
  refine ⟨|C| + 1, by positivity, fun k hk => ?_⟩
  have h0 : 0 < 1 + ‖k‖ := by linarith [norm_nonneg k]
  have h1 : ‖wJ (cpx V) k‖ ≤ 2 * ‖k‖ + |C| := by
    calc _ = ‖(wJ (cpx V) k - 2 * I * k) + 2 * I * k‖ := by ring_nf
      _ ≤ _ := (norm_add_le _ _).trans (by
        rw [norm_mul, norm_mul, norm_I, norm_ofNat]; linarith [h k hk, le_abs_self C])
  refine h1.trans ?_
  rw [Real.exp_add (|C| + 1), two_mul (Real.log _), Real.exp_add (Real.log _), Real.exp_log h0]
  have h2 : |C| + 2 ≤ Real.exp (|C| + 1) := by linarith [Real.add_one_le_exp (|C| + 1)]
  nlinarith [norm_nonneg k, abs_nonneg C, mul_nonneg (norm_nonneg k) (norm_nonneg k),
    mul_nonneg (abs_nonneg C) (norm_nonneg k)]

/-- `n(r) = O(r)` implies exponential type. -/
theorem expType_of_discGrowth (hV : EM V) (oV : entireOrder (jostFunction V) < ⊤)
    (hD : DiscGrowth (resLow V) 1) : ExpGrowth (wJ (cpx V)) 1 := by
  obtain ⟨C, n, τ, R, hC, hn, hR, -, h⟩ := jost_type hV oV hD
  obtain ⟨c, hc, hcount⟩ := hD.linear (resLow_zero V)
  obtain ⟨C', hC', h'⟩ := expGrowth_upper hV
  refine expGrowth_of_large (differentiable_wJ hV.ofReal).continuous zero_le_one
    (C := 2 * (C + n + 40 * c) + C' + 2) (R := R) fun k hk => ?_
  have hk0 : 0 < ‖k‖ := by linarith
  have h1 := log_le_self hk0.le
  have h2 := logSum_le hc hcount hk0
  rw [Real.rpow_one]
  rcases le_total k.im 0 with him | him
  · refine (h k hk him).trans (Real.exp_le_exp.2 ?_)
    have : n * Real.log (1 + ‖k‖) ≤ n * ‖k‖ := by gcongr
    nlinarith [mul_nonneg hC hk0.le, mul_nonneg hc hk0.le]
  · refine (h' k him).trans (Real.exp_le_exp.2 ?_)
    nlinarith [mul_nonneg hC hk0.le, mul_nonneg hc hk0.le, mul_nonneg hn hk0.le,
      mul_nonneg hC' hk0.le]

theorem lowTerm_nonneg (V : ℝ → ℝ) (z : ℂ) : 0 ≤ (resLow V z : ℝ) * (-z.im / ‖z‖ ^ 2) := by
  rcases eq_or_ne (resLow V z) 0 with h | h
  · simp [h]
  · have := resLow_im h
    have : 0 ≤ -z.im := by linarith
    positivity

/-- `n(r) = O(r)` implies the Blaschke condition. -/
theorem blaschke_of_discGrowth (hV : EM V) (oV : entireOrder (jostFunction V) < ⊤)
    (hD : DiscGrowth (resLow V) 1) :
    Summable fun z : ℂ => (resLow V z : ℝ) * (-z.im / ‖z‖ ^ 2) := by
  obtain ⟨C, n, τ, R, hC, hn, hR, h, -⟩ := jost_type hV oV hD
  obtain ⟨c, hc, hcount⟩ := hD.linear (resLow_zero V)
  have hs : GenSum 1 1 (resLow V) := hD.genSum zero_le_one (by norm_num)
  refine summable_of_sum_le (c := C + n + 40 * c - τ) (lowTerm_nonneg V) fun F => ?_
  set r := max R (∑ z ∈ F, ‖z‖ + 1)
  have hr : R ≤ r := le_max_left _ _
  have hr0 : 1 ≤ r := hR.trans hr
  have h1 : ∑ z ∈ F, (resLow V z : ℝ) * (-z.im / ‖z‖ ^ 2) ≤ (invSum (resLow V) r).im := by
    rw [invSum_im hs]
    have h2 : Summable fun z : ℂ =>
        if ‖z‖ < 2 * r then (resLow V z : ℝ) * (-z.im / ‖z‖ ^ 2) else 0 := by
      refine (hasSum_im (hs.summable_inv r).hasSum).summable.congr fun z => ?_
      split_ifs
      · rw [div_eq_mul_inv, ← ofReal_natCast, im_ofReal_mul, inv_im, normSq_eq_norm_sq]
      · simp
    refine (Finset.sum_le_sum fun z hz => ?_).trans (h2.sum_le_tsum F fun z _ => ?_)
    · have h3 : ‖z‖ ≤ ∑ z ∈ F, ‖z‖ := Finset.single_le_sum (f := fun z : ℂ => ‖z‖)
        (fun _ _ => norm_nonneg _) hz
      rw [ite_eq_left (by linarith [le_max_right R (∑ z ∈ F, ‖z‖ + 1)])]
    · split_ifs
      · exact lowTerm_nonneg V z
      · exact le_rfl
  have h2 := h r hr
  have h3 := log_le_self (show 0 ≤ r by linarith)
  have h4 := logSum_le hc hcount (show 0 < r by linarith)
  have h5 : r * (τ + (invSum (resLow V) r).im) ≤ r * (C + n + 40 * c) := by
    have : n * Real.log (1 + r) ≤ n * r := by gcongr
    nlinarith
  linarith [le_of_mul_le_mul_left h5 (by linarith)]

theorem discGrowth_low (hV : EM V) (ha : 0 ≤ a) (h : ExpGrowth (wJ (cpx V)) a) :
    DiscGrowth (resLow V) a := (discGrowth_res hV ha h).mono (resLow_le V)

/-- The two forms of the Blaschke condition. -/
theorem blaschke_iff (hV : EM V) :
    (Summable fun k : ℂ => (resLow V k : ℝ) * (|k.im| / (1 + ‖k‖ ^ 2))) ↔
      Summable fun k : ℂ => (resLow V k : ℝ) * (-k.im / ‖k‖ ^ 2) := by
  have h0 : ∀ z : ℂ, 0 ≤ (resLow V z : ℝ) * (|z.im| / (1 + ‖z‖ ^ 2)) := fun z => by positivity
  constructor
  · intro h
    refine Summable.of_norm_bounded_eventually (h.mul_left 2) ?_
    have hfin : {z : ℂ | wJ (cpx V) z = 0 ∧ -1 ≤ z.im}.Finite := finite_zeros_wJ hV 1
    refine eventually_cofinite.2 (hfin.subset fun z hz => ?_)
    rw [mem_ofPred_eq, not_le, Real.norm_of_nonneg (lowTerm_nonneg V z)] at hz
    have hS : resLow V z ≠ 0 := fun h1 => by simp [h1] at hz
    refine ⟨(wJ_eq_zero_of_resLow hV hS).2, ?_⟩
    by_contra! h1
    have h2 : 1 ≤ ‖z‖ := by
      have := abs_im_le_norm z
      rw [abs_of_neg (by linarith)] at this; linarith
    refine absurd hz (not_lt.2 ?_)
    rw [abs_of_neg (by linarith), mul_left_comm]
    gcongr
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (show 0 ≤ -z.im by linarith) (show 0 ≤ ‖z‖ ^ 2 - 1 by nlinarith)]
  · intro h
    refine Summable.of_nonneg_of_le h0 (fun z => ?_) h
    rcases eq_or_ne (resLow V z) 0 with h1 | h1
    · simp [h1]
    have h2 := resLow_im h1
    have hz : 0 < ‖z‖ := norm_pos_iff.2 (by rintro rfl; simp at h2)
    rw [abs_of_neg h2]
    gcongr
    · linarith
    · linarith

/-- The Blaschke condition implies `n(r) = O(r²)`, because the zeros are far from the real axis. -/
theorem discGrowth_two_of_blaschke (hV : EM V)
    (h : Summable fun z : ℂ => (resLow V z : ℝ) * (-z.im / ‖z‖ ^ 2)) :
    DiscGrowth (resLow V) 2 := by
  have hfin : {z : ℂ | wJ (cpx V) z = 0 ∧ -1 ≤ z.im}.Finite := finite_zeros_wJ hV 1
  set F := hfin.toFinset
  set β := ∑' z : ℂ, (resLow V z : ℝ) * (-z.im / ‖z‖ ^ 2)
  have hβ : 0 ≤ β := tsum_nonneg (lowTerm_nonneg V)
  have hN : (0 : ℝ) ≤ ∑ z ∈ F, (resLow V z : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine ⟨∑ z ∈ F, (resLow V z : ℝ) + β, fun r hr => ?_⟩
  have hr2 : 1 ≤ r ^ 2 := one_le_pow₀ hr
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  refine (countIn_le_iff (by positivity)).2 fun G hG => ?_
  have h1 : ∀ z ∈ G, (resLow V z : ℝ) ≤ (if z ∈ F then (resLow V z : ℝ) else 0) +
      r ^ 2 * ((resLow V z : ℝ) * (-z.im / ‖z‖ ^ 2)) := fun z hz => by
    have h2 := lowTerm_nonneg V z
    split_ifs with h3
    · nlinarith
    · rcases eq_or_ne (resLow V z) 0 with h4 | h4
      · simp [h4]
      have h5 : z.im < -1 := by
        by_contra! h6; exact h3 (hfin.mem_toFinset.2 ⟨(wJ_eq_zero_of_resLow hV h4).2, h6⟩)
      have h6 : ‖z‖ ≤ r := hG z hz
      have h7 : 0 < ‖z‖ := norm_pos_iff.2 (by rintro rfl; simp at h5; linarith)
      rw [zero_add, mul_left_comm]
      refine le_mul_of_one_le_right (Nat.cast_nonneg _) ?_
      rw [mul_div_assoc', le_div_iff₀ (by positivity), one_mul]
      nlinarith [pow_le_pow_left₀ h7.le h6 2]
  calc _ ≤ _ := Finset.sum_le_sum h1
    _ = ∑ z ∈ G, (if z ∈ F then (resLow V z : ℝ) else 0) +
        r ^ 2 * ∑ z ∈ G, (resLow V z : ℝ) * (-z.im / ‖z‖ ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ ∑ z ∈ F, (resLow V z : ℝ) + r ^ 2 * β := by
        gcongr
        · rw [← Finset.sum_filter]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun z hz => (Finset.mem_filter.1 hz).2) fun _ _ _ => Nat.cast_nonneg _
        · exact h.sum_le_tsum G fun z _ => lowTerm_nonneg V z
    _ ≤ _ := by nlinarith

end RapidDecay
