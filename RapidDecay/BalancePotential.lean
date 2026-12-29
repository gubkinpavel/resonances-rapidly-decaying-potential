module

public import RapidDecay.Discrepancy
public import RapidDecay.LogKernel
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The potential of balanced charges

The potential of the charges `ε_a` at `a` and `-ε_a` at the conjugate points, smoothed at the unit
scale, grows only logarithmically in the distance to the real line, with an absolute constant.
-/

@[expose] public section

noncomputable section

open Finset
open scoped ComplexConjugate

namespace RapidDecay

/-- The smoothed logarithm. -/
def kL (w : ℂ) : ℝ := logP (‖w‖ ^ 2)

theorem contDiff_kL : ContDiff ℝ (⊤ : ℕ∞) kL := contDiff_logP.comp (contDiff_norm_sq ℝ)

theorem kL_eq {w : ℂ} (h : 1 ≤ ‖w‖) : kL w = Real.log ‖w‖ := by
  rw [kL, logP_eq (one_le_pow₀ h), Real.log_pow]; push_cast; ring

theorem abs_kL_sub_le (w w' : ℂ) : |kL w - kL w'| ≤ 2 * ‖w - w'‖ := by
  set v := w - w' with hv
  have hγ : ∀ t : ℝ, HasDerivAt (fun t : ℝ => w' + t • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add w'
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => kL (w' + t • v))
      (stq (‖w' + t • v‖ ^ 2) * (2 * inner ℝ (w' + t • v) v)) t := fun t =>
    (hasDerivAt_logP _).comp t (hγ t).norm_sq
  have hb : ∀ t : ℝ, ‖stq (‖w' + t • v‖ ^ 2) * (2 * inner ℝ (w' + t • v) v)‖ ≤ 2 * ‖v‖ := fun t => by
    set x := w' + t • v
    have h1 := abs_real_inner_le_norm x v
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_two]
    rcases le_or_gt (‖x‖ ^ 2) (1 / 2) with h | h
    · rw [stq, stp_zero h, zero_div, abs_zero, zero_mul]; positivity
    · have hx : 1 / 2 ≤ ‖x‖ := by nlinarith [norm_nonneg x]
      have h2 : |stq (‖x‖ ^ 2)| ≤ 1 / (2 * ‖x‖ ^ 2) := by
        rw [stq, abs_of_nonneg (div_nonneg (stp_nonneg _) (by positivity))]
        gcongr
        exact stp_le_one _
      calc _ ≤ 1 / (2 * ‖x‖ ^ 2) * (2 * (‖x‖ * ‖v‖)) := by gcongr
        _ = ‖v‖ / ‖x‖ := by field_simp
        _ ≤ ‖v‖ / (1 / 2) := by gcongr
        _ = _ := by ring
  have := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hd t).hasDerivWithinAt) (fun t _ => hb t) (Set.left_mem_Icc.2 zero_le_one)
    (Set.right_mem_Icc.2 zero_le_one)
  simpa [hv] using this

/-- The dyadic piece of the logarithm. -/
def psi (w : ℂ) : ℝ := kL w - kL ((1 / 2 : ℝ) • w) - Real.log 2

theorem psi_zero {w : ℂ} (h : 2 ≤ ‖w‖) : psi w = 0 := by
  have h2 : ‖(1 / 2 : ℝ) • w‖ = ‖w‖ / 2 := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; ring
  rw [psi, kL_eq (by linarith), kL_eq (by rw [h2]; linarith), h2,
    Real.log_div (by linarith) (by norm_num)]
  ring

theorem contDiff_psi : ContDiff ℝ (⊤ : ℕ∞) psi :=
  (contDiff_kL.sub (contDiff_kL.comp (contDiff_const_smul _))).sub contDiff_const

theorem hasCompactSupport_psi : HasCompactSupport psi :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 2) fun w hw => psi_zero (by
    rw [mem_closedBall_zero_iff, not_le] at hw; exact hw.le)

theorem kL_telescope (w : ℂ) (N : ℕ) : kL w = ∑ j ∈ range N, psi ((1 / 2 : ℝ) ^ j • w) +
    N * Real.log 2 + kL ((1 / 2 : ℝ) ^ N • w) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [ih, sum_range_succ, psi, smul_smul, ← pow_succ']; push_cast; ring

theorem sum_min_le {y : ℝ} (hy : 0 ≤ y) (N : ℕ) {m : ℕ → ℝ} (h1 : ∀ j < N, m j ≤ 1)
    (h2 : ∀ j < N, m j ≤ y * (1 / 2) ^ j) : ∑ j ∈ range N, m j ≤ 5 * (1 + Real.log (2 + y)) := by
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (show 1 ≤ 1 + y by linarith) (one_lt_two (α := ℝ))
  set J := n + 1
  have hl : (n : ℝ) ≤ 2 * Real.log (2 + y) := by
    have h3 := Real.log_le_log (by positivity) hn1
    rw [Real.log_pow] at h3
    have h4 := Real.log_two_gt_d9
    have h5 : Real.log (1 + y) ≤ Real.log (2 + y) := Real.log_le_log (by linarith) (by linarith)
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  set b : ℕ → ℝ := fun j => if j < J then 1 else (1 / 2) ^ (j - J)
  have b0 : ∀ j, 0 ≤ b j := fun j => by simp only [b]; split_ifs <;> positivity
  have hb : ∀ j < N, m j ≤ b j := fun j hj => by
    simp only [b]; split_ifs with h
    · exact h1 j hj
    · refine (h2 j hj).trans ?_
      have h6 : y ≤ 2 ^ J := by linarith
      calc y * (1 / 2) ^ j ≤ 2 ^ J * (1 / 2) ^ j := by gcongr
        _ = 2 ^ J * ((1 / 2) ^ J * (1 / 2) ^ (j - J)) := by rw [← pow_add]; congr 2; omega
        _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num
  have hlog : 0 ≤ Real.log (2 + y) := Real.log_nonneg (by linarith)
  calc _ ≤ ∑ j ∈ range N, b j := sum_le_sum fun j hj => hb j (mem_range.1 hj)
    _ ≤ ∑ j ∈ range (J + N), b j := sum_le_sum_of_subset_of_nonneg
        (range_subset_range.2 (by omega)) fun j _ _ => b0 j
    _ = ∑ j ∈ range J, b j + ∑ i ∈ range N, b (J + i) := sum_range_add _ _ _
    _ ≤ J + 2 := by
        gcongr
        · refine le_of_eq ((sum_congr rfl fun j hj => ite_eq_left (mem_range.1 hj)).trans ?_)
          simp
        · have e : ∀ i, b (J + i) = (1 / 2 : ℝ) ^ i := fun i => by simp [b]
          simp only [e]
          exact sum_geometric_two_le N
    _ ≤ _ := by simp only [J]; push_cast; linarith

/-- The estimate of all dyadic pieces for the signs of a finite set. -/
theorem piece_bound {f : ℂ → ℝ} {M K : ℝ} (M0 : 0 ≤ M) (hf : Quad3 f M) (hK : ∀ w, |f w| ≤ K)
    (h0 : ∀ w, 2 ≤ ‖w‖ → f w = 0) {B : Finset ℂ} {ε : ℂ → ℝ} {m N : ℕ}
    (h : Balanced B ε ((1 / 2) ^ m) (m + N)) (hm : B.card * (8 * M * (1 / 2) ^ m) ≤ 1) {j : ℕ}
    (hj : j ≤ N) (z : ℂ) :
    |∑ a ∈ B, ε a * f ((1 / 2 : ℝ) ^ j • (z - a))| ≤ 150000 * (K + M) + 1 := by
  have e : (2 : ℝ) ^ j = (1 / 2) ^ m * 2 ^ (m + j) := by
    rw [pow_add, ← mul_assoc, ← mul_pow]; norm_num
  have p : (1 / 2 : ℝ) ^ j * 2 ^ j = 1 := by rw [← mul_pow]; norm_num
  have p' : (0 : ℝ) < (1 / 2) ^ j := by positivity
  have p1 : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have q1 : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have q' : (0 : ℝ) < (1 / 2) ^ m := by positivity
  have := discrepancy h q' (j := m + j) (by omega) e (f := fun w => f ((1 / 2 : ℝ) ^ j • (z - w)))
    (M := M * ((1 / 2) ^ j) ^ 3) (K := K) (by positivity) (hf.comp z p') (fun w => hK _) z
    fun w hw => h0 _ (by
      rw [norm_smul, Real.norm_of_nonneg p'.le, norm_sub_rev]
      calc (2 : ℝ) = (1 / 2) ^ j * (2 * 2 ^ j) := by linear_combination -2 * p
        _ ≤ _ := by gcongr)
  refine this.trans ?_
  have e1 : M * ((1 / 2 : ℝ) ^ j) ^ 3 * (2 ^ j) ^ 3 = M := by rw [mul_assoc, ← mul_pow, p]; ring
  have e2 : (B.card : ℝ) * (8 * (M * ((1 / 2) ^ j) ^ 3) * ((1 / 2) ^ m) ^ 3) ≤
      B.card * (8 * M * (1 / 2) ^ m) := by
    have h3 : ((1 / 2 : ℝ) ^ j) ^ 3 ≤ 1 := pow_le_one₀ p'.le p1
    have h4 : ((1 / 2 : ℝ) ^ m) ^ 3 ≤ (1 / 2) ^ m := pow_le_of_le_one q'.le q1 (by norm_num)
    have h5 : ((1 / 2 : ℝ) ^ j) ^ 3 * ((1 / 2) ^ m) ^ 3 ≤ 1 * (1 / 2) ^ m := by gcongr
    calc _ = B.card * (8 * M * (((1 / 2) ^ j) ^ 3 * ((1 / 2) ^ m) ^ 3)) := by ring
      _ ≤ B.card * (8 * M * (1 * (1 / 2) ^ m)) := by gcongr
      _ = _ := by ring
  rw [e1]; linarith

end RapidDecay
