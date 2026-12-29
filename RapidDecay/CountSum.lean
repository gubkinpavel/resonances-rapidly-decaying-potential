module

public import RapidDecay.Count

/-!
# Sums over a multiset with a bounded counting function

If `n_S(r) = O(r^σ)`, then `∑ S(z) |z|^{-b} < ∞` for `b > σ`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal
open Filter Topology Set

namespace RapidDecay

variable {S : ℂ → ℕ} {σ b : ℝ}

theorem countIn_eq_tsum (S : ℂ → ℕ) (A : Set ℂ) :
    countIn S A = ∑' z : ℂ, A.indicator (fun z => (S z : ℝ≥0∞)) z :=
  tsum_subtype A fun z => (S z : ℝ≥0∞)

theorem countIn_mono (S : ℂ → ℕ) {A B : Set ℂ} (h : A ⊆ B) : countIn S A ≤ countIn S B := by
  rw [countIn_eq_tsum, countIn_eq_tsum]
  exact tsum_le_tsum fun z => indicator_le_indicator_of_subset h (fun _ => zero_le) z

/-- A set with finite count contains finitely many points of the multiset. -/
theorem finite_of_countIn {A : Set ℂ} (h : countIn S A ≠ ⊤) : {z | z ∈ A ∧ S z ≠ 0}.Finite := by
  rw [countIn_eq_tsum] at h
  refine (ENNReal.finite_const_le_of_tsum_ne_top h one_ne_zero).subset fun z hz => ?_
  simp only [mem_ofPred_eq, indicator_of_mem hz.1]
  exact_mod_cast Nat.one_le_iff_ne_zero.2 hz.2

theorem DiscGrowth.finite (h : DiscGrowth S σ) (r : ℝ) : {z | ‖z‖ ≤ r ∧ S z ≠ 0}.Finite := by
  obtain ⟨C, hC⟩ := h
  exact (finite_of_countIn (A := {z | ‖z‖ ≤ max r 1}) (((hC _ (le_max_right _ _)).trans_lt
    ENNReal.ofReal_lt_top).ne)).subset fun z hz => ⟨hz.1.trans (le_max_left _ _), hz.2⟩

/-- Convergence of the sums of negative powers. -/
theorem DiscGrowth.summable (h : DiscGrowth S σ) (hσ : 0 ≤ σ) (hb : σ < b) :
    Summable fun z : ℂ => (S z : ℝ) * ‖z‖ ^ (-b) := by
  have hb0 : 0 < b := by linarith
  have hfin := h.finite 1
  obtain ⟨C, hC⟩ := h
  -- the points outside the unit disc
  have h1 : ∑' z : ℂ, ENNReal.ofReal (if 1 < ‖z‖ then (S z : ℝ) * ‖z‖ ^ (-b) else 0) ≠ ⊤ := by
    have e1 : ∀ z : ℂ, ENNReal.ofReal (if 1 < ‖z‖ then (S z : ℝ) * ‖z‖ ^ (-b) else 0) ≤
        ∑' j : ℕ, ENNReal.ofReal (2 ^ b * ((2 : ℝ) ^ (-b)) ^ j) *
          {z : ℂ | ‖z‖ ≤ 2 ^ j}.indicator (fun z => (S z : ℝ≥0∞)) z := fun z => by
      split_ifs with hz
      · obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near hz.le (one_lt_two (α := ℝ))
        refine le_trans ?_ (le_tsum _ (j + 1))
        rw [indicator_of_mem (show z ∈ {z : ℂ | ‖z‖ ≤ 2 ^ (j + 1)} from hj2.le),
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_comm]
        gcongr
        have hz0 : 0 < ‖z‖ := by linarith
        have e2 : 2 ^ b * ((2 : ℝ) ^ (-b)) ^ (j + 1) = ((2 : ℝ) ^ j) ^ (-b) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num),
            ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          congr 1; push_cast; ring
        rw [e2, Real.rpow_neg hz0.le, Real.rpow_neg (by positivity)]
        gcongr
      · simp
    refine ((tsum_le_tsum e1).trans_lt ?_).ne
    rw [tsum_comm]
    have e3 : ∀ j : ℕ, ∑' z : ℂ, ENNReal.ofReal (2 ^ b * ((2 : ℝ) ^ (-b)) ^ j) *
        {z : ℂ | ‖z‖ ≤ 2 ^ j}.indicator (fun z => (S z : ℝ≥0∞)) z ≤
          ENNReal.ofReal (2 ^ b * |C| * ((2 : ℝ) ^ (σ - b)) ^ j) := fun j => by
      rw [ENNReal.tsum_mul_left, ← countIn_eq_tsum]
      calc _ ≤ ENNReal.ofReal (2 ^ b * ((2 : ℝ) ^ (-b)) ^ j) *
            ENNReal.ofReal (|C| * ((2 : ℝ) ^ j) ^ σ) := by
            gcongr
            exact (hC _ (one_le_pow₀ one_le_two)).trans (ENNReal.ofReal_le_ofReal (by
              gcongr; exact le_abs_self C))
        _ = _ := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have : ((2 : ℝ) ^ (σ - b)) ^ j = ((2 : ℝ) ^ (-b)) ^ j * ((2 : ℝ) ^ j) ^ σ := by
              rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast,
                ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
                ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
              congr 1; ring
            rw [this]; ring
    refine (tsum_le_tsum e3).trans_lt ?_
    have hr : (2 : ℝ) ^ (σ - b) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    have hs := (summable_geometric_of_lt_one (by positivity) hr).mul_left (2 ^ b * |C|)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hs]
    exact ENNReal.ofReal_lt_top
  have h2 : Summable fun z : ℂ => if 1 < ‖z‖ then (S z : ℝ) * ‖z‖ ^ (-b) else 0 := by
    refine (ENNReal.summable_toReal h1).congr fun z => ?_
    rw [ENNReal.toReal_ofReal]
    split_ifs <;> positivity
  refine Summable.of_norm_bounded_eventually h2 ?_
  have h3 : {z : ℂ | ‖z‖ ≤ 1 ∧ S z ≠ 0}ᶜ ∈ cofinite := hfin.compl_mem_cofinite
  filter_upwards [h3] with z hz
  rw [Real.norm_of_nonneg (by positivity)]
  split_ifs with h4
  · exact le_rfl
  · have : S z = 0 := by
      by_contra h5
      exact hz ⟨not_lt.1 h4, h5⟩
    simp [this]

end RapidDecay
