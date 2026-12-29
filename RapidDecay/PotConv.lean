module

public import RapidDecay.Bounds
public import RapidDecay.Coefficients

/-!
# Convergence of potentials and of the Jost functions

A sequence of potentials with uniformly bounded exponential moments that converges weakly has
converging Jost functions. The convergence is used in the form `∫ V_n G_n → ∫ V G` for pointwise
converging `G_n` with a common exponential bound.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

/-- Convergence of potentials. -/
structure PotConv (Vn : ℕ → ℝ → ℝ) (V : ℝ → ℝ) : Prop where
  emn : ∀ n, EM (Vn n)
  em : EM V
  mom : ∀ m : ℝ, ∃ M : ℝ, ∀ n, ∫ y, ‖cpx (Vn n) y‖ * Real.exp (m * |y|) ≤ M
  conv : ∀ (Gn : ℕ → ℝ → ℂ) (G : ℝ → ℂ) (m M : ℝ), (∀ n, AEStronglyMeasurable (Gn n)) →
    (∀ n x, ‖Gn n x‖ ≤ M * Real.exp (m * |x|)) →
    (∀ x, Tendsto (fun n => Gn n x) atTop (𝓝 (G x))) →
    Tendsto (fun n => ∫ x, (Vn n x : ℂ) * Gn n x) atTop (𝓝 (∫ x, (V x : ℂ) * G x))

namespace PotConv

variable {Vn : ℕ → ℝ → ℝ} {V : ℝ → ℝ}

theorem refl (h : PotConv Vn V) : PotConv (fun n x => Vn n (-x)) fun x => V (-x) where
  emn n := (h.emn n).neg_arg
  em := h.em.neg_arg
  mom m := by
    obtain ⟨M, hM⟩ := h.mom m
    refine ⟨M, fun n => le_trans (le_of_eq ?_) (hM n)⟩
    rw [← integral_neg_eq_self (fun y => ‖cpx (Vn n) y‖ * Real.exp (m * |y|))]
    simp only [abs_neg]
  conv Gn G m M h1 h2 h3 := by
    have := h.conv (fun n x => Gn n (-x)) (fun x => G (-x)) m M (fun n => (h1 n).comp_measurePreserving
      (Measure.measurePreserving_neg volume)) (fun n x => by simpa using h2 n (-x)) fun x => h3 (-x)
    rw [← integral_neg_eq_self] at this
    simp only [neg_neg] at this
    refine this.congr fun n => ?_
    rw [← integral_neg_eq_self]; simp only [neg_neg]

/-- Integrals over half-lines. -/
theorem conv_Ioi (h : PotConv Vn V) (Gn : ℕ → ℝ → ℂ) (G : ℝ → ℂ) (m M : ℝ)
    (h1 : ∀ n, Continuous (Gn n)) (h2 : ∀ n x, ‖Gn n x‖ ≤ M * Real.exp (m * |x|))
    (h3 : ∀ x, Tendsto (fun n => Gn n x) atTop (𝓝 (G x))) (x : ℝ) :
    Tendsto (fun n => ∫ y in Ioi x, (Vn n y : ℂ) * Gn n y) atTop
      (𝓝 (∫ y in Ioi x, (V y : ℂ) * G y)) := by
  have hM : 0 ≤ M := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h2 0 0)) (Real.exp_pos _)
  have := h.conv (fun n => (Ioi x).indicator (Gn n)) ((Ioi x).indicator G) m M
    (fun n => (h1 n).aestronglyMeasurable.indicator measurableSet_Ioi) (fun n y => by
      by_cases hy : y ∈ Ioi x
      · rw [indicator_of_mem hy]; exact h2 n y
      · rw [indicator_of_notMem hy, norm_zero]; positivity) fun y => by
      by_cases hy : y ∈ Ioi x
      · simp only [indicator_of_mem hy]; exact h3 y
      · simp only [indicator_of_notMem hy]; exact tendsto_const_nhds
  have e : ∀ (W : ℝ → ℝ) (F : ℝ → ℂ), ∫ y, (W y : ℂ) * (Ioi x).indicator F y =
      ∫ y in Ioi x, (W y : ℂ) * F y := fun W F => by
    rw [← integral_indicator measurableSet_Ioi]
    congr 1; ext y
    by_cases hy : y ∈ Ioi x
    · rw [indicator_of_mem hy, indicator_of_mem hy]
    · rw [indicator_of_notMem hy, indicator_of_notMem hy, mul_zero]
  simp only [e] at this
  exact this

theorem voltIt_tendsto (h : PotConv Vn V) (k : ℂ) (j : ℕ) (x : ℝ) :
    Tendsto (fun n => voltIt (cpx (Vn n)) k j x) atTop (𝓝 (voltIt (cpx V) k j x)) := by
  induction j generalizing x with
  | zero => exact tendsto_const_nhds
  | succ j ih =>
    obtain ⟨M, hM⟩ := h.mom (2 * ‖k‖ + 1)
    have M0 : 0 ≤ M := (integral_nonneg fun y => by positivity).trans (hM 0)
    set B := (1 + M) ^ j / (j - 1).factorial
    have hb : ∀ n y, ‖voltIt (cpx (Vn n)) k j y‖ ≤ B * Real.exp ((2 * ‖k‖ + 1) * |y|) := fun n y => by
      refine (voltIt_bound' (h.emn n).ofReal le_rfl j y).trans ?_
      have : 0 ≤ ∫ y, ‖cpx (Vn n) y‖ * Real.exp ((2 * ‖k‖ + 1) * |y|) :=
        integral_nonneg fun y => by positivity
      simp only [B]
      gcongr
      exact hM n
    have := h.conv_Ioi (fun n y => kap k (y - x) * voltIt (cpx (Vn n)) k j y)
      (fun y => kap k (y - x) * voltIt (cpx V) k j y) (2 * (2 * ‖k‖ + 1))
      (Real.exp ((2 * ‖k‖ + 1) * |x|) * B) (fun n =>
        ((continuous_kap k).comp (by fun_prop)).mul (continuous_voltIt (h.emn n).ofReal k j))
      (fun n y => ?_) (fun y => (ih y).const_mul _) x
    · refine (this.congr fun n => ?_).trans (le_of_eq ?_)
      · rw [voltIt, volt]; congr 1; ext y; ring
      · rw [voltIt, volt]; congr 2; ext y; ring
    · have h1 := norm_kap_le k (y - x)
      have h2 : |y - x| ≤ |y| + |x| := abs_sub _ _
      rw [norm_mul]
      calc _ ≤ Real.exp ((2 * ‖k‖ + 1) * (|y| + |x|)) *
            (B * Real.exp ((2 * ‖k‖ + 1) * |y|)) := by
            gcongr
            · exact h1.trans (by gcongr)
            · exact hb n y
        _ = _ := by
            rw [show 2 * (2 * ‖k‖ + 1) * |y| = (2 * ‖k‖ + 1) * |y| + (2 * ‖k‖ + 1) * |y| by ring,
              mul_add, Real.exp_add, Real.exp_add]; ring

/-- A common bound for the solutions. -/
theorem jostA_bound (h : PotConv Vn V) (k : ℂ) : ∃ (B : ℕ → ℝ), Summable B ∧ (∀ j, 0 ≤ B j) ∧
    ∀ n j x, ‖voltIt (cpx (Vn n)) k j x‖ ≤ B j * Real.exp ((2 * ‖k‖ + 1) * |x|) := by
  obtain ⟨M, hM⟩ := h.mom (2 * ‖k‖ + 1)
  have M0 : 0 ≤ M := (integral_nonneg fun y => by positivity).trans (hM 0)
  refine ⟨fun j => (1 + M) ^ j / (j - 1).factorial, summable_bound _, fun j => by positivity,
    fun n j x => ?_⟩
  refine (voltIt_bound' (h.emn n).ofReal le_rfl j x).trans ?_
  have : 0 ≤ ∫ y, ‖cpx (Vn n) y‖ * Real.exp ((2 * ‖k‖ + 1) * |y|) :=
    integral_nonneg fun y => by positivity
  beta_reduce
  gcongr
  exact hM n

theorem jostA_tendsto (h : PotConv Vn V) (k : ℂ) (x : ℝ) :
    Tendsto (fun n => jostA (cpx (Vn n)) k x) atTop (𝓝 (jostA (cpx V) k x)) := by
  obtain ⟨B, hB, -, hb⟩ := h.jostA_bound k
  exact tendsto_tsum_of_dominated_convergence (hB.mul_right (Real.exp ((2 * ‖k‖ + 1) * |x|)))
    (fun j => h.voltIt_tendsto k j x) (Eventually.of_forall fun n j => hb n j x)

theorem jostJ_tendsto (h : PotConv Vn V) (k : ℂ) (x : ℝ) :
    Tendsto (fun n => jostJ (cpx (Vn n)) k x) atTop (𝓝 (jostJ (cpx V) k x)) := by
  obtain ⟨B, hB, -, hb⟩ := h.jostA_bound k
  refine h.conv_Ioi (fun n => jostA (cpx (Vn n)) k) (jostA (cpx V) k) (2 * ‖k‖ + 1) (∑' j, B j)
    (fun n => continuous_jostA (h.emn n).ofReal k) (fun n y => ?_) (h.jostA_tendsto k) x
  rw [← tsum_mul_right]
  exact tsum_of_norm_bounded (hB.mul_right _).hasSum (hb n · y)

theorem wJ_tendsto (h : PotConv Vn V) (k : ℂ) :
    Tendsto (fun n => wJ (cpx (Vn n)) k) atTop (𝓝 (wJ (cpx V) k)) := by
  have a := h.jostA_tendsto k 0
  have j := h.jostJ_tendsto k 0
  have a' := h.refl.jostA_tendsto k 0
  have j' := h.refl.jostJ_tendsto k 0
  have e : ∀ q : ℝ → ℂ, wJ q k = 2 * I * k +
    (-(2 * I * k * ((jostA (RapidDecay.refl q) k 0 - 1) * (jostA q k 0 - 1))) - jostJ q k 0 -
      jostJ (RapidDecay.refl q) k 0 - (jostA (RapidDecay.refl q) k 0 - 1) * jostJ q k 0 -
      (jostA q k 0 - 1) * jostJ (RapidDecay.refl q) k 0) := fun q => by rw [← wJ_sub]; ring
  simp only [e]
  exact ((((((((a'.sub_const 1).mul (a.sub_const 1)).const_mul (2 * I * k)).neg.sub j).sub j').sub
    ((a'.sub_const 1).mul j)).sub ((a.sub_const 1).mul j'))).const_add _

theorem bJ_tendsto (h : PotConv Vn V) (k : ℂ) :
    Tendsto (fun n => bJ (cpx (Vn n)) k) atTop (𝓝 (bJ (cpx V) k)) := by
  have a := h.jostA_tendsto (-k) 0
  have j := h.jostJ_tendsto (-k) 0
  have a' := h.refl.jostA_tendsto k 0
  have j' := h.refl.jostJ_tendsto k 0
  simp only [bJ_eq']
  exact ((((((a.sub_const 1).const_mul (2 * I * k)).sub
    ((a'.sub_const 1).const_mul (2 * I * k))).sub j).sub j').sub
    ((a'.sub_const 1).mul j)).sub ((a.sub_const 1).mul j')

end PotConv

end RapidDecay
