module

public import RapidDecay.OfPotential

/-!
# The second term in the asymptotics of the Jost function

`w(k) = 2ik - ∫ V + O(1/k)` in the closed upper half-plane.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

variable {q : ℝ → ℂ}

theorem jostA_upper_bound (hq : EM q) {k : ℂ} (hk : 1 ≤ ‖k‖) (hk0 : 0 ≤ k.im) (x : ℝ) :
    ‖jostA q k x - 1‖ ≤ ‖k‖⁻¹ * ((∫ y, ‖q y‖) * Real.exp (∫ y, ‖q y‖)) := by
  have h := norm_jostA_sub_one_le_sig hq hk x
  rw [sig_eq_zero hk0, neg_zero, zero_mul, Real.exp_zero, one_mul] at h
  refine h.trans ?_
  gcongr
  exact wtail_zero_le hq x

theorem jostJ_zero_asym (hq : EM q) {k : ℂ} (hk : 1 ≤ ‖k‖) (hk0 : 0 ≤ k.im) :
    ‖jostJ q k 0 - ∫ y in Ioi (0 : ℝ), q y‖ ≤
      ‖k‖⁻¹ * ((∫ y, ‖q y‖) * ((∫ y, ‖q y‖) * Real.exp (∫ y, ‖q y‖))) := by
  set A := (∫ y, ‖q y‖) * Real.exp (∫ y, ‖q y‖)
  have N0 : 0 ≤ ∫ y, ‖q y‖ := integral_nonneg fun y => norm_nonneg _
  have i1 := (em_jostA hq k).integrable
  have i2 := hq.integrable
  have e : jostJ q k 0 - ∫ y in Ioi (0 : ℝ), q y =
      ∫ y in Ioi (0 : ℝ), q y * (jostA q k y - 1) := by
    rw [jostJ, tail, ← integral_sub i1.integrableOn i2.integrableOn]
    congr 1; ext y; ring
  rw [e]
  refine (norm_integral_le_of_norm_le (i2.norm.mul_const (‖k‖⁻¹ * A)).integrableOn
    (Eventually.of_forall fun y => ?_)).trans ?_
  · rw [norm_mul]; gcongr; exact jostA_upper_bound hq hk hk0 y
  · rw [integral_mul_const]
    have : ∫ y in Ioi (0 : ℝ), ‖q y‖ ≤ ∫ y, ‖q y‖ :=
      setIntegral_le_integral i2.norm (Eventually.of_forall fun y => norm_nonneg _)
    calc _ ≤ (∫ y, ‖q y‖) * (‖k‖⁻¹ * A) := by gcongr
      _ = _ := by ring

theorem wJ_asym2 (hq : EM q) : ∃ C : ℝ, ∀ k : ℂ, 0 ≤ k.im → 1 ≤ ‖k‖ →
    ‖wJ q k - 2 * I * k + ∫ y, q y‖ ≤ C / ‖k‖ := by
  set N := ∫ y, ‖q y‖
  set A := N * Real.exp N
  have N0 : 0 ≤ N := integral_nonneg fun y => norm_nonneg _
  have hr := em_refl hq
  have Nr : ∫ y, ‖refl q y‖ = N := integral_norm_refl q
  refine ⟨2 * (A * A) + N * A + N * A + A * (N * (1 + A)) + A * (N * (1 + A)), fun k h0 hk => ?_⟩
  have a1 := jostA_upper_bound hq hk h0 0
  have a2 := jostA_upper_bound hr hk h0 0
  have j1 := jostJ_zero_asym hq hk h0
  have j2 := jostJ_zero_asym hr hk h0
  rw [Nr] at a2 j2
  have hk1 : 0 < ‖k‖ := by linarith
  have hi : ‖k‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk
  have b : ∀ {p : ℝ → ℂ}, EM p → ∫ y, ‖p y‖ = N → ‖jostJ p k 0‖ ≤ N * (1 + A) := by
    intro p hp hN
    have := norm_jostJ_le hp (x := 0) (A := A) (k := k) fun y _ => by
      refine (jostA_upper_bound hp hk h0 y).trans ?_
      rw [hN]; exact mul_le_of_le_one_left (by positivity) hi
    refine this.trans ?_
    gcongr
    rw [← hN]; exact wtail_zero_le hp 0
  have b1 := b hq rfl
  have b2 := b hr Nr
  have hs : ∫ y, q y = (∫ y in Ioi (0 : ℝ), q y) + ∫ y in Ioi (0 : ℝ), refl q y := by
    have h1 := (integral_add_compl measurableSet_Ioi hq.integrable (s := Ioi (0 : ℝ))).symm
    rw [h1, compl_Ioi]
    congr 1
    have := integral_comp_neg_Ioi (0 : ℝ) q
    rw [neg_zero] at this; exact this.symm
  have e : wJ q k - 2 * I * k + ∫ y, q y =
      -(2 * I * k * ((jostA (refl q) k 0 - 1) * (jostA q k 0 - 1))) -
      (jostJ q k 0 - ∫ y in Ioi (0 : ℝ), q y) -
      (jostJ (refl q) k 0 - ∫ y in Ioi (0 : ℝ), refl q y) -
      (jostA (refl q) k 0 - 1) * jostJ q k 0 - (jostA q k 0 - 1) * jostJ (refl q) k 0 := by
    rw [wJ_sub, hs]; ring
  rw [e, div_eq_inv_mul]
  have n1 : ‖-(2 * I * k * ((jostA (refl q) k 0 - 1) * (jostA q k 0 - 1)))‖ ≤
      ‖k‖⁻¹ * (2 * (A * A)) := by
    have : ‖2 * I * k‖ = 2 * ‖k‖ := by simp
    rw [norm_neg, norm_mul, this, norm_mul]
    calc _ ≤ 2 * ‖k‖ * ((‖k‖⁻¹ * A) * (‖k‖⁻¹ * A)) := by gcongr
      _ = _ := by field_simp
  have n4 : ‖(jostA (refl q) k 0 - 1) * jostJ q k 0‖ ≤ ‖k‖⁻¹ * (A * (N * (1 + A))) := by
    rw [norm_mul, ← mul_assoc]; gcongr
  have n5 : ‖(jostA q k 0 - 1) * jostJ (refl q) k 0‖ ≤ ‖k‖⁻¹ * (A * (N * (1 + A))) := by
    rw [norm_mul, ← mul_assoc]; gcongr
  refine (norm_sub_le _ _).trans ?_
  have t1 := norm_sub_le (-(2 * I * k * ((jostA (refl q) k 0 - 1) * (jostA q k 0 - 1))) -
      (jostJ q k 0 - ∫ y in Ioi (0 : ℝ), q y) -
      (jostJ (refl q) k 0 - ∫ y in Ioi (0 : ℝ), refl q y)) ((jostA (refl q) k 0 - 1) * jostJ q k 0)
  have t2 := norm_sub_le (-(2 * I * k * ((jostA (refl q) k 0 - 1) * (jostA q k 0 - 1))) -
      (jostJ q k 0 - ∫ y in Ioi (0 : ℝ), q y))
      (jostJ (refl q) k 0 - ∫ y in Ioi (0 : ℝ), refl q y)
  have t3 := norm_sub_le (-(2 * I * k * ((jostA (refl q) k 0 - 1) * (jostA q k 0 - 1))))
      (jostJ q k 0 - ∫ y in Ioi (0 : ℝ), q y)
  have : ‖k‖⁻¹ * (2 * (A * A) + N * A + N * A + A * (N * (1 + A)) + A * (N * (1 + A))) =
    ‖k‖⁻¹ * (2 * (A * A)) + ‖k‖⁻¹ * (N * A) + ‖k‖⁻¹ * (N * A) + ‖k‖⁻¹ * (A * (N * (1 + A))) +
      ‖k‖⁻¹ * (A * (N * (1 + A))) := by ring
  rw [this]
  linarith

end RapidDecay
