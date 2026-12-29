module

public import RapidDecay.Coefficients

/-!
# Checks of the definitions

For `V = 0` the Jost function is `2ik` and the coefficient `b = -2ikB` vanishes.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

theorem superexpDecreasing_zero : SuperexpDecreasing 0 :=
  ⟨locallyIntegrable_zero, fun N _ => ⟨0, 0, Eventually.of_forall fun x _ => by simp⟩⟩

theorem jostA_zero (k : ℂ) (x : ℝ) : jostA (cpx 0) k x = 1 := by
  have h : EM (cpx 0) := (SuperexpDecreasing.em superexpDecreasing_zero).ofReal
  rw [jostA_eq h, volt]
  simp [cpx]

theorem jostJ_zero (k : ℂ) (x : ℝ) : jostJ (cpx 0) k x = 0 := by
  simp [jostJ, tail, cpx]

theorem jostFunction_zero : jostFunction 0 = fun k => 2 * I * k := by
  rw [jostFunction_eq (SuperexpDecreasing.em superexpDecreasing_zero)]
  ext k
  have : refl (cpx 0) = cpx 0 := by ext; simp [refl]
  simp only [wJ, wr, fM, fM', fP, fP', this, jostA_zero, jostJ_zero]
  simp; ring

theorem bJ_cpx_zero : bJ (cpx 0) = 0 := by
  ext k
  have : refl (cpx 0) = cpx 0 := by ext; simp [refl]
  simp only [bJ, wr, fM, fM', fP, fP', this, jostA_zero, jostJ_zero]
  simp

end RapidDecay
