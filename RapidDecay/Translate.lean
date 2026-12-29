module

public import RapidDecay.Coefficients

/-!
# Translations of the potential

The Jost function does not change under the translations of the potential.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

/-- The translated potential. -/
def shf (q : ℝ → ℂ) (a x : ℝ) : ℂ := q (x + a)

variable {q : ℝ → ℂ}

theorem integral_Ioi_shift (f : ℝ → ℂ) (a x : ℝ) :
    ∫ y in Ioi x, f (y + a) = ∫ y in Ioi (x + a), f y := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self ((Ioi (x + a)).indicator f) a]
  congr 1; ext y
  by_cases h : x < y
  · rw [indicator_of_mem (mem_Ioi.2 h), indicator_of_mem (mem_Ioi.2 (by linarith))]
  · rw [indicator_of_notMem (by simpa using h),
      indicator_of_notMem (by simpa using not_lt.1 h)]

theorem voltIt_shf (q : ℝ → ℂ) (a : ℝ) (k : ℂ) (n : ℕ) :
    ∀ x, voltIt (shf q a) k n x = voltIt q k n (x + a) := by
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    simp only [voltIt, volt]
    rw [← integral_Ioi_shift]
    congr 1; ext y
    rw [ih y, shf, show y + a - (x + a) = y - x by ring]

theorem jostA_shf (q : ℝ → ℂ) (a : ℝ) (k : ℂ) (x : ℝ) :
    jostA (shf q a) k x = jostA q k (x + a) := by
  simp only [jostA, voltIt_shf]

theorem jostJ_shf (q : ℝ → ℂ) (a : ℝ) (k : ℂ) (x : ℝ) :
    jostJ (shf q a) k x = jostJ q k (x + a) := by
  simp only [jostJ, tail, jostA_shf, shf]
  exact integral_Ioi_shift (fun y => q y * jostA q k y) a x

theorem refl_shf (q : ℝ → ℂ) (a : ℝ) : refl (shf q a) = shf (refl q) (-a) := by
  ext x; simp only [refl, shf]; congr 1; ring

theorem fP_shf (q : ℝ → ℂ) (a : ℝ) (k : ℂ) (x : ℝ) :
    fP q k (x + a) = cexp (I * k * a) * fP (shf q a) k x ∧
      fP' q k (x + a) = cexp (I * k * a) * fP' (shf q a) k x := by
  have e : cexp (I * k * (x + a : ℝ)) = cexp (I * k * a) * cexp (I * k * x) := by
    rw [← Complex.exp_add]; push_cast; ring_nf
  simp only [fP, fP', jostA_shf, jostJ_shf, e]
  constructor <;> ring

/-- **Invariance under translations.** -/
theorem wJ_shf (hq : EM q) (a : ℝ) (k : ℂ) : wJ (shf q a) k = wJ q k := by
  rw [wJ, wJ, (sol_fM hq k).wr_const (sol_fP hq k) 0 a]
  have h1 := fP_shf q a k 0
  have h2 := fP_shf (refl q) (-a) k 0
  rw [← refl_shf] at h2
  simp only [zero_add] at h1 h2
  have e : cexp (I * k * (-a : ℝ)) * cexp (I * k * a) = 1 := by
    rw [← Complex.exp_add]; push_cast; ring_nf; simp
  simp only [wr, fM, fM', neg_zero, h1.1, h1.2, h2.1, h2.2]
  linear_combination -(fP (refl (shf q a)) k 0 * fP' (shf q a) k 0 +
    fP' (refl (shf q a)) k 0 * fP (shf q a) k 0) * e

end RapidDecay
