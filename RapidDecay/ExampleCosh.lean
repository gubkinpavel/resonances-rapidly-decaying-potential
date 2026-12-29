module

public import RapidDecay.PotentialDecay
public import RapidDecay.HolomorphicIntegral

/-!
# The numerator of order one and infinite type

The function `coshB(k) = -∫ e^{-ikt - cosh t} dt` satisfies
`|coshB(k)| ≤ C (1 + |k|)^{-4} exp(Y log 2Y)`, `Y = |Im k| + 5`, and it is not of exponential type.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Complex Set Topology
open scoped ComplexConjugate

namespace RapidDecay

/-- The weight `e^{-cosh t}`. -/
def ech (t : ℝ) : ℝ := Real.exp (-Real.cosh t)

/-- The numerator. -/
def coshB (k : ℂ) : ℂ := -∫ t : ℝ, cexp (-I * k * t) * (ech t : ℂ)

/-- The exponent `Y log 2Y`. -/
def ylog (y : ℝ) : ℝ := (|y| + 5) * Real.log (2 * (|y| + 5))

theorem exp_abs_le_cosh (t : ℝ) : Real.exp |t| / 2 ≤ Real.cosh t := by
  rw [← Real.cosh_abs, Real.cosh_eq]; linarith [Real.exp_pos (-|t|)]

theorem cosh_le_exp (t : ℝ) : Real.cosh t ≤ Real.exp |t| := by
  rw [← Real.cosh_abs, Real.cosh_eq]
  linarith [Real.exp_le_exp.2 (show -|t| ≤ |t| by linarith [abs_nonneg t])]

theorem abs_sinh_le (t : ℝ) : |Real.sinh t| ≤ Real.exp |t| := by
  refine le_trans ?_ (cosh_le_exp t)
  rw [Real.abs_sinh, ← Real.cosh_abs]
  exact (Real.sinh_lt_cosh _).le

/-- The pointwise bound. -/
theorem exp_mul_ech_le (y t : ℝ) :
    Real.exp ((|y| + 4) * |t|) * ech t ≤ Real.exp (ylog y) * Real.exp (-|t|) := by
  rw [ech, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  set Y := |y| + 5 with hY
  have Y0 : 0 < Y := by positivity
  have h1 := exp_abs_le_cosh t
  have h2 : Real.exp |t| = 2 * Y * Real.exp (|t| - Real.log (2 * Y)) := by
    rw [Real.exp_sub, Real.exp_log (by positivity)]; field_simp
  have h3 := Real.add_one_le_exp (|t| - Real.log (2 * Y))
  have h4 : Y * (|t| - Real.log (2 * Y) + 1) ≤ Real.exp |t| / 2 := by
    rw [h2]; nlinarith
  rw [ylog]
  have : |y| + 4 = Y - 1 := by rw [hY]; ring
  rw [this]
  nlinarith

theorem norm_kernel (k : ℂ) (t : ℝ) : ‖cexp (-I * k * t)‖ ≤ Real.exp (|k.im| * |t|) := by
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.2 ?_
  have : (-I * k * t).re = k.im * t := by simp
  rw [this, ← abs_mul]; exact le_abs_self _

/-- A function dominated by `e^{4|t|} e^{-cosh t}`. -/
def ChBdd (F : ℝ → ℝ) (C : ℝ) : Prop := Continuous F ∧ ∀ t, |F t| ≤ C * (Real.exp (4 * |t|) * ech t)

variable {F F' : ℝ → ℝ} {C C' : ℝ}

theorem ChBdd.le (h : ChBdd F C) (hC : 0 ≤ C) (k : ℂ) (t : ℝ) :
    ‖cexp (-I * k * t) * (F t : ℂ)‖ ≤ C * Real.exp (ylog k.im) * Real.exp (-|t|) := by
  rw [norm_mul, norm_real, Real.norm_eq_abs]
  calc _ ≤ Real.exp (|k.im| * |t|) * (C * (Real.exp (4 * |t|) * ech t)) :=
        mul_le_mul (norm_kernel k t) (h.2 t) (abs_nonneg _) (Real.exp_pos _).le
    _ = C * (Real.exp ((|k.im| + 4) * |t|) * ech t) := by rw [add_mul, Real.exp_add]; ring
    _ ≤ C * (Real.exp (ylog k.im) * Real.exp (-|t|)) :=
        mul_le_mul_of_nonneg_left (exp_mul_ech_le _ _) hC
    _ = _ := by ring

theorem ChBdd.integrable (h : ChBdd F C) (hC : 0 ≤ C) (k : ℂ) :
    Integrable fun t : ℝ => cexp (-I * k * t) * (F t : ℂ) :=
  (integrable_exp_neg_abs'.const_mul (C * Real.exp (ylog k.im))).mono'
    (Continuous.aestronglyMeasurable (by have := h.1; fun_prop)) (.of_forall fun t => h.le hC k t)

theorem ChBdd.norm_integral_le (h : ChBdd F C) (hC : 0 ≤ C) (k : ℂ) :
    ‖∫ t : ℝ, cexp (-I * k * t) * (F t : ℂ)‖ ≤
      C * Real.exp (ylog k.im) * ∫ t : ℝ, Real.exp (-|t|) := by
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le (integrable_exp_neg_abs'.const_mul _)
    (.of_forall fun t => h.le hC k t)

/-- Integration by parts. -/
theorem ChBdd.parts (h : ChBdd F C) (hC : 0 ≤ C) (h' : ChBdd F' C') (hC' : 0 ≤ C')
    (hd : ∀ t, HasDerivAt F (F' t) t) (k : ℂ) :
    I * k * ∫ t : ℝ, cexp (-I * k * t) * (F t : ℂ) = ∫ t : ℝ, cexp (-I * k * t) * (F' t : ℂ) := by
  have d : ∀ t : ℝ, HasDerivAt (fun t : ℝ => cexp (-I * k * t) * (F t : ℂ))
      (-(I * k) * (cexp (-I * k * t) * (F t : ℂ)) + cexp (-I * k * t) * (F' t : ℂ)) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => cexp (-I * k * t)) (cexp (-I * k * t) * (-I * k)) t := by
      have := ((ofRealCLM.hasDerivAt (x := t)).const_mul (-I * k)).cexp
      simpa using this
    refine (h1.mul (hd t).ofReal_comp).congr_deriv ?_
    ring
  have i1 := (h.integrable hC k).const_mul (-(I * k))
  have i2 := h'.integrable hC' k
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable d (i1.add i2) (h.integrable hC k)
  rw [integral_add i1 i2, integral_const_mul] at h0
  linear_combination -h0

theorem ech_pos (t : ℝ) : 0 < ech t := Real.exp_pos _

theorem hasDerivAt_ech (t : ℝ) : HasDerivAt ech (-Real.sinh t * ech t) t := by
  have := (Real.hasDerivAt_cosh t).neg.exp
  exact this.congr_deriv (by rw [ech]; simp [mul_comm])

theorem ech_continuous : Continuous ech := Real.continuous_exp.comp Real.continuous_cosh.neg

/-- The bound for the derivatives. -/
theorem chBdd_poly {P : ℝ → ℝ} {C : ℝ} (hP : Continuous P)
    (h : ∀ t, |P t| ≤ C * Real.exp |t| ^ 4) : ChBdd (fun t => P t * ech t) C := by
  refine ⟨hP.mul ech_continuous, fun t => ?_⟩
  rw [abs_mul, abs_of_pos (ech_pos t), ← mul_assoc,
    show Real.exp (4 * |t|) = Real.exp |t| ^ 4 by rw [← Real.exp_natCast_mul]; norm_num]
  exact mul_le_mul_of_nonneg_right (h t) (ech_pos t).le

theorem coshB_fourth (k : ℂ) : ∃ F : ℝ → ℝ, ChBdd F 15 ∧
    k ^ 4 * coshB k = -∫ t : ℝ, cexp (-I * k * t) * (F t : ℂ) := by
  have es : ∀ t, |Real.sinh t| ≤ Real.exp |t| := abs_sinh_le
  have ec : ∀ t, |Real.cosh t| ≤ Real.exp |t| := fun t => by
    rw [abs_of_pos (Real.cosh_pos t)]; exact cosh_le_exp t
  have e1 : ∀ t : ℝ, 1 ≤ Real.exp |t| := fun t => Real.one_le_exp (abs_nonneg t)
  have hs := Real.continuous_sinh
  have hc := Real.continuous_cosh
  -- a monomial of degree at most four
  have mono : ∀ (t : ℝ) (i j : ℕ), i + j ≤ 4 →
      |Real.sinh t ^ i * Real.cosh t ^ j| ≤ Real.exp |t| ^ 4 := fun t i j h => by
    rw [abs_mul, abs_pow, abs_pow]
    calc _ ≤ Real.exp |t| ^ i * Real.exp |t| ^ j :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (es t) _)
            (pow_le_pow_left₀ (abs_nonneg _) (ec t) _) (by positivity) (by positivity)
      _ = Real.exp |t| ^ (i + j) := (pow_add _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (e1 t) h
  have b0 : ChBdd (fun t => 1 * ech t) 15 := chBdd_poly continuous_const fun t => by
    have := mono t 0 0 (by norm_num)
    simp only [pow_zero, one_mul] at this; linarith [abs_nonneg (1 : ℝ)]
  have b1 : ChBdd (fun t => -Real.sinh t * ech t) 15 := chBdd_poly hs.neg fun t => by
    have := abs_le.1 (mono t 1 0 (by norm_num))
    rw [abs_le]; constructor <;> linarith [this.1, this.2, e1 t]
  have b2 : ChBdd (fun t => (Real.sinh t ^ 2 - Real.cosh t) * ech t) 15 :=
    chBdd_poly (by fun_prop) fun t => by
      have h1 := abs_le.1 (mono t 2 0 (by norm_num))
      have h2 := abs_le.1 (mono t 0 1 (by norm_num))
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have b3 : ChBdd (fun t => (3 * Real.sinh t * Real.cosh t - Real.sinh t - Real.sinh t ^ 3) *
      ech t) 15 := chBdd_poly (by fun_prop) fun t => by
      have h1 := abs_le.1 (mono t 1 1 (by norm_num))
      have h2 := abs_le.1 (mono t 1 0 (by norm_num))
      have h3 := abs_le.1 (mono t 3 0 (by norm_num))
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have b4 : ChBdd (fun t => (3 * Real.cosh t ^ 2 + 4 * Real.sinh t ^ 2 - Real.cosh t -
      6 * Real.sinh t ^ 2 * Real.cosh t + Real.sinh t ^ 4) * ech t) 15 :=
    chBdd_poly (by fun_prop) fun t => by
      have h1 := abs_le.1 (mono t 0 2 (by norm_num))
      have h2 := abs_le.1 (mono t 2 0 (by norm_num))
      have h3 := abs_le.1 (mono t 0 1 (by norm_num))
      have h4 := abs_le.1 (mono t 2 1 (by norm_num))
      have h5 := abs_le.1 (mono t 4 0 (by norm_num))
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]
  have S := Real.hasDerivAt_sinh
  have C := Real.hasDerivAt_cosh
  have p1 := b0.parts (by norm_num) b1 (by norm_num) (fun t =>
    ((hasDerivAt_ech t).const_mul 1).congr_deriv (by ring)) k
  have p2 := b1.parts (by norm_num) b2 (by norm_num) (fun t =>
    ((S t).fun_neg.fun_mul (hasDerivAt_ech t)).congr_deriv (by ring)) k
  have p3 := b2.parts (by norm_num) b3 (by norm_num) (fun t =>
    ((((S t).fun_pow 2).fun_sub (C t)).fun_mul (hasDerivAt_ech t)).congr_deriv
      (by push_cast; ring)) k
  have p4 := b3.parts (by norm_num) b4 (by norm_num) (fun t =>
    (((((((S t).const_mul 3).fun_mul (C t)).fun_sub (S t)).fun_sub ((S t).fun_pow 3)).fun_mul
      (hasDerivAt_ech t))).congr_deriv (by push_cast; ring)) k
  refine ⟨_, b4, ?_⟩
  rw [← p4, ← p3, ← p2, ← p1, coshB]
  simp only [one_mul]
  have : I ^ 4 = 1 := I_pow_four
  linear_combination (k ^ 4 * ∫ t : ℝ, cexp (-I * k * t) * (ech t : ℂ)) * this

end RapidDecay
