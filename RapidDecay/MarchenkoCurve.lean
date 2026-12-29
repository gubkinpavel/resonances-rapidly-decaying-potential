module

public import RapidDecay.MarchenkoODE

/-!
# The curve of multipliers and estimates of the potential

For `ψ = O(|k'|^{-4})` on the line `Im k' = Y` the functions `ω(u) (2ik')^j ψ(u) e^{2ik'x}`,
`j ≤ 2`, form a differentiable curve of bounded functions. If `s = S e^{-2Yx}` is small, where `S` is
the constant in the bound for `ψ`, then `|V(x)| ≤ 16π s`; the constant does not depend on `Y`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set
open scoped BoundedContinuousFunction

namespace RapidDecay

theorem norm_exp_sub_one_le' (w : ℂ) : ‖cexp w - 1‖ ≤ ‖w‖ * Real.exp |w.re| := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun t : ℝ => cexp (t * w))
    (f' := fun t => cexp (t * w) * w) (C := ‖w‖ * Real.exp |w.re|) (fun t _ => by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * w) (1 * w) t :=
        ofRealCLM.hasDerivAt.mul_const w
      simpa using h1.cexp.hasDerivWithinAt) fun t ht => by
      rw [norm_mul, mul_comm, Complex.norm_exp, re_ofReal_mul]
      gcongr
      calc t * w.re ≤ |t * w.re| := le_abs_self _
        _ = t * |w.re| := by rw [abs_mul, abs_of_nonneg ht.1]
        _ ≤ 1 * |w.re| := by gcongr; exact ht.2.le
        _ = _ := one_mul _
  simpa using h

theorem norm_exp_sub_sub_le (w : ℂ) : ‖cexp w - 1 - w‖ ≤ ‖w‖ ^ 2 * Real.exp |w.re| := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun t : ℝ => cexp (t * w) - t * w)
    (f' := fun t => cexp (t * w) * w - w) (C := ‖w‖ ^ 2 * Real.exp |w.re|) (fun t _ => by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * w) (1 * w) t :=
        ofRealCLM.hasDerivAt.mul_const w
      simpa using (h1.cexp.fun_sub h1).hasDerivWithinAt) fun t ht => by
      have h2 := norm_exp_sub_one_le' (t * w)
      rw [show cexp (t * w) * w - w = (cexp (t * w) - 1) * w by ring, norm_mul]
      rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1, re_ofReal_mul, abs_mul,
        abs_of_nonneg ht.1] at h2
      calc _ ≤ t * ‖w‖ * Real.exp (t * |w.re|) * ‖w‖ := by gcongr
        _ ≤ 1 * ‖w‖ * Real.exp (1 * |w.re|) * ‖w‖ := by gcongr <;> exact ht.2.le
        _ = _ := by rw [one_mul, one_mul]; ring
  have e : cexp w - 1 - w = (cexp ((1 : ℝ) * w) - (1 : ℝ) * w) - (cexp ((0 : ℝ) * w) - (0 : ℝ) * w) := by
    simp; ring
  rw [e]; exact h

theorem norm_exp_sub_sub_le' (w : ℂ) :
    ‖cexp w - 1 - w‖ ≤ 2 * (‖w‖ * √‖w‖) * Real.exp |w.re| := by
  have h0 := norm_nonneg w
  have hs := Real.sq_sqrt h0
  have hs0 := Real.sqrt_nonneg ‖w‖
  have he : 1 ≤ Real.exp |w.re| := Real.one_le_exp (abs_nonneg _)
  rcases le_total ‖w‖ 1 with h | h
  · refine (norm_exp_sub_sub_le w).trans ?_
    gcongr
    have h1 : √‖w‖ ≤ 1 := Real.sqrt_le_one.2 h
    have h2 : ‖w‖ ≤ √‖w‖ := by nlinarith
    nlinarith [mul_nonneg h0 hs0]
  · have h1 : 1 ≤ √‖w‖ := Real.one_le_sqrt.2 h
    have h2 : ‖w‖ ≤ ‖w‖ * √‖w‖ := le_mul_of_one_le_right h0 h1
    calc _ ≤ ‖cexp w - 1‖ + ‖w‖ := norm_sub_le _ _
      _ ≤ ‖w‖ * Real.exp |w.re| + ‖w‖ * Real.exp |w.re| :=
        add_le_add (norm_exp_sub_one_le' w) (le_mul_of_one_le_right h0 he)
      _ = 2 * ‖w‖ * Real.exp |w.re| := by ring
      _ ≤ _ := by gcongr

/-- `ψ` is continuous and `|ψ(u)| ≤ S (1+|k'|)^{-4}` on the line `Im k' = Y`. -/
structure PsiB (Y S : ℝ) (ψ : ℝ → ℂ) : Prop where
  cont : Continuous ψ
  bound : ∀ u, ‖ψ u‖ ≤ S * ((1 + ‖ln Y u‖) ^ 4)⁻¹

variable {Y S : ℝ} {ψ : ℝ → ℂ}

theorem PsiB.nonneg (h : PsiB Y S ψ) : 0 ≤ S :=
  nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h.bound 0)) (by positivity)

/-- The function `ω(u) (2ik')^j ψ(u) e^{2ik'x}`. -/
def pc (Y : ℝ) (ψ : ℝ → ℂ) (j : ℕ) (x u : ℝ) : ℂ :=
  (((1 + |u|) * √(1 + |u|) : ℝ) : ℂ) * (2 * I * ln Y u) ^ j * ψ u * cexp (2 * I * ln Y u * x)

theorem norm_exp_ln (Y u x : ℝ) : ‖cexp (2 * I * ln Y u * x)‖ = Real.exp (-2 * Y * x) := by
  rw [Complex.norm_exp]; simp [ln]

theorem norm_two_I_ln (Y u : ℝ) : ‖2 * I * ln Y u‖ = 2 * ‖ln Y u‖ := by simp

theorem norm_pc_eq_le (h : PsiB Y S ψ) (j : ℕ) (x u : ℝ) {r : ℝ} (hr : r = √(1 + ‖ln Y u‖)) :
    1 ≤ r ∧ ‖pc Y ψ j x u‖ * r ^ 5 ≤ (2 * ‖ln Y u‖) ^ j * (S * Real.exp (-2 * Y * x)) := by
  set n := ‖ln Y u‖
  have hn : 0 ≤ n := norm_nonneg _
  have hS := h.nonneg
  have h1 : 1 ≤ r := by rw [hr]; exact Real.one_le_sqrt.2 (by linarith)
  have h2 : r ^ 2 = 1 + n := by rw [hr]; exact Real.sq_sqrt (by linarith)
  refine ⟨h1, ?_⟩
  have h3 : (1 + |u|) * √(1 + |u|) ≤ r ^ 3 := by
    have := abs_le_norm_ln Y u
    calc _ ≤ (1 + n) * √(1 + n) := by gcongr
      _ = _ := by rw [← hr, ← h2]; ring
  rw [pc, norm_mul, norm_mul, norm_mul, norm_exp_ln, norm_pow, norm_two_I_ln, norm_real,
    Real.norm_of_nonneg (by positivity)]
  calc (1 + |u|) * √(1 + |u|) * (2 * n) ^ j * ‖ψ u‖ * Real.exp (-2 * Y * x) * r ^ 5
      ≤ r ^ 3 * (2 * n) ^ j * (S * ((1 + n) ^ 4)⁻¹) * Real.exp (-2 * Y * x) * r ^ 5 := by
        gcongr; exact h.bound u
    _ = _ := by rw [← h2]; field_simp

theorem norm_pc_le (h : PsiB Y S ψ) {j : ℕ} (hj : j ≤ 2) (x u : ℝ) :
    ‖pc Y ψ j x u‖ ≤ 2 ^ j * (S * Real.exp (-2 * Y * x)) := by
  obtain ⟨h1, h2⟩ := norm_pc_eq_le h j x u rfl
  set r := √(1 + ‖ln Y u‖)
  have hn : 0 ≤ ‖ln Y u‖ := norm_nonneg _
  have h3 : r ^ 2 = 1 + ‖ln Y u‖ := Real.sq_sqrt (by linarith)
  have hs : 0 ≤ S * Real.exp (-2 * Y * x) := mul_nonneg h.nonneg (Real.exp_pos _).le
  have h4 : ‖ln Y u‖ ^ j ≤ r ^ 5 := by
    calc ‖ln Y u‖ ^ j ≤ (r ^ 2) ^ j := by gcongr; linarith
      _ = r ^ (2 * j) := by rw [← pow_mul]
      _ ≤ _ := pow_le_pow_right₀ h1 (by omega)
  refine le_of_mul_le_mul_right (h2.trans ?_) (by positivity : 0 < r ^ 5)
  rw [mul_pow, mul_right_comm]
  gcongr

theorem norm_pc_le' (h : PsiB Y S ψ) {j : ℕ} (hj : j ≤ 1) (x u : ℝ) :
    ‖pc Y ψ j x u‖ * (2 * ‖ln Y u‖ * √(2 * ‖ln Y u‖)) ≤
      2 ^ (j + 2) * (S * Real.exp (-2 * Y * x)) := by
  obtain ⟨h1, h2⟩ := norm_pc_eq_le h j x u rfl
  set n := ‖ln Y u‖
  set r := √(1 + n)
  have hn : 0 ≤ n := norm_nonneg _
  have h3 : r ^ 2 = 1 + n := Real.sq_sqrt (by linarith)
  have hs : 0 ≤ S * Real.exp (-2 * Y * x) := mul_nonneg h.nonneg (Real.exp_pos _).le
  have h5 : √(2 * n) ≤ 2 * r := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  have h6 : 2 * n * √(2 * n) ≤ 4 * r ^ 3 := by
    calc _ ≤ 2 * r ^ 2 * (2 * r) := by gcongr; linarith
      _ = _ := by ring
  have h4 : n ^ j ≤ r ^ 2 := by
    calc n ^ j ≤ (r ^ 2) ^ j := by gcongr; linarith
      _ = r ^ (2 * j) := by rw [← pow_mul]
      _ ≤ _ := pow_le_pow_right₀ h1 (by omega)
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < r ^ 2)
  calc _ ≤ ‖pc Y ψ j x u‖ * (4 * r ^ 3) * r ^ 2 := by gcongr
    _ = 4 * (‖pc Y ψ j x u‖ * r ^ 5) := by ring
    _ ≤ 4 * ((2 * n) ^ j * (S * Real.exp (-2 * Y * x))) := by gcongr
    _ = 2 ^ (j + 2) * (S * Real.exp (-2 * Y * x)) * n ^ j := by rw [mul_pow, pow_add]; ring
    _ ≤ _ := by gcongr

/-- For `Y ≥ 1` the bounds of the first two functions are better. -/
theorem norm_pc_le_half (h : PsiB Y S ψ) (hY1 : 1 ≤ Y) (x u : ℝ) :
    ‖pc Y ψ 0 x u‖ ≤ S * Real.exp (-2 * Y * x) / 2 ∧
      ‖pc Y ψ 1 x u‖ ≤ S * Real.exp (-2 * Y * x) := by
  obtain ⟨h1, h2⟩ := norm_pc_eq_le h 0 x u rfl
  obtain ⟨-, h2'⟩ := norm_pc_eq_le h 1 x u rfl
  set n := ‖ln Y u‖
  set r := √(1 + n)
  have hn : 1 ≤ n := by
    have := abs_im_le_norm (ln Y u); rw [ln_im, abs_of_pos (by linarith)] at this; linarith
  have h3 : r ^ 2 = 1 + n := Real.sq_sqrt (by linarith)
  set s := S * Real.exp (-2 * Y * x)
  have hs : 0 ≤ s := mul_nonneg h.nonneg (Real.exp_pos _).le
  have h4 : 2 ≤ r ^ 3 := by nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg r)]
  have h5 : 0 < r ^ 5 := by positivity
  constructor
  · refine le_of_mul_le_mul_right (h2.trans ?_) h5
    rw [pow_zero, one_mul]
    nlinarith [pow_le_pow_right₀ h1 (by norm_num : 3 ≤ 5)]
  · refine le_of_mul_le_mul_right (h2'.trans ?_) h5
    rw [pow_one, mul_comm]
    gcongr
    calc 2 * n ≤ r ^ 3 * r ^ 2 := by gcongr; linarith
      _ = _ := by ring

theorem continuous_pc (h : PsiB Y S ψ) (j : ℕ) (x : ℝ) : Continuous (pc Y ψ j x) := by
  have h1 := h.cont
  have h2 := continuous_ln Y
  unfold pc; fun_prop

/-- `pc` as an element of the space of bounded continuous functions. -/
def Pc (h : PsiB Y S ψ) (j : ℕ) (hj : j ≤ 2) (x : ℝ) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (pc Y ψ j x) (continuous_pc h j x)
    (2 ^ j * (S * Real.exp (-2 * Y * x))) (norm_pc_le h hj x)

theorem Pc_apply (h : PsiB Y S ψ) (j : ℕ) (hj : j ≤ 2) (x u : ℝ) : Pc h j hj x u = pc Y ψ j x u :=
  rfl

theorem norm_Pc_le (h : PsiB Y S ψ) (j : ℕ) (hj : j ≤ 2) (x : ℝ) :
    ‖Pc h j hj x‖ ≤ 2 ^ j * (S * Real.exp (-2 * Y * x)) := by
  have := h.nonneg
  exact (BoundedContinuousFunction.norm_le (by positivity)).2 fun u => by
    rw [Pc_apply]; exact norm_pc_le h hj x u

theorem hasDerivAt_Pc (h : PsiB Y S ψ) (j : ℕ) (hj : j ≤ 1) (x : ℝ) :
    HasDerivAt (Pc h j (by omega)) (Pc h (j + 1) (by omega) x) x := by
  have hS := h.nonneg
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  set M := 2 * (2 ^ (j + 2) * (S * Real.exp (-2 * Y * x))) * Real.exp (2 * |Y|)
  have hb : ∀ t : ℝ, |t| ≤ 1 →
      ‖Pc h j (by omega) (x + t) - Pc h j (by omega) x - t • Pc h (j + 1) (by omega) x‖ ≤
        M * (|t| * √|t|) := by
    intro t ht
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun u => ?_
    set v := 2 * I * ln Y u * t
    have e : (Pc h j (by omega) (x + t) - Pc h j (by omega) x -
        t • Pc h (j + 1) (by omega) x) u = pc Y ψ j x u * (cexp v - 1 - v) := by
      have e1 : cexp (2 * I * ln Y u * ((x + t : ℝ) : ℂ)) = cexp (2 * I * ln Y u * x) * cexp v := by
        rw [← Complex.exp_add]; congr 1; simp only [v]; push_cast; ring
      simp only [sub_apply, smul_apply, Pc_apply, pc, e1, real_smul, v, pow_succ]
      ring
    have h1 := norm_exp_sub_sub_le' v
    have h2 : ‖v‖ = 2 * ‖ln Y u‖ * |t| := by
      simp only [v]; rw [norm_mul, norm_two_I_ln, norm_real, Real.norm_eq_abs]
    have h3 : |v.re| ≤ 2 * |Y| := by
      have : v.re = -2 * Y * t := by simp [v, ln]
      rw [this, abs_mul, abs_mul]
      calc |(-2 : ℝ)| * |Y| * |t| ≤ |(-2 : ℝ)| * |Y| * 1 := by gcongr
        _ = _ := by norm_num
    rw [e, norm_mul]
    have h4 : ‖v‖ * √‖v‖ = 2 * ‖ln Y u‖ * √(2 * ‖ln Y u‖) * (|t| * √|t|) := by
      rw [h2, Real.sqrt_mul (by positivity)]; ring
    calc _ ≤ ‖pc Y ψ j x u‖ * (2 * (‖v‖ * √‖v‖) * Real.exp (2 * |Y|)) :=
          mul_le_mul_of_nonneg_left (h1.trans (by gcongr)) (norm_nonneg _)
      _ = 2 * (‖pc Y ψ j x u‖ * (2 * ‖ln Y u‖ * √(2 * ‖ln Y u‖))) * (|t| * √|t|) *
          Real.exp (2 * |Y|) := by rw [h4]; ring
      _ ≤ 2 * (2 ^ (j + 2) * (S * Real.exp (-2 * Y * x))) * (|t| * √|t|) * Real.exp (2 * |Y|) := by
          gcongr 2 * ?_ * _ * _; exact norm_pc_le' h hj x u
      _ = _ := by simp only [M]; ring
  have h2 : (fun t : ℝ => Pc h j (by omega) (x + t) - Pc h j (by omega) x -
      t • Pc h (j + 1) (by omega) x) =O[𝓝 0] fun t : ℝ => |t| * √|t| := by
    refine Asymptotics.IsBigO.of_bound M ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with t ht
    rw [Real.norm_of_nonneg (by positivity)]
    exact hb t (by simpa using ht)
  refine h2.trans_isLittleO ?_
  have h3 : (fun t : ℝ => √|t|) =o[𝓝 0] fun _ => (1 : ℝ) := by
    rw [Asymptotics.isLittleO_one_iff]
    have : Continuous fun t : ℝ => √|t| := by fun_prop
    simpa using this.tendsto 0
  simpa using ((Asymptotics.isBigO_refl (fun t : ℝ => t) (𝓝 0)).abs_left).mul_isLittleO h3

variable [hY : Fact (0 < Y)]

/-- The curve of multipliers defined by `ψ`. -/
def mkCurve (h : PsiB Y S ψ)
    (hu : ∀ x, IsUnit (1 - (Tm (Pc h 0 (by omega) x) : (KY Y →ᵇ ℂ) →L[ℂ] (KY Y →ᵇ ℂ)))) :
    Curve Y where
  φ0 := Pc h 0 (by omega)
  φ1 := Pc h 1 (by omega)
  φ2 := Pc h 2 (by omega)
  d0 := hasDerivAt_Pc h 0 (by omega)
  d1 := hasDerivAt_Pc h 1 (by omega)
  m1 x u := by simp only [Pc_apply, pc]; ring
  m2 x u := by simp only [Pc_apply, pc]; ring
  unit := hu

section estimates

variable (h : PsiB Y S ψ)
  (hu : ∀ x, IsUnit (1 - (Tm (Pc h 0 (by omega) x) : (KY Y →ᵇ ℂ) →L[ℂ] (KY Y →ᵇ ℂ))))

theorem norm_Tm_Pc_le (hY1 : 1 ≤ Y) (φ : ℝ →ᵇ ℂ) (g : KY Y →ᵇ ℂ) :
    ‖Tm φ g‖ ≤ 2 * ‖φ‖ * ‖g‖ := by
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  gcongr
  refine (norm_Tm_le φ).trans ?_
  gcongr
  calc (2 * Y)⁻¹ * 4 ≤ (2 * 1)⁻¹ * 4 := by gcongr
    _ = 2 := by norm_num

theorem norm_pairL_le (κ : ℝ → ℂ) (hκ : Continuous κ) (M : ℝ) (hM : ∀ u, ‖κ u‖ ≤ M) (φ : ℝ →ᵇ ℂ)
    (g : KY Y →ᵇ ℂ) : ‖pairL κ hκ M hM φ g‖ ≤ M * 4 * ‖φ‖ * ‖g‖ := norm_pairInt_le hM φ g

theorem norm_φ0_le (x : ℝ) : ‖(mkCurve h hu).φ0 x‖ ≤ S * Real.exp (-2 * Y * x) :=
  (norm_Pc_le h 0 (by omega) x).trans_eq (by ring)

theorem norm_φ1_le (x : ℝ) : ‖(mkCurve h hu).φ1 x‖ ≤ 2 * (S * Real.exp (-2 * Y * x)) :=
  (norm_Pc_le h 1 (by omega) x).trans_eq (by ring)

theorem norm_φ_le_half (hY1 : 1 ≤ Y) (x : ℝ) :
    ‖(mkCurve h hu).φ0 x‖ ≤ S * Real.exp (-2 * Y * x) / 2 ∧
      ‖(mkCurve h hu).φ1 x‖ ≤ S * Real.exp (-2 * Y * x) := by
  have := h.nonneg
  exact ⟨(BoundedContinuousFunction.norm_le (by positivity)).2 fun u =>
      (norm_pc_le_half h hY1 x u).1, (BoundedContinuousFunction.norm_le (by positivity)).2 fun u =>
      (norm_pc_le_half h hY1 x u).2⟩

/-- Bounds for the solution when `s = S e^{-2Yx}` is small. -/
theorem norm_a_le (hY1 : 1 ≤ Y) {x : ℝ} (hs : S * Real.exp (-2 * Y * x) ≤ 1 / 4) :
    ‖(mkCurve h hu).a x‖ ≤ 2 ∧ ‖(mkCurve h hu).a1 x‖ ≤ 16 * (S * Real.exp (-2 * Y * x)) := by
  set C := mkCurve h hu
  set s := S * Real.exp (-2 * Y * x)
  have hs0 : 0 ≤ s := mul_nonneg h.nonneg (Real.exp_pos _).le
  have h0 : ‖C.φ0 x‖ ≤ s := norm_φ0_le h hu x
  have h1 : ‖C.φ1 x‖ ≤ 2 * s := norm_φ1_le h hu x
  have n1 : ‖(1 : KY Y →ᵇ ℂ)‖ ≤ 1 :=
    (BoundedContinuousFunction.norm_le zero_le_one).2 fun z => by rw [one_XY]; simp
  have ha : ‖C.a x‖ ≤ 2 := by
    have e := congrArg norm (C.a_eq x)
    have e1 : ‖C.a x‖ ≤ 1 + 2 * s * ‖C.a x‖ := by
      calc ‖C.a x‖ = _ := e
        _ ≤ ‖(1 : KY Y →ᵇ ℂ)‖ + ‖Tm (C.φ0 x) (C.a x)‖ := norm_add_le _ _
        _ ≤ 1 + 2 * ‖C.φ0 x‖ * ‖C.a x‖ := add_le_add n1 (norm_Tm_Pc_le hY1 _ _)
        _ ≤ _ := by gcongr
    nlinarith [norm_nonneg (C.a x)]
  refine ⟨ha, ?_⟩
  have e := congrArg norm (C.a1_eq x)
  have e1 : ‖C.a1 x‖ ≤ 2 * (2 * s) * 2 + 2 * s * ‖C.a1 x‖ := by
    calc ‖C.a1 x‖ = _ := e
      _ ≤ ‖Tm (C.φ1 x) (C.a x)‖ + ‖Tm (C.φ0 x) (C.a1 x)‖ := norm_add_le _ _
      _ ≤ 2 * ‖C.φ1 x‖ * ‖C.a x‖ + 2 * ‖C.φ0 x‖ * ‖C.a1 x‖ :=
        add_le_add (norm_Tm_Pc_le hY1 _ _) (norm_Tm_Pc_le hY1 _ _)
      _ ≤ _ := by gcongr
  nlinarith [norm_nonneg (C.a1 x)]

theorem norm_Vc_le (hY1 : 1 ≤ Y) {x : ℝ} (hs : S * Real.exp (-2 * Y * x) ≤ 1 / 4) :
    ‖(mkCurve h hu).Vc x‖ ≤ 16 * Real.pi * (S * Real.exp (-2 * Y * x)) := by
  obtain ⟨ha, ha1⟩ := norm_a_le h hu hY1 hs
  set C := mkCurve h hu
  set s := S * Real.exp (-2 * Y * x)
  have hs0 : 0 ≤ s := mul_nonneg h.nonneg (Real.exp_pos _).le
  obtain ⟨h0, h1⟩ : ‖C.φ0 x‖ ≤ s / 2 ∧ ‖C.φ1 x‖ ≤ s := norm_φ_le_half h hu hY1 x
  have j1 : ‖Jf Y (C.φ1 x) (C.a x)‖ ≤ 1 * 4 * s * 2 :=
    (norm_pairL_le _ _ _ _ _ _).trans (by gcongr)
  have j2 : ‖Jf Y (C.φ0 x) (C.a1 x)‖ ≤ 1 * 4 * (s / 2) * (16 * s) :=
    (norm_pairL_le _ _ _ _ _ _).trans (by gcongr)
  rw [Curve.Vc, norm_mul, norm_mul, norm_I, norm_ofNat]
  calc _ ≤ 2 * 1 * (1 * 4 * s * 2 + 1 * 4 * (s / 2) * (16 * s)) := by
        gcongr; exact (norm_add_le _ _).trans (add_le_add j1 j2)
    _ ≤ 2 * 1 * (1 * 4 * s * 2 + 1 * 4 * (s / 2) * (16 * (1 / 4))) := by gcongr
    _ ≤ _ := by nlinarith [Real.pi_gt_three]

theorem norm_A_sub_le (hY1 : 1 ≤ Y) {x : ℝ} (hs : S * Real.exp (-2 * Y * x) ≤ 1 / 4) (k : ℂ)
    (hk : -Y < k.im) : ‖(mkCurve h hu).A x k hk - 1‖ ≤
      (Y + k.im)⁻¹ * Real.pi * (S * Real.exp (-2 * Y * x)) * 2 := by
  obtain ⟨ha, -⟩ := norm_a_le h hu hY1 hs
  obtain ⟨h0, -⟩ := norm_φ_le_half h hu hY1 x
  rw [Curve.A, add_sub_cancel_left]
  have h2 : 0 < Y + k.im := by linarith
  have h3 : 0 ≤ S * Real.exp (-2 * Y * x) := mul_nonneg h.nonneg (Real.exp_pos _).le
  calc _ ≤ (Y + k.im)⁻¹ * 4 * (S * Real.exp (-2 * Y * x) / 2) * 2 :=
        (norm_pairL_le _ _ _ _ _ _).trans (by gcongr)
    _ = (Y + k.im)⁻¹ * 2 * (S * Real.exp (-2 * Y * x)) * 2 := by ring
    _ ≤ _ := by gcongr; linarith [Real.pi_gt_three]

end estimates

end RapidDecay
