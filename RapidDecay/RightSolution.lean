module

public import RapidDecay.MarchenkoCurve
public import RapidDecay.LineFactor

/-!
# Solution of the factorization problem and the potential

For scattering data with `b = O(|k|^{-3})` in strips the factorization problem with `ε = 1` has a
solution `α_x`, `γ_x` for every `x`, and `α'' + 2ik α' = V α` for a continuous function `V`, which is
estimated from the right by the values of `b/w` on any line `Im k = Y`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate BoundedContinuousFunction
open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

variable {w b : ℂ → ℂ} {K : Finset ℝ}

/-- `|b/w| ≤ S (1+|k|)^{-4}` on the line `Im k = Y`. -/
def LineBound (w b : ℂ → ℂ) (Y S : ℝ) : Prop :=
  ∀ u : ℝ, ‖b (ln Y u) / w (ln Y u)‖ ≤ S * ((1 + ‖ln Y u‖) ^ 4)⁻¹

theorem ScatData.exists_lineBound (h : ScatData w b K) (hb : StripDecay b) {Y : ℝ} (hY : 0 < Y)
    (hK : ∀ κ ∈ K, κ < Y) : ∃ S, LineBound w b Y S := by
  obtain ⟨C, hC⟩ := h.ratio_bound hb hY hK Y
  exact ⟨C, fun u => hC _ (by simp [strip])⟩

theorem mrc_eq (w b : ℂ → ℂ) (x : ℝ) (k : ℂ) :
    mrc w b x k = mrc w b 0 k * cexp (2 * I * k * x) := by simp [mrc]

theorem ScatData.psiB (h : ScatData w b K) (hb : StripDecay b) {Y S : ℝ} (hY : 0 < Y)
    (hK : ∀ κ ∈ K, κ < Y) (hS : LineBound w b Y S) : PsiB Y S fun u => mrc w b 0 (ln Y u) := by
  refine ⟨(h.mult hb hY hK 0).continuous_line le_rfl, fun u => ?_⟩
  have h1 : ‖(I / (2 * Real.pi) : ℂ)‖ ≤ 1 := by
    rw [norm_div, norm_I, norm_mul, norm_real, norm_ofNat, Real.norm_of_nonneg Real.pi_pos.le,
      div_le_one (by have := Real.pi_pos; positivity)]
    linarith [Real.pi_gt_three]
  rw [mrc, norm_mul, norm_mul]
  simp only [ofReal_zero, mul_zero, Complex.exp_zero, norm_one, mul_one]
  calc _ ≤ 1 * ‖b (ln Y u) / w (ln Y u)‖ := by gcongr
    _ ≤ _ := by rw [one_mul]; exact hS u

/-- The integrand of the Marchenko operator. -/
theorem integrand_eq {Y : ℝ} [hY : Fact (0 < Y)] (κ : ℝ → ℂ) {φ : ℝ →ᵇ ℂ} {m : ℂ → ℂ}
    (hφ : ∀ u, φ u = (((1 + |u|) * √(1 + |u|) : ℝ) : ℂ) * m (ln Y u)) (g : KY Y →ᵇ ℂ) :
    pairInt κ φ g = ∫ u, m (ln Y u) * g (pt Y u) * κ u := by
  unfold pairInt
  congr 1; ext u
  rw [hφ]
  have : (((1 + |u|) * √(1 + |u|) : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < (1 + |u|) * √(1 + |u|) := by positivity
    exact_mod_cast this.ne'
  rw [ofReal_inv]; field_simp

theorem pc_zero (w b : ℂ → ℂ) (Y x u : ℝ) : pc Y (fun u => mrc w b 0 (ln Y u)) 0 x u =
    (((1 + |u|) * √(1 + |u|) : ℝ) : ℂ) * mrc w b x (ln Y u) := by
  rw [mrc_eq w b x]; simp only [pc, pow_zero, mul_one]; ring

/-- A solution of the operator equation gives a solution on all higher lines. -/
theorem ScatData.lineSol_of_op (h : ScatData w b K) (hb : StripDecay b) {Y : ℝ}
    [hY : Fact (0 < Y)] (hK : ∀ κ ∈ K, κ < Y) {x : ℝ} {φ : ℝ →ᵇ ℂ}
    (hφ : ∀ u, φ u = (((1 + |u|) * √(1 + |u|) : ℝ) : ℂ) * mrc w b x (ln Y u)) {ε : ℂ} {g : KY Y →ᵇ ℂ}
    (hg : g = ε • (1 : KY Y →ᵇ ℂ) + Tm φ g) :
    ∃ α, LineSol Y (mrc w b x) ε α ∧ ∀ u, α (ln Y u) = g (pt Y u) := by
  refine (h.mult hb hY.out hK x).extend hY.out (g := fun u => g (pt Y u))
    (g.continuous.comp continuous_pt) (M := ‖g‖) (fun u => g.norm_coe_le_norm _) fun v => ?_
  have e := congrArg (fun f : KY Y →ᵇ ℂ => f (pt Y v)) hg
  simp only [add_apply, smul_apply, one_XY, Tm_apply, smul_eq_mul, mul_one] at e
  rw [e, integrand_eq _ hφ]
  congr 2; ext u; rw [ker_pt]

theorem ScatData.unit_op (h : ScatData w b K) (hb : StripDecay b) {Y S : ℝ}
    [hY : Fact (0 < Y)] (hK : ∀ κ ∈ K, κ < Y) (hS : LineBound w b Y S) (x : ℝ) :
    IsUnit (1 - (Tm (Pc (h.psiB hb hY.out hK hS) 0 (by omega) x) :
      (KY Y →ᵇ ℂ) →L[ℂ] (KY Y →ᵇ ℂ))) := by
  refine isUnit_one_sub_Tm _ fun g hg => ?_
  set φ := Pc (h.psiB hb hY.out hK hS) 0 (by omega) x
  obtain ⟨α, hα, hαg⟩ := h.lineSol_of_op hb hK (φ := φ) (x := x) (ε := 0) (g := g)
    (fun u => pc_zero w b Y x u) (by rw [zero_smul, zero_add, hg])
  have h0 := hα.eq_zero h hb hY.out hK
  rw [← hg]
  ext z
  rw [Tm_apply, pairInt]
  simp [← hαg, h0]

/-- The potential in terms of the solution on the line `Im k = Y`. -/
theorem vc_formula {Y : ℝ} [hY : Fact (0 < Y)] (C : Curve Y) (x : ℝ) {m : ℂ → ℂ}
    (hφ : ∀ u, C.φ0 x u = (((1 + |u|) * √(1 + |u|) : ℝ) : ℂ) * m (ln Y u)) :
    C.Vc x = 2 * I * ∫ u, m (ln Y u) *
      (2 * I * ln Y u * (if hk : -Y < (ln Y u).im then C.A x (ln Y u) hk else 0) +
        if hk : -Y < (ln Y u).im then C.A1 x (ln Y u) hk else 0) := by
  have ea : ∀ v, C.a x (pt Y v) = C.A x (ln Y v) (ln_im_gt v) := fun v => by
    have e := congrArg (fun f : KY Y →ᵇ ℂ => f (pt Y v)) (C.a_eq x)
    simp only [add_apply, one_XY, Tm_pt] at e; exact e
  have ea1 : ∀ v, C.a1 x (pt Y v) = C.A1 x (ln Y v) (ln_im_gt v) := fun v => by
    have e := congrArg (fun f : KY Y →ᵇ ℂ => f (pt Y v)) (C.a1_eq x)
    simp only [add_apply, Tm_pt] at e; exact e
  rw [Curve.Vc, Jf, pairL_apply, pairL_apply, pairInt, pairInt,
    ← integral_add (integrable_pairInt continuous_const (M := 1) (by simp) _ _)
      (integrable_pairInt continuous_const (M := 1) (by simp) _ _)]
  congr 2; ext u
  have : (((1 + |u|) * √(1 + |u|) : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < (1 + |u|) * √(1 + |u|) := by positivity
    exact_mod_cast this.ne'
  simp only [ln_im_gt u, dite_eq_left]
  rw [← ea, ← ea1, C.m1, hφ, ofReal_inv]
  field_simp

/-- The solution obtained on the line `Im k = Y`. -/
theorem ScatData.line_solution (h : ScatData w b K) (hb : StripDecay b) {Y S : ℝ} (hY1 : 1 ≤ Y)
    (hK : ∀ κ ∈ K, κ < Y) (hS : LineBound w b Y S) :
    ∃ (V : ℝ → ℂ) (A A1 : ℝ → ℂ → ℂ), Continuous V ∧
      (∀ x k, -Y < k.im → HasDerivAt (fun x => A x k) (A1 x k) x ∧
        HasDerivAt (fun x => A1 x k) (V x * A x k - 2 * I * k * A1 x k) x) ∧
      (∀ x, ∃ α γ, FP w b x 1 α γ ∧ ∀ k, -Y < k.im → α k = A x k) ∧
      (∀ x, V x = 2 * I * ∫ u, mrc w b x (ln Y u) *
        (2 * I * ln Y u * A x (ln Y u) + A1 x (ln Y u))) ∧
      ∀ x, S * Real.exp (-2 * Y * x) ≤ 1 / 4 →
        ‖V x‖ ≤ 16 * Real.pi * (S * Real.exp (-2 * Y * x)) ∧ ∀ k, -Y < k.im →
          ‖A x k - 1‖ ≤ (Y + k.im)⁻¹ * Real.pi * (S * Real.exp (-2 * Y * x)) * 2 := by
  have hY : Fact (0 < Y) := ⟨by linarith⟩
  have hψ := h.psiB hb hY.out hK hS
  have hu := h.unit_op hb hK hS
  set C := mkCurve hψ hu
  refine ⟨C.Vc, fun x k => if hk : -Y < k.im then C.A x k hk else 0,
    fun x k => if hk : -Y < k.im then C.A1 x k hk else 0, C.continuous_Vc, ?_, ?_, ?_, ?_⟩
  · intro x k hk
    simp only [hk, dite_eq_left]
    exact ⟨C.hasDerivAt_A x k hk, C.hasDerivAt_A1 x k hk⟩
  · intro x
    have hφ : ∀ u, C.φ0 x u = (((1 + |u|) * √(1 + |u|) : ℝ) : ℂ) * mrc w b x (ln Y u) :=
      fun u => pc_zero w b Y x u
    obtain ⟨α, hα, hαg⟩ := h.lineSol_of_op hb hK (ε := 1) (g := C.a x) hφ
      (by rw [one_smul]; exact C.a_eq x)
    obtain ⟨γ, hγ⟩ := hα.fp h hb hY.out hK
    refine ⟨α, γ, hγ, fun k hk => ?_⟩
    simp only [hk, dite_eq_left]
    rw [hα.eq Y le_rfl k hk, Curve.A, ellk, pairL_apply, integrand_eq _ hφ]
    simp only [cT, hαg, kerk]
  · exact fun x => vc_formula C x fun u => pc_zero w b Y x u
  · intro x hs
    refine ⟨norm_Vc_le hψ hu hY1 hs, fun k hk => ?_⟩
    simp only [hk, dite_eq_left]
    exact norm_A_sub_le hψ hu hY1 hs k hk

/-- The solution of a factorization problem does not vanish at large real points. -/
theorem FP.exists_ne_zero {x : ℝ} {α γ : ℂ → ℂ} (h : FP w b x 1 α γ) :
    ∃ u : ℝ, u ≠ 0 ∧ α u ≠ 0 ∧ γ u ≠ 0 := by
  obtain ⟨R, C, hb⟩ := h.bound
  set u := max R (max C 0 + 1)
  have h1 : max C 0 + 1 ≤ u := le_max_right _ _
  have h0 : 0 < u := by linarith [le_max_right C 0]
  have hu : ‖(u : ℂ)‖ = u := by rw [norm_real, Real.norm_of_nonneg h0.le]
  obtain ⟨b1, b2⟩ := hb u (by simp) (by rw [hu]; exact le_max_left _ _)
  have h2 : C / ‖(u : ℂ)‖ < 1 := by
    rw [hu, div_lt_one h0]; linarith [le_max_left C 0]
  refine ⟨u, h0.ne', fun h3 => ?_, fun h3 => ?_⟩
  · rw [h3, zero_sub, norm_neg, norm_one] at b1; linarith
  · rw [h3, zero_sub, norm_neg, norm_one] at b2; linarith

/-- The potential is determined by the solutions. -/
theorem eq_of_ode {A A' A1 A1' : ℝ → ℂ} {q q' c : ℂ} {x : ℝ} (hA : ∀ x, A x = A' x)
    (h1 : ∀ x, HasDerivAt A (A1 x) x) (h1' : ∀ x, HasDerivAt A' (A1' x) x)
    (h2 : HasDerivAt A1 (q * A x - c * A1 x) x) (h2' : HasDerivAt A1' (q' * A' x - c * A1' x) x)
    (h0 : A x ≠ 0) : q = q' := by
  have e : A = A' := funext hA
  subst e
  have e1 : A1 = A1' := funext fun x => (h1 x).unique (h1' x)
  subst e1
  have := h2.unique h2'
  exact mul_right_cancel₀ h0 (by linear_combination this)

/-- A height above all points of `K`. -/
def topY (K : Finset ℝ) : ℝ := 1 + ∑ κ ∈ K, |κ|

theorem one_le_topY (K : Finset ℝ) : 1 ≤ topY K :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem lt_topY {κ : ℝ} (hκ : κ ∈ K) : κ < topY K := by
  have := Finset.single_le_sum (f := fun κ : ℝ => |κ|) (fun _ _ => abs_nonneg _) hκ
  have h1 := le_abs_self κ
  unfold topY; linarith

/-- The solution of the inverse problem from the right. -/
theorem ScatData.exists_right (h : ScatData w b K) (hb : StripDecay b) :
    ∃ (V : ℝ → ℂ) (α α1 γ : ℝ → ℂ → ℂ), Continuous V ∧ (∀ x, conj (V x) = V x) ∧
      (∀ x, FP w b x 1 (α x) (γ x)) ∧
      (∀ x k, -1 < k.im → HasDerivAt (fun x => α x k) (α1 x k) x ∧
        HasDerivAt (fun x => α1 x k) (V x * α x k - 2 * I * k * α1 x k) x) ∧
      (∀ k : ℂ, -1 < k.im → Tendsto (fun x => α x k) atTop (𝓝 1)) ∧
      ∀ Y S, topY K ≤ Y → LineBound w b Y S → ∀ x, S * Real.exp (-2 * Y * x) ≤ 1 / 4 →
        ‖V x‖ ≤ 16 * Real.pi * (S * Real.exp (-2 * Y * x)) := by
  have key : ∀ Y S, topY K ≤ Y → LineBound w b Y S → _ := fun Y S hY hS =>
    h.line_solution hb ((one_le_topY K).trans hY) (fun κ hκ => (lt_topY hκ).trans_le hY) hS
  have h1 := one_le_topY K
  obtain ⟨S₀, hS₀⟩ := h.exists_lineBound hb (Y := topY K) (by linarith) fun κ hκ => lt_topY hκ
  obtain ⟨V, A, A1, hV, hd, hfp, -, hest⟩ := key _ _ le_rfl hS₀
  choose α γ hαγ hαA using hfp
  have hd' : ∀ x k, -1 < k.im → HasDerivAt (fun x => α x k) (A1 x k) x ∧
      HasDerivAt (fun x => A1 x k) (V x * α x k - 2 * I * k * A1 x k) x := by
    intro x k hk
    have hk' : -topY K < k.im := by linarith
    have e : (fun x => α x k) = fun x => A x k := funext fun x => hαA x k hk'
    rw [e, hαA x k hk']
    exact hd x k hk'
  refine ⟨V, α, A1, γ, hV, fun x => ?_, hαγ, hd', fun k hk => ?_, fun Y S hY hS x hs => ?_⟩
  · obtain ⟨u, -, hu, -⟩ := (hαγ x).exists_ne_zero
    have hs : ∀ x, α x (-u) = conj (α x u) := fun x => by
      have := (FP.conj h (hαγ x) u).1; rwa [conj_ofReal] at this
    refine eq_of_ode (A := fun x => conj (α x u)) (A' := fun x => α x (-u))
      (A1 := fun x => conj (A1 x u)) (c := 2 * I * (-u)) (fun x => (hs x).symm)
      (fun x => (hd' x u (by simp)).1.star) (fun x => (hd' x (-u) (by simp)).1) ?_
      (hd' x (-u) (by simp)).2 (by simpa using hu)
    refine (hd' x u (by simp)).2.star.congr_deriv ?_
    simp [mul_comm]
  · have hk' : -topY K < k.im := by linarith
    have ht : Tendsto (fun x : ℝ => S₀ * Real.exp (-2 * topY K * x)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun x : ℝ => -2 * topY K * x) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (by linarith)
      simpa using (Real.tendsto_exp_atBot.comp h2).const_mul S₀
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have ht2 : Tendsto (fun x : ℝ => (topY K + k.im)⁻¹ * Real.pi *
        (S₀ * Real.exp (-2 * topY K * x)) * 2) atTop (𝓝 0) := by
      simpa using (ht.const_mul ((topY K + k.im)⁻¹ * Real.pi)).mul_const 2
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht2
    filter_upwards [ht.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4)] with x hx
    rw [hαA x k hk']
    exact (hest x hx).2 k hk'
  · obtain ⟨V', B, B1, -, hd2, hfp2, -, hest2⟩ := key Y S hY hS
    have e : V x = V' x := by
      obtain ⟨u, -, hu, -⟩ := (hαγ x).exists_ne_zero
      refine eq_of_ode (A := fun x => α x u) (A' := fun x => B x u) (c := 2 * I * u)
        (fun x => ?_) (fun x => (hd' x u (by simp)).1)
        (fun x => (hd2 x u (by simp; linarith)).1) (hd' x u (by simp)).2
        (hd2 x u (by simp; linarith)).2 hu
      obtain ⟨α', γ', h2, h3⟩ := hfp2 x
      rw [← h3 u (by simp; linarith), (FP.unique h (hαγ x) h2).1]
    rw [e]
    exact (hest2 x hs).1

end RapidDecay
