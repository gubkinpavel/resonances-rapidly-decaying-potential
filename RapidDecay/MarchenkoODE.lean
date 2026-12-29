module

public import RapidDecay.MarchenkoOp

/-!
# The differential equation for the solution of the Marchenko equation

Let `φ_x(u) = ω(u) m(k') e^{2ik'x}`. The solution `a_x = (1 - T φ_x)⁻¹ 1` is twice differentiable in
`x`, and `a'' + 2ik a' = V a` with `V = 2i ∂_x ∫ m e^{2ik'x} a_x`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set
open scoped BoundedContinuousFunction

namespace RapidDecay

variable {Y : ℝ} [hY : Fact (0 < Y)]

/-- The space of continuous functions on `KY Y`. -/
abbrev XY (Y : ℝ) : Type := KY Y →ᵇ ℂ

omit hY in
theorem one_XY (z : KY Y) : (1 : XY Y) z = 1 := rfl

/-- A curve of multipliers `φ₀ = ω(u) m e^{2ik'x}` and its first two derivatives, for which the
Marchenko equation is solvable. -/
structure Curve (Y : ℝ) [hY : Fact (0 < Y)] where
  φ0 : ℝ → ℝ →ᵇ ℂ
  φ1 : ℝ → ℝ →ᵇ ℂ
  φ2 : ℝ → ℝ →ᵇ ℂ
  d0 : ∀ x, HasDerivAt φ0 (φ1 x) x
  d1 : ∀ x, HasDerivAt φ1 (φ2 x) x
  m1 : ∀ x u, φ1 x u = 2 * I * ln Y u * φ0 x u
  m2 : ∀ x u, φ2 x u = 2 * I * ln Y u * φ1 x u
  unit : ∀ x, IsUnit (1 - (Tm (φ0 x) : (KY Y →ᵇ ℂ) →L[ℂ] (KY Y →ᵇ ℂ)))

/-- The derivative of a bilinear expression. -/
theorem hasDerivAt_bil {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (B : E →L[ℂ] F →L[ℂ] G) {u : ℝ → E} {v : ℝ → F} {u' : E} {v' : F} {x : ℝ}
    (hu : HasDerivAt u u' x) (hv : HasDerivAt v v' x) :
    HasDerivAt (fun x => B (u x) (v x)) (B u' (v x) + B (u x) v') x := by
  have := (B.bilinearRestrictScalars ℝ ℝ).hasDerivAt_of_bilinear (fun _ => hu) fun _ => hv
  rw [add_comm]; exact this

theorem hasDerivAt_clm {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G] (B : E →L[ℂ] G) {u : ℝ → E} {u' : E} {x : ℝ}
    (hu : HasDerivAt u u' x) : HasDerivAt (fun x => B (u x)) (B u') x :=
  (B.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x hu

theorem hasDerivAt_inverse {R : Type*} [NormedRing R] [HasSummableGeomSeries R] [NormedAlgebra ℝ R]
    {f : ℝ → R} {f' : R} {x : ℝ} (hf : HasDerivAt f f' x) (hu : IsUnit (f x)) :
    HasDerivAt (fun x => Ring.inverse (f x)) (-(Ring.inverse (f x) * f' * Ring.inverse (f x))) x := by
  obtain ⟨U, hU⟩ := hu
  have h2 := hasFDerivAt_ringInverse (𝕜 := ℝ) U
  rw [hU] at h2
  refine (h2.comp_hasDerivAt x hf).congr_deriv ?_
  rw [← hU, Ring.inverse_unit]; simp

/-- The kernel `1/(k'+k)`. -/
def kerk (Y : ℝ) (k : ℂ) (u : ℝ) : ℂ := (ln Y u + k)⁻¹

omit hY in
theorem continuous_kerk {k : ℂ} (hk : -Y < k.im) : Continuous (kerk Y k) :=
  ((continuous_ln Y).add continuous_const).inv₀ (ln_add_ne hk)

omit hY in
theorem norm_kerk_le {k : ℂ} (hk : -Y < k.im) (u : ℝ) : ‖kerk Y k u‖ ≤ (Y + k.im)⁻¹ :=
  norm_inv_ln_add_le (by linarith) le_rfl u

/-- The functional `ℓ_k(φ) g = ∫ ω(u)⁻¹ φ g / (k + k')`. -/
def ellk (Y : ℝ) [hY : Fact (0 < Y)] (k : ℂ) (hk : -Y < k.im) :
    (ℝ →ᵇ ℂ) →L[ℂ] (KY Y →ᵇ ℂ) →L[ℂ] ℂ :=
  pairL (kerk Y k) (continuous_kerk hk) _ (norm_kerk_le hk)

/-- The functional `J(φ) g = ∫ ω(u)⁻¹ φ g`. -/
def Jf (Y : ℝ) [hY : Fact (0 < Y)] : (ℝ →ᵇ ℂ) →L[ℂ] (KY Y →ᵇ ℂ) →L[ℂ] ℂ :=
  pairL (fun _ => 1) continuous_const 1 (by simp)

theorem ln_im_gt (v : ℝ) : -Y < (ln Y v).im := by rw [ln_im]; linarith [hY.out]

theorem Tm_pt (φ : ℝ →ᵇ ℂ) (g : KY Y →ᵇ ℂ) (v : ℝ) :
    Tm φ g (pt Y v) = ellk Y (ln Y v) (ln_im_gt v) φ g := by
  rw [Tm_apply, ellk, pairL_apply]
  congr 1; ext u; exact ker_pt v u

/-- `2ik/(k+k') + 2ik'/(k+k') = 2i`. -/
theorem ellk_mul {k : ℂ} (hk : -Y < k.im) {φ ψ : ℝ →ᵇ ℂ} (h : ∀ u, ψ u = 2 * I * ln Y u * φ u)
    (g : KY Y →ᵇ ℂ) :
    2 * I * k * ellk Y k hk φ g = 2 * I * Jf Y φ g - ellk Y k hk ψ g := by
  simp only [ellk, Jf, pairL_apply, pairInt]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub]
  · congr 1; ext u
    have := ln_add_ne hk u
    rw [h]; simp only [kerk]; field_simp; ring
  · exact (integrable_pairInt continuous_const (M := 1) (by simp) φ g).const_mul _
  · exact integrable_pairInt (continuous_kerk hk) (norm_kerk_le hk) ψ g

theorem pairInt_move (κ : ℝ → ℂ) {φ ψ : ℝ →ᵇ ℂ} (h : ∀ u, ψ u = 2 * I * ln Y u * φ u)
    {g g' : KY Y →ᵇ ℂ} (hg : ∀ u, g' (pt Y u) = 2 * I * ln Y u * g (pt Y u)) :
    pairInt κ φ g' = pairInt κ ψ g := by
  unfold pairInt; congr 1; ext u; rw [h, hg]; ring

namespace Curve

variable (C : Curve Y)

/-- The inverse operator. -/
def Ri (x : ℝ) : (KY Y →ᵇ ℂ) →L[ℂ] (KY Y →ᵇ ℂ) := Ring.inverse (1 - Tm (C.φ0 x))

/-- The solution of the Marchenko equation. -/
def a (x : ℝ) : KY Y →ᵇ ℂ := C.Ri x 1

/-- The first derivative of `a`. -/
def a1 (x : ℝ) : KY Y →ᵇ ℂ := C.Ri x (Tm (C.φ1 x) (C.a x))

/-- The second derivative of `a`. -/
def a2 (x : ℝ) : KY Y →ᵇ ℂ := deriv C.a1 x

/-- The potential (complex-valued at this stage). -/
def Vc (x : ℝ) : ℂ := 2 * I * (Jf Y (C.φ1 x) (C.a x) + Jf Y (C.φ0 x) (C.a1 x))

theorem Ri_spec (x : ℝ) (g : KY Y →ᵇ ℂ) : C.Ri x g = g + Tm (C.φ0 x) (C.Ri x g) := by
  have h := Ring.mul_inverse_cancel _ (C.unit x)
  have h1 := congrArg (fun S : (KY Y →ᵇ ℂ) →L[ℂ] (KY Y →ᵇ ℂ) => S g) h
  have h2 : C.Ri x g - Tm (C.φ0 x) (C.Ri x g) = g := h1
  exact sub_eq_iff_eq_add.1 h2

theorem Ri_unique (x : ℝ) {g f : KY Y →ᵇ ℂ} (h : f = g + Tm (C.φ0 x) f) : f = C.Ri x g := by
  have h1 := congrArg (fun S : (KY Y →ᵇ ℂ) →L[ℂ] (KY Y →ᵇ ℂ) => S f)
    (Ring.inverse_mul_cancel _ (C.unit x))
  have h2 : C.Ri x (f - Tm (C.φ0 x) f) = f := h1
  rw [← h2, sub_eq_iff_eq_add.2 h]

theorem hasDerivAt_Ri (x : ℝ) :
    HasDerivAt C.Ri (C.Ri x * Tm (C.φ1 x) * C.Ri x) x := by
  have h1 : HasDerivAt (fun x => 1 - (Tm (C.φ0 x) : (KY Y →ᵇ ℂ) →L[ℂ] (KY Y →ᵇ ℂ)))
      (-Tm (C.φ1 x)) x := by
    simpa using (hasDerivAt_clm (G := XY Y →L[ℂ] XY Y) Tm (C.d0 x)).const_sub 1
  have h2 := hasDerivAt_inverse (R := XY Y →L[ℂ] XY Y) h1 (C.unit x)
  have h3 : -(C.Ri x * -Tm (C.φ1 x) * C.Ri x) = C.Ri x * Tm (C.φ1 x) * C.Ri x := by
    refine ContinuousLinearMap.ext fun g => ?_
    show -(C.Ri x (-(Tm (C.φ1 x) (C.Ri x g)))) = C.Ri x (Tm (C.φ1 x) (C.Ri x g))
    rw [map_neg, neg_neg]
  rw [← h3]
  exact h2

theorem hasDerivAt_a (x : ℝ) : HasDerivAt C.a (C.a1 x) x := by
  have := hasDerivAt_bil (E := XY Y →L[ℂ] XY Y) (F := XY Y) (G := XY Y)
    (ContinuousLinearMap.id ℂ (XY Y →L[ℂ] XY Y))
    (C.hasDerivAt_Ri x) (hasDerivAt_const x (1 : KY Y →ᵇ ℂ))
  refine this.congr_deriv ?_
  simp [a1, a]

theorem hasDerivAt_a1 (x : ℝ) : HasDerivAt C.a1 (C.a2 x) x := by
  have := hasDerivAt_bil (E := XY Y →L[ℂ] XY Y) (F := XY Y) (G := XY Y)
    (ContinuousLinearMap.id ℂ (XY Y →L[ℂ] XY Y))
    (C.hasDerivAt_Ri x) (hasDerivAt_bil (F := XY Y) (G := XY Y) Tm (C.d1 x) (C.hasDerivAt_a x))
  exact this.differentiableAt.hasDerivAt

theorem a_eq (x : ℝ) : C.a x = 1 + Tm (C.φ0 x) (C.a x) := C.Ri_spec x 1

theorem a1_eq (x : ℝ) : C.a1 x = Tm (C.φ1 x) (C.a x) + Tm (C.φ0 x) (C.a1 x) := C.Ri_spec x _

theorem a2_eq (x : ℝ) : C.a2 x = Tm (C.φ2 x) (C.a x) + 2 • Tm (C.φ1 x) (C.a1 x) +
    Tm (C.φ0 x) (C.a2 x) := by
  have h1 := (hasDerivAt_bil Tm (C.d1 x) (C.hasDerivAt_a x)).add
    (hasDerivAt_bil Tm (C.d0 x) (C.hasDerivAt_a1 x))
  have h2 := C.hasDerivAt_a1 x
  have h3 : C.a1 = fun x => Tm (C.φ1 x) (C.a x) + Tm (C.φ0 x) (C.a1 x) := funext C.a1_eq
  rw [h3] at h2
  refine (h2.unique h1).trans ?_
  rw [two_smul]; abel

/-- The function `V a = a'' + 2ik a'`. -/
theorem key (x : ℝ) : C.Vc x • (1 : KY Y →ᵇ ℂ) + Tm (C.φ1 x) (C.a1 x) + Tm (C.φ0 x) (C.a2 x) =
    C.Vc x • C.a x := by
  set E := C.Vc x • (1 : KY Y →ᵇ ℂ) + Tm (C.φ1 x) (C.a1 x) + Tm (C.φ0 x) (C.a2 x)
  have h1 : ∀ v, E (pt Y v) = C.a2 x (pt Y v) + 2 * I * ln Y v * C.a1 x (pt Y v) := by
    intro v
    have e1 := congrArg (fun f : KY Y →ᵇ ℂ => f (pt Y v)) (C.a1_eq x)
    have e2 := congrArg (fun f : KY Y →ᵇ ℂ => f (pt Y v)) (C.a2_eq x)
    have e3 := ellk_mul (ln_im_gt v) (C.m2 x) (C.a x)
    have e4 := ellk_mul (ln_im_gt v) (C.m1 x) (C.a1 x)
    simp only [add_apply, smul_apply, Tm_pt] at e1 e2
    have e5 : E (pt Y v) = C.Vc x + ellk Y (ln Y v) (ln_im_gt v) (C.φ1 x) (C.a1 x) +
        ellk Y (ln Y v) (ln_im_gt v) (C.φ0 x) (C.a2 x) := by
      simp only [E, add_apply, smul_apply, Tm_pt, one_XY, smul_eq_mul,
        mul_one]
    rw [e5, e2, e1, Vc]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    linear_combination -e3 - e4
  have h2 : Tm (C.φ0 x) E = Tm (C.φ1 x) (C.a1 x) + Tm (C.φ0 x) (C.a2 x) := by
    ext z
    rw [add_apply]
    simp only [Tm_apply, pairInt]
    rw [← integral_add (integrable_pairInt (continuous_ker_right z) (norm_ker_le z) _ _)
      (integrable_pairInt (continuous_ker_right z) (norm_ker_le z) _ _)]
    congr 1; ext u
    rw [h1, C.m1]; ring
  have h3 : E = C.Vc x • (1 : KY Y →ᵇ ℂ) + Tm (C.φ0 x) E := by rw [h2, ← add_assoc]
  rw [C.Ri_unique x h3, map_smul]; rfl

/-- The entire extension of the solution, for `Im k > -Y`. -/
def A (x : ℝ) (k : ℂ) (hk : -Y < k.im) : ℂ := 1 + ellk Y k hk (C.φ0 x) (C.a x)

/-- Its derivative in `x`. -/
def A1 (x : ℝ) (k : ℂ) (hk : -Y < k.im) : ℂ :=
  ellk Y k hk (C.φ1 x) (C.a x) + ellk Y k hk (C.φ0 x) (C.a1 x)

theorem hasDerivAt_A (x : ℝ) (k : ℂ) (hk : -Y < k.im) :
    HasDerivAt (fun x => C.A x k hk) (C.A1 x k hk) x :=
  (hasDerivAt_bil (ellk Y k hk) (C.d0 x) (C.hasDerivAt_a x)).const_add 1

/-- The equation `a'' + 2ik a' = V a`. -/
theorem hasDerivAt_A1 (x : ℝ) (k : ℂ) (hk : -Y < k.im) :
    HasDerivAt (fun x => C.A1 x k hk) (C.Vc x * C.A x k hk - 2 * I * k * C.A1 x k hk) x := by
  have h1 := (hasDerivAt_bil (ellk Y k hk) (C.d1 x) (C.hasDerivAt_a x)).add
    (hasDerivAt_bil (ellk Y k hk) (C.d0 x) (C.hasDerivAt_a1 x))
  refine h1.congr_deriv ?_
  have e3 := ellk_mul hk (C.m2 x) (C.a x)
  have e4 := ellk_mul hk (C.m1 x) (C.a1 x)
  have h2 : ellk Y k hk (C.φ0 x) (C.Vc x • C.a x) =
      ellk Y k hk (C.φ1 x) (C.a1 x) + ellk Y k hk (C.φ0 x) (C.a2 x) := by
    have h3 : ∀ v, (C.Vc x • C.a x) (pt Y v) =
        C.a2 x (pt Y v) + 2 * I * ln Y v * C.a1 x (pt Y v) := by
      intro v
      rw [← C.key x]
      have e1 := congrArg (fun f : KY Y →ᵇ ℂ => f (pt Y v)) (C.a1_eq x)
      have e2 := congrArg (fun f : KY Y →ᵇ ℂ => f (pt Y v)) (C.a2_eq x)
      have e3 := ellk_mul (ln_im_gt v) (C.m2 x) (C.a x)
      have e4 := ellk_mul (ln_im_gt v) (C.m1 x) (C.a1 x)
      simp only [add_apply, smul_apply, Tm_pt] at e1 e2 ⊢
      rw [e2, e1, Vc]
      simp only [nsmul_eq_mul, Nat.cast_ofNat, one_XY, smul_eq_mul]
      linear_combination -e3 - e4
    simp only [ellk, pairL_apply, pairInt]
    rw [← integral_add (integrable_pairInt (continuous_kerk hk) (norm_kerk_le hk) _ _)
      (integrable_pairInt (continuous_kerk hk) (norm_kerk_le hk) _ _)]
    congr 1; ext u
    rw [h3, C.m1]; ring
  rw [map_smul, smul_eq_mul] at h2
  simp only [A, A1, Vc] at *
  linear_combination e3 + e4 - h2

theorem continuous_Vc : Continuous C.Vc := by
  have h0 : Continuous C.φ0 := continuous_iff_continuousAt.2 fun x => (C.d0 x).continuousAt
  have h1 : Continuous C.φ1 := continuous_iff_continuousAt.2 fun x => (C.d1 x).continuousAt
  have h2 : Continuous C.a := continuous_iff_continuousAt.2 fun x => (C.hasDerivAt_a x).continuousAt
  have h3 : Continuous C.a1 :=
    continuous_iff_continuousAt.2 fun x => (C.hasDerivAt_a1 x).continuousAt
  have h4 : ∀ {f : ℝ → ℝ →ᵇ ℂ} {g : ℝ → KY Y →ᵇ ℂ}, Continuous f → Continuous g →
      Continuous fun x => Jf Y (f x) (g x) := fun hf hg =>
    ((Jf Y).continuous.comp hf).clm_apply hg
  exact continuous_const.mul ((h4 h1 h2).add (h4 h0 h3))

end Curve

end RapidDecay
