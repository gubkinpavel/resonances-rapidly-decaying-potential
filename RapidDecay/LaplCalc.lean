module

public import RapidDecay.InterpCut

/-!
# Calculation of Laplacians
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Complex Set Topology
open scoped ComplexConjugate

namespace RapidDecay

/-- The Laplacian of `g(α(Re k) + β(Im k))`. -/
theorem lapl_comp_sep {g g1 g2 α α1 α2 β β1 β2 : ℝ → ℝ} (hα : ∀ x, HasDerivAt α (α1 x) x)
    (hα1 : ∀ x, HasDerivAt α1 (α2 x) x) (hβ : ∀ x, HasDerivAt β (β1 x) x)
    (hβ1 : ∀ x, HasDerivAt β1 (β2 x) x)
    (hg : ∀ k : ℂ, HasDerivAt g (g1 (α k.re + β k.im)) (α k.re + β k.im))
    (hg1 : ∀ k : ℂ, HasDerivAt g1 (g2 (α k.re + β k.im)) (α k.re + β k.im)) (k : ℂ) :
    lapl (fun k => g (α k.re + β k.im)) k =
      g2 (α k.re + β k.im) * (α1 k.re ^ 2 + β1 k.im ^ 2) +
        g1 (α k.re + β k.im) * (α2 k.re + β2 k.im) := by
  have fα : ∀ {α α1 : ℝ → ℝ}, (∀ x, HasDerivAt α (α1 x) x) → ∀ k : ℂ,
      HasFDerivAt (fun k : ℂ => α k.re) (α1 k.re • reCLM) k := fun h k =>
    (h k.re).comp_hasFDerivAt k reCLM.hasFDerivAt
  have fβ : ∀ {α α1 : ℝ → ℝ}, (∀ x, HasDerivAt α (α1 x) x) → ∀ k : ℂ,
      HasFDerivAt (fun k : ℂ => α k.im) (α1 k.im • imCLM) k := fun h k =>
    (h k.im).comp_hasFDerivAt k imCLM.hasFDerivAt
  have fg : ∀ {g g1 : ℝ → ℝ}, (∀ k : ℂ, HasDerivAt g (g1 (α k.re + β k.im)) (α k.re + β k.im)) →
      ∀ k : ℂ, HasFDerivAt (fun k : ℂ => g (α k.re + β k.im))
        (g1 (α k.re + β k.im) • (α1 k.re • reCLM + β1 k.im • imCLM)) k := fun h k =>
    (h k).comp_hasFDerivAt k ((fα hα k).add (fβ hβ k))
  have e1 : Dv 1 (fun k => g (α k.re + β k.im)) =
      fun k => g1 (α k.re + β k.im) * α1 k.re := funext fun k => by
    rw [Dv, (fg hg k).fderiv]; simp
  have e2 : Dv I (fun k => g (α k.re + β k.im)) =
      fun k => g1 (α k.re + β k.im) * β1 k.im := funext fun k => by
    rw [Dv, (fg hg k).fderiv]; simp
  rw [lapl, e1, e2, Dv, Dv, ((fg hg1 k).fun_mul (fα hα1 k)).fderiv,
    ((fg hg1 k).fun_mul (fβ hβ1 k)).fderiv]
  simp
  ring

section

variable {f g : ℂ → ℝ}

theorem Dv_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : ℂ → F}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (v : ℂ) :
    Dv v (fun k => f k + g k) = fun k => Dv v f k + Dv v g k := funext fun k => by
  rw [Dv, ((hf k).hasFDerivAt.fun_add (hg k).hasFDerivAt).fderiv]; rfl

theorem lapl_add (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (k : ℂ) :
    lapl (fun k => f k + g k) k = lapl f k + lapl g k := by
  have d := fun {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) => hf.differentiable (by norm_num)
  have d1 := fun {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) v =>
    (Dv_contDiff (n := 2) (m := 1) hf le_rfl v).differentiable (by norm_num)
  simp only [lapl]
  rw [Dv_add (d hf) (d hg), Dv_add (d hf) (d hg), Dv_add (d1 hf 1) (d1 hg 1),
    Dv_add (d1 hf I) (d1 hg I)]
  ring

theorem lapl_const_mul (c : ℝ) (f : ℂ → ℝ) (k : ℂ) :
    lapl (fun k => c * f k) k = c * lapl f k := by
  have d : ∀ (f : ℂ → ℝ) (v : ℂ), Dv v (fun k => c * f k) = fun k => c * Dv v f k :=
    fun f v => funext fun k => by
      simp only [Dv]
      rw [show (fun k => c * f k) = c • f from rfl, fderiv_const_smul_field]
      rfl
  simp only [lapl, d]; ring

theorem lapl_zero (k : ℂ) : lapl (fun _ => 0) k = 0 := by
  have := lapl_const_mul 0 (fun _ => 0) k
  simpa using this

theorem lapl_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℝ} (hf : ∀ i, ContDiff ℝ 2 (f i)) (k : ℂ) :
    lapl (fun k => ∑ i ∈ s, f i k) k = ∑ i ∈ s, lapl (f i) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lapl_zero k
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [lapl_add (hf i) (ContDiff.sum fun i _ => hf i), ih]

end

theorem norm_sub_sq_sep (k ζ : ℂ) : ‖k - ζ‖ ^ 2 = (k.re - ζ.re) ^ 2 + (k.im - ζ.im) ^ 2 := by
  rw [← normSq_eq_norm_sq, normSq_apply]; simp; ring

theorem hasDerivAt_sq_sub (a x : ℝ) : HasDerivAt (fun x => (x - a) ^ 2) (2 * (x - a)) x := by
  simpa using ((hasDerivAt_id x).sub_const a).fun_pow 2

theorem hasDerivAt_two_sub (a x : ℝ) : HasDerivAt (fun x => 2 * (x - a)) 2 x := by
  simpa using ((hasDerivAt_id x).sub_const a).const_mul 2

/-- The Laplacian of a radial function. -/
theorem lapl_radial {g g1 g2 : ℝ → ℝ} (hg : ∀ t, 0 ≤ t → HasDerivAt g (g1 t) t)
    (hg1 : ∀ t, 0 ≤ t → HasDerivAt g1 (g2 t) t) (ζ k : ℂ) :
    lapl (fun k => g (‖k - ζ‖ ^ 2)) k =
      4 * (‖k - ζ‖ ^ 2 * g2 (‖k - ζ‖ ^ 2) + g1 (‖k - ζ‖ ^ 2)) := by
  simp only [norm_sub_sq_sep]
  rw [lapl_comp_sep (g := g) (g1 := g1) (g2 := g2) (α := fun x => (x - ζ.re) ^ 2)
    (β := fun x => (x - ζ.im) ^ 2) (hasDerivAt_sq_sub ζ.re) (hasDerivAt_two_sub ζ.re)
    (hasDerivAt_sq_sub ζ.im) (hasDerivAt_two_sub ζ.im) (fun k => hg _ (by positivity))
    fun k => hg1 _ (by positivity)]
  ring

/-- The Laplacian of a function of `Im k`. -/
theorem lapl_im {g g1 g2 : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g1 t) t)
    (hg1 : ∀ t, HasDerivAt g1 (g2 t) t) (k : ℂ) : lapl (fun k => g k.im) k = g2 k.im := by
  have := lapl_comp_sep (g := id) (g1 := fun _ => 1) (g2 := fun _ => 0) (α := fun _ => 0)
    (α1 := fun _ => 0) (α2 := fun _ => 0) (fun x => hasDerivAt_const x 0)
    (fun x => hasDerivAt_const x 0) hg hg1 (fun k => hasDerivAt_id _) (fun k => hasDerivAt_const _ _) k
  simpa using this

/-- The Laplacian of `log(1 + |k|²)`. -/
theorem lapl_log (k : ℂ) : lapl (fun k => Real.log (1 + ‖k‖ ^ 2)) k = 4 * ((1 + ‖k‖ ^ 2) ^ 2)⁻¹ := by
  have h := lapl_radial (g := fun t => Real.log (1 + t)) (g1 := fun t => (1 + t)⁻¹)
    (g2 := fun t => -((1 + t) ^ 2)⁻¹) (fun t ht => by
      have := ((hasDerivAt_id t).const_add 1).log (by simp only [id]; positivity)
      simpa using this) (fun t ht => by
      have := ((hasDerivAt_id t).const_add 1).fun_inv (by simp only [id]; positivity)
      simpa [neg_div] using this) 0 k
  simp only [sub_zero] at h
  rw [h]
  have : (0 : ℝ) < 1 + ‖k‖ ^ 2 := by positivity
  field_simp; ring

theorem log_contDiff : ContDiff ℝ 2 fun k : ℂ => Real.log (1 + ‖k‖ ^ 2) :=
  ContDiff.log (contDiff_const.add (contDiff_norm_sq ℝ)) fun k => by positivity

/-- The Laplacian of `(1 + y²)^{σ/2}`. -/
theorem lapl_pow (σ : ℝ) (k : ℂ) : lapl (fun k => (1 + k.im ^ 2) ^ (σ / 2)) k =
    σ * (1 + (σ - 1) * k.im ^ 2) * (1 + k.im ^ 2) ^ (σ / 2 - 2) := by
  have b : ∀ t : ℝ, HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * t) t := fun t => by
    simpa using (hasDerivAt_pow 2 t).const_add 1
  have h := lapl_im (g := fun t => (1 + t ^ 2) ^ (σ / 2))
    (g1 := fun t => σ * t * (1 + t ^ 2) ^ (σ / 2 - 1))
    (g2 := fun t => σ * (1 + (σ - 1) * t ^ 2) * (1 + t ^ 2) ^ (σ / 2 - 2)) (fun t => by
      have := (b t).rpow_const (p := σ / 2) (.inl (by positivity))
      refine this.congr_deriv ?_
      ring) (fun t => by
      have h1 := (b t).rpow_const (p := σ / 2 - 1) (.inl (by positivity))
      have h2 := ((hasDerivAt_id t).const_mul σ).mul h1
      refine (h2.congr_of_eventuallyEq (.of_forall fun t => rfl)).congr_deriv ?_
      have p : (0 : ℝ) < 1 + t ^ 2 := by positivity
      have e : (1 + t ^ 2) ^ (σ / 2 - 1) = (1 + t ^ 2) ^ (σ / 2 - 2) * (1 + t ^ 2) := by
        conv_rhs => rw [← Real.rpow_add_one p.ne']
        congr 1; ring
      simp only [id]
      rw [show σ / 2 - 1 - 1 = σ / 2 - 2 by ring, e]; ring) k
  exact h

theorem pow_contDiff (σ : ℝ) : ContDiff ℝ 2 fun k : ℂ => (1 + k.im ^ 2) ^ (σ / 2) := by
  refine ContDiff.rpow_const_of_ne ?_ fun k => by positivity
  have := imCLM.contDiff (n := 2)
  exact contDiff_const.add (this.pow 2)

end RapidDecay
