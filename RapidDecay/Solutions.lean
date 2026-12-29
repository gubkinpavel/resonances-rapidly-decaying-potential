module

public import RapidDecay.JostSeries

/-!
# Solutions of the Schrödinger equation

`Sol q E f f'` says that `f` is a solution of `-f'' + q f = E f` with derivative `f'`, in the
integral sense. We prove the Lagrange identity, the uniqueness theorem for the initial value
problem and the expansion of a solution in a basis.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

theorem IsPrim.comp_neg {F f : ℝ → ℂ} (h : IsPrim F f) :
    IsPrim (fun x => F (-x)) (fun x => -f (-x)) := by
  refine ⟨?_, fun a b => ?_⟩
  · have := (locallyIntegrable_map_homeomorph (Homeomorph.neg ℝ) (f := f) (μ := volume)).1 (by
      rw [Homeomorph.coe_neg, show (Neg.neg : ℝ → ℝ) = fun x => -x from rfl,
        (Measure.measurePreserving_neg (volume : Measure ℝ)).map_eq]
      exact h.loc)
    exact this.neg
  · rw [h.eq, intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg (f := f),
      intervalIntegral.integral_symm]

/-- `f` is a solution of `-f'' + q f = E f` with derivative `f'`. -/
structure Sol (q : ℝ → ℂ) (E : ℂ) (f f' : ℝ → ℂ) : Prop where
  fst : IsPrim f f'
  snd : IsPrim f' (fun x => (q x - E) * f x)

/-- The Wronskian at the point `x`. -/
def wr (f f' g g' : ℝ → ℂ) (x : ℝ) : ℂ := f x * g' x - f' x * g x

namespace Sol

variable {q : ℝ → ℂ} {E : ℂ} {f f' g g' u u' v v' : ℝ → ℂ}

theorem add (h : Sol q E f f') (k : Sol q E g g') :
    Sol q E (fun x => f x + g x) (fun x => f' x + g' x) :=
  ⟨h.fst.add k.fst, (h.snd.add k.snd).congr (Eventually.of_forall fun x => by ring)⟩

theorem const_mul (h : Sol q E f f') (c : ℂ) : Sol q E (fun x => c * f x) (fun x => c * f' x) :=
  ⟨h.fst.const_mul c, (h.snd.const_mul c).congr (Eventually.of_forall fun x => by ring)⟩

theorem sub (h : Sol q E f f') (k : Sol q E g g') :
    Sol q E (fun x => f x - g x) (fun x => f' x - g' x) :=
  ⟨h.fst.sub k.fst, (h.snd.sub k.snd).congr (Eventually.of_forall fun x => by ring)⟩

theorem comp_neg (h : Sol q E f f') :
    Sol (fun x => q (-x)) E (fun x => f (-x)) (fun x => -f' (-x)) :=
  ⟨h.fst.comp_neg, h.snd.comp_neg.neg.congr (Eventually.of_forall fun x => by simp)⟩

/-- The Lagrange identity. -/
theorem lagrange {E' : ℂ} (h : Sol q E f f') (k : Sol q E' g g') :
    IsPrim (wr f f' g g') fun x => (E - E') * (f x * g x) :=
  ((h.fst.mul k.snd).sub (h.snd.mul k.fst)).congr (Eventually.of_forall fun x => by ring)

theorem wr_const (h : Sol q E f f') (k : Sol q E g g') (x y : ℝ) :
    wr f f' g g' x = wr f f' g g' y :=
  (h.lagrange k).const (Eventually.of_forall fun x => by simp) x y

/-- Expansion of a solution in a basis. -/
theorem expand (h : Sol q E f f') (hu : Sol q E u u') (hv : Sol q E v v') {w : ℂ}
    (hw : wr u u' v v' 0 = w) (hw0 : w ≠ 0) (x : ℝ) :
    f x = wr f f' v v' 0 / w * u x + wr u u' f f' 0 / w * v x := by
  rw [h.wr_const hv 0 x, hu.wr_const h 0 x]
  rw [hu.wr_const hv 0 x] at hw
  rw [← hw] at hw0 ⊢
  field_simp
  unfold wr; ring

private theorem eq_zero_right (h : Sol q E f f') (hq : LocallyIntegrable q) {x₀ : ℝ}
    (h0 : f x₀ = 0) (h1 : f' x₀ = 0) {x : ℝ} (hx : x₀ ≤ x) : f x = 0 := by
  have hc := h.fst.continuous
  have hc' := h.snd.continuous
  have hq' : LocallyIntegrable fun t => q t - E := hq.sub (locallyIntegrable_const E)
  set ρ : ℝ → ℝ := fun t => 1 + ‖q t - E‖
  have hρ : LocallyIntegrable ρ := (locallyIntegrable_const 1).add
    (hq'.mono hq'.aestronglyMeasurable.norm (by simp))
  have hρ0 : ∀ t, 0 ≤ ρ t := fun t => by positivity
  set R : ℝ → ℝ := fun y => ∫ t in x₀..y, ρ t
  have hR : IsPrim R ρ := ⟨hρ, fun a b => intervalIntegral.integral_interval_sub_left hρ.ii hρ.ii⟩
  have hR0 : R x₀ = 0 := intervalIntegral.integral_same
  have hRn : ∀ y, x₀ ≤ y → 0 ≤ R y := fun y hy =>
    intervalIntegral.integral_nonneg hy fun t _ => hρ0 t
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := x₀) (b := x)).exists_bound_of_continuousOn
    (f := fun y => ‖f y‖ + ‖f' y‖) (by fun_prop)
  have hstep : ∀ y, x₀ ≤ y → ‖f y‖ + ‖f' y‖ ≤ ∫ t in x₀..y, ρ t * (‖f t‖ + ‖f' t‖) := by
    intro y hy
    have e1 := h.fst.eq x₀ y
    have e2 := h.snd.eq x₀ y
    rw [h0, sub_zero] at e1
    rw [h1, sub_zero] at e2
    have i1 : IntervalIntegrable (fun t => ‖f' t‖) volume x₀ y := hc'.norm.intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun t => ‖(q t - E) * f t‖) volume x₀ y := h.snd.loc.ii.norm
    calc _ ≤ (∫ t in x₀..y, ‖f' t‖) + ∫ t in x₀..y, ‖(q t - E) * f t‖ := by
          rw [e1, e2]
          exact add_le_add (intervalIntegral.norm_integral_le_integral_norm hy)
            (intervalIntegral.norm_integral_le_integral_norm hy)
      _ = ∫ t in x₀..y, (‖f' t‖ + ‖(q t - E) * f t‖) := (intervalIntegral.integral_add i1 i2).symm
      _ ≤ _ := by
          refine intervalIntegral.integral_mono_on hy (i1.add i2)
            (hρ.mul_continuous (by fun_prop)).ii fun t _ => ?_
          rw [norm_mul]
          have := norm_nonneg (f t); have := norm_nonneg (f' t); have := norm_nonneg (q t - E)
          simp only [ρ]; nlinarith [mul_nonneg ‹0 ≤ ‖q t - E‖› ‹0 ≤ ‖f' t‖›]
  have key : ∀ n : ℕ, ∀ y ∈ Icc x₀ x, ‖f y‖ + ‖f' y‖ ≤ C / n.factorial * R y ^ n := by
    intro n
    induction n with
    | zero => intro y hy; simpa using (le_abs_self _).trans (hC y hy)
    | succ n ih =>
      intro y hy
      refine (hstep y hy.1).trans ?_
      have hp := (hR.pow n).eq x₀ y
      rw [hR0, zero_pow (Nat.succ_ne_zero n), sub_zero, intervalIntegral.integral_const_mul] at hp
      have hRc := hR.continuous
      calc _ ≤ ∫ t in x₀..y, C / n.factorial * (R t ^ n * ρ t) := by
            refine intervalIntegral.integral_mono_on hy.1 (hρ.mul_continuous (by fun_prop)).ii
              ((hρ.continuous_mul (hRc.pow n)).ii.const_mul _) fun t ht => ?_
            have := mul_le_mul_of_nonneg_left (ih t ⟨ht.1, ht.2.trans hy.2⟩) (hρ0 t)
            linarith
        _ = _ := by
            rw [intervalIntegral.integral_const_mul, hp, Nat.factorial_succ]
            push_cast [RCLike.ofReal_real_eq_id]
            field_simp
  have ht : Tendsto (fun n : ℕ => C / n.factorial * R x ^ n) atTop (𝓝 0) := by
    have := (FloorSemiring.tendsto_pow_div_factorial_atTop (R x)).const_mul C
    rw [mul_zero] at this
    exact this.congr fun n => by ring
  have h2 := ge_of_tendsto' ht fun n => key n x ⟨hx, le_rfl⟩
  exact norm_le_zero_iff.1 (by linarith [norm_nonneg (f x), norm_nonneg (f' x)])

/-- Uniqueness for the initial value problem. -/
theorem eq_zero (h : Sol q E f f') (hq : LocallyIntegrable q) {x₀ : ℝ}
    (h0 : f x₀ = 0) (h1 : f' x₀ = 0) (x : ℝ) : f x = 0 := by
  rcases le_total x₀ x with hx | hx
  · exact h.eq_zero_right hq h0 h1 hx
  · have hq' : LocallyIntegrable fun x => q (-x) := by
      refine (locallyIntegrable_map_homeomorph (Homeomorph.neg ℝ) (f := q) (μ := volume)).1 ?_
      rw [Homeomorph.coe_neg, show (Neg.neg : ℝ → ℝ) = fun x => -x from rfl,
        (Measure.measurePreserving_neg (volume : Measure ℝ)).map_eq]
      exact hq
    have := h.comp_neg.eq_zero_right hq' (x₀ := -x₀) (x := -x) (by simpa using h0)
      (by simpa using h1) (by linarith)
    simpa using this

end Sol

theorem sol_fP {q : ℝ → ℂ} (hq : EM q) (k : ℂ) : Sol q (k ^ 2) (fP q k) (fP' q k) :=
  ⟨isPrim_fP hq k, isPrim_fP' hq k⟩

theorem tendsto_wr_aux {q : ℝ → ℂ} (hq : EM q) (k : ℂ) :
    Tendsto (fun x => I * k - I * k * (jostA q k x - 1) - jostJ q k x) atTop (𝓝 (I * k)) := by
  have h := (((tendsto_jostA hq k).sub_const 1).const_mul (I * k)).const_sub (I * k)
  simpa using h.sub (tendsto_jostJ hq k)

/-- `W(f₊(·,k), f₊(·,-k)) = -2ik`. -/
theorem wr_fP {q : ℝ → ℂ} (hq : EM q) (k : ℂ) (x : ℝ) :
    wr (fP q k) (fP' q k) (fP q (-k)) (fP' q (-k)) x = -(2 * I * k) := by
  have hs : Sol q (k ^ 2) (fP q (-k)) (fP' q (-k)) := by simpa using sol_fP hq (-k)
  have h1 : Tendsto (wr (fP q k) (fP' q k) (fP q (-k)) (fP' q (-k))) atTop
      (𝓝 (1 * (I * (-k)) - I * k * 1)) := by
    refine (((tendsto_jostA hq k).mul (tendsto_wr_aux hq (-k))).sub
      ((tendsto_wr_aux hq k).mul (tendsto_jostA hq (-k)))).congr fun y => ?_
    have : cexp (I * k * y) * cexp (I * (-k) * y) = 1 := by rw [← Complex.exp_add]; simp
    simp only [wr, fP, fP']
    linear_combination -(jostA q k y * (I * -k - I * -k * (jostA q (-k) y - 1) - jostJ q (-k) y) -
      (I * k - I * k * (jostA q k y - 1) - jostJ q k y) * jostA q (-k) y) * this
  have h2 := tendsto_nhds_unique (h1.congr fun y => (sol_fP hq k).wr_const hs y x)
    tendsto_const_nhds
  rw [← h2]; ring

end RapidDecay
