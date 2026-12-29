module

public import Mathlib

/-!
# Primitives of locally integrable functions

`IsPrim F f` means that `F` is an antiderivative of the locally integrable function `f`. The main
result is the product rule `IsPrim.mul`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set

namespace RapidDecay

variable {𝕜 : Type*} [RCLike 𝕜]

/-- `F` is an antiderivative of the locally integrable function `f`. -/
structure IsPrim (F f : ℝ → 𝕜) : Prop where
  loc : LocallyIntegrable f
  eq : ∀ a b : ℝ, F b - F a = ∫ x in a..b, f x

theorem _root_.MeasureTheory.LocallyIntegrable.ii {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : LocallyIntegrable f) {a b : ℝ} : IntervalIntegrable f volume a b :=
  intervalIntegrable_iff.2 ((hf.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)

namespace IsPrim

variable {F G f g : ℝ → 𝕜}

theorem ac (h : IsPrim F f) (a b : ℝ) : AbsolutelyContinuousOnInterval F a b := by
  have hn : LocallyIntegrable fun x => ‖f x‖ := h.loc.mono h.loc.aestronglyMeasurable.norm (by simp)
  have := hn.ii (a := a) (b := b)
    |>.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  refine squeeze_zero (fun t => Finset.sum_nonneg fun i _ => dist_nonneg) (fun t => ?_) this
  refine Finset.sum_le_sum fun i _ => ?_
  rw [dist_comm, dist_eq_norm, h.eq, dist_comm, Real.dist_eq,
    intervalIntegral.integral_interval_sub_left hn.ii hn.ii]
  exact intervalIntegral.norm_integral_le_abs_integral_norm

theorem continuous (h : IsPrim F f) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have := (h.ac (x - 1) (x + 1)).continuousOn
  exact this.continuousAt (by
    rw [uIcc_of_le (by linarith)]; exact Icc_mem_nhds (by linarith) (by linarith))

theorem ae_hasDerivAt (h : IsPrim F f) : ∀ᵐ x, HasDerivAt F (f x) x := by
  filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral h.loc] with x hx
  have h1 : F = fun y => F 0 + ∫ t in (0:ℝ)..y, f t := by
    ext y; rw [← h.eq 0 y]; ring
  rw [h1]
  exact (hx 0).const_add _

theorem of_ac (hf : LocallyIntegrable f) (hac : ∀ a b, AbsolutelyContinuousOnInterval F a b)
    (hd : ∀ᵐ x, HasDerivAt F (f x) x) : IsPrim F f := by
  refine ⟨hf, fun a b => ?_⟩
  have h1 : IsPrim (fun x => ∫ t in a..x, f t) f := ⟨hf, fun c d =>
    intervalIntegral.integral_interval_sub_left hf.ii hf.ii⟩
  obtain ⟨C, hC⟩ := ((hac a b).fun_sub (h1.ac a b)).const_of_ae_hasDerivAt_zero (by
    filter_upwards [hd, h1.ae_hasDerivAt] with x hx hx' _
    simpa using HasDerivAt.fun_sub hx hx')
  have ha := hC a left_mem_uIcc
  have hb := hC b right_mem_uIcc
  simp only [intervalIntegral.integral_same, sub_zero] at ha
  rw [ha, ← hb]; ring

/-- The product rule. -/
theorem mul (h : IsPrim F f) (h' : IsPrim G g) :
    IsPrim (fun x => F x * G x) (fun x => f x * G x + F x * g x) := by
  refine of_ac ?_ (fun a b => (h.ac a b).fun_smul (h'.ac a b)) ?_
  · refine LocallyIntegrable.add ?_ ?_
    · exact h.loc.mul_continuous h'.continuous
    · exact h'.loc.continuous_mul h.continuous
  · filter_upwards [h.ae_hasDerivAt, h'.ae_hasDerivAt] with x hx hx'
    exact hx.mul hx'

theorem of_hasDerivAt (hd : ∀ x, HasDerivAt F (f x) x) (hf : Continuous f) : IsPrim F f :=
  ⟨hf.locallyIntegrable, fun a b => (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hd x) (hf.intervalIntegrable a b)).symm⟩

theorem add (h : IsPrim F f) (h' : IsPrim G g) :
    IsPrim (fun x => F x + G x) (fun x => f x + g x) :=
  ⟨h.loc.add h'.loc, fun a b => by
    rw [intervalIntegral.integral_add h.loc.ii h'.loc.ii,
      ← h.eq, ← h'.eq]; ring⟩

theorem const_mul (h : IsPrim F f) (c : 𝕜) : IsPrim (fun x => c * F x) (fun x => c * f x) :=
  ⟨h.loc.smul c, fun a b => by rw [intervalIntegral.integral_const_mul, ← h.eq]; ring⟩

theorem neg (h : IsPrim F f) : IsPrim (fun x => -F x) (fun x => -f x) := by
  simpa using h.const_mul (-1)

theorem sub (h : IsPrim F f) (h' : IsPrim G g) :
    IsPrim (fun x => F x - G x) (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using h.add h'.neg

theorem congr (h : IsPrim F f) (hfg : f =ᵐ[volume] g) : IsPrim F g :=
  ⟨(locallyIntegrable_congr hfg).1 h.loc, fun a b => (h.eq a b).trans
    (intervalIntegral.integral_congr_ae (hfg.mono fun _ hx _ => hx))⟩

theorem const (h : IsPrim F f) (hf : ∀ᵐ x, f x = 0) (a b : ℝ) : F a = F b := by
  have := h.eq b a
  rw [intervalIntegral.integral_congr_ae (g := fun _ => 0) (hf.mono fun _ hx _ => hx)] at this
  simpa [sub_eq_zero] using this

theorem ae_unique (h : IsPrim F f) (h' : IsPrim F g) : f =ᵐ[volume] g := by
  filter_upwards [h.ae_hasDerivAt, h'.ae_hasDerivAt] with x hx hx' using hx.unique hx'

theorem hasDerivAt (h : IsPrim F f) (hf : Continuous f) (x : ℝ) : HasDerivAt F (f x) x := by
  have h1 : F = fun y => F 0 + ∫ t in (0:ℝ)..y, f t := by
    ext y; rw [← h.eq 0 y]; ring
  rw [h1]
  exact (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 x)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).const_add _

theorem pow (h : IsPrim F f) (n : ℕ) :
    IsPrim (fun x => F x ^ (n + 1)) (fun x => (n + 1) * (F x ^ n * f x)) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have := ih.mul h
    refine ⟨(this.loc).congr (Eventually.of_forall fun x => ?_), fun a b => ?_⟩
    · simp only; push_cast; ring
    · have e := this.eq a b
      simp only [pow_succ _ (n + 1)] at e ⊢
      rw [e]
      congr 1; ext x; push_cast; ring

end IsPrim

end RapidDecay
