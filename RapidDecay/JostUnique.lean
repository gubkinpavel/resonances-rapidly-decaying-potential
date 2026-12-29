module

public import RapidDecay.Solutions

/-!
# Uniqueness of the Jost solutions

A solution with `f(x) e^{-ikx} → 0` at `+∞`, `Im k ≥ 0`, is zero. Hence the Jost solutions are
determined by their asymptotics, and the abstract definitions `IsJostPlus`, `IsJostMinus` are
satisfied exactly by the functions `fP`, `fM`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

theorem IsSolution.sol {V : ℝ → ℝ} (hV : LocallyIntegrable V) {E : ℂ} {f : ℝ → ℂ}
    (h : IsSolution V E f) : Sol (fun x => (V x : ℂ)) E f (deriv f) := by
  have h1 : ∀ x, HasDerivAt f (deriv f x) x := fun x =>
    (h.1.differentiable one_ne_zero x).hasDerivAt
  have h2 : Continuous (deriv f) := h.1.continuous_deriv le_rfl
  have hV' : LocallyIntegrable fun x => (V x : ℂ) :=
    hV.mono (continuous_ofReal.comp_aestronglyMeasurable hV.aestronglyMeasurable) (by simp)
  exact ⟨.of_hasDerivAt h1 h2,
    (hV'.sub (locallyIntegrable_const E)).mul_continuous h.1.continuous, h.2⟩

theorem Sol.deriv_eq {q : ℝ → ℂ} {E : ℂ} {f f' : ℝ → ℂ} (h : Sol q E f f') : deriv f = f' :=
  funext fun x => (h.fst.hasDerivAt h.snd.continuous x).deriv

theorem Sol.isSolution {V : ℝ → ℝ} {E : ℂ} {f f' : ℝ → ℂ}
    (h : Sol (fun x => (V x : ℂ)) E f f') : IsSolution V E f := by
  refine ⟨contDiff_one_iff_deriv.2 ⟨fun x => (h.fst.hasDerivAt h.snd.continuous x).differentiableAt,
    ?_⟩, fun a b => ?_⟩
  · rw [h.deriv_eq]; exact h.snd.continuous
  · rw [h.deriv_eq]; exact h.snd.eq a b

theorem IsPrim.lim_eq_zero {F f : ℝ → ℂ} (h : IsPrim F f) (hF : Tendsto F atTop (𝓝 0)) {c : ℂ}
    (hf : Tendsto f atTop (𝓝 c)) : c = 0 := by
  have h1 : Tendsto (fun x => F (x + 1) - F x) atTop (𝓝 0) := by
    simpa using (hF.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)).sub hF
  refine tendsto_nhds_unique ?_ h1
  rw [Metric.tendsto_atTop] at hf ⊢
  intro ε hε
  obtain ⟨X, hX⟩ := hf (ε / 2) (half_pos hε)
  refine ⟨X, fun x hx => ?_⟩
  rw [h.eq, dist_eq_norm]
  have h2 : (∫ t in x..x + 1, f t) - c = ∫ t in x..x + 1, (f t - c) := by
    rw [intervalIntegral.integral_sub h.loc.ii intervalIntegrable_const]; simp
  rw [h2]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2) fun t ht => ?_).trans_lt
    (by simpa using hε)
  rw [uIoc_of_le (by linarith)] at ht
  exact (dist_eq_norm (f t) c ▸ hX t (hx.trans ht.1.le)).le

theorem coeff_zero_of_tendsto {k α β : ℂ} (hk : 0 ≤ k.im) (hk0 : k ≠ 0)
    (h : Tendsto (fun x : ℝ => α + β * cexp (-(2 * I * k) * x)) atTop (𝓝 0)) :
    α = 0 ∧ β = 0 := by
  have hn : 0 < ‖k‖ := norm_pos_iff.2 hk0
  set δ : ℝ := ‖k‖⁻¹
  have hne : cexp (-(2 * I * k) * δ) - 1 ≠ 0 := by
    intro h0
    obtain ⟨n, hn'⟩ := Complex.exp_eq_one_iff.1 (sub_eq_zero.1 h0)
    have h1 := congrArg norm hn'
    simp only [norm_mul, norm_neg, norm_ofNat, norm_I, mul_one, norm_real, Real.norm_eq_abs, δ,
      abs_inv, abs_norm, norm_intCast, abs_of_pos Real.pi_pos] at h1
    rw [mul_assoc, mul_inv_cancel₀ hn.ne', mul_one] at h1
    rcases eq_or_ne n 0 with rfl | h2
    · simp at h1
    · have h3 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h2
      nlinarith [Real.pi_gt_three]
  have h1 := ((h.comp (tendsto_atTop_add_const_right _ δ tendsto_id)).sub h).norm
  simp only [Function.comp_def, id, sub_zero, norm_zero] at h1
  have hβ : β = 0 := by
    by_contra hβ
    have h2 : 0 < ‖β‖ * ‖cexp (-(2 * I * k) * δ) - 1‖ :=
      mul_pos (norm_pos_iff.2 hβ) (norm_pos_iff.2 hne)
    refine absurd (ge_of_tendsto h1 ?_) (not_le.2 h2)
    filter_upwards [eventually_ge_atTop 0] with x hx
    have e : α + β * cexp (-(2 * I * k) * ((x + δ : ℝ) : ℂ)) - (α + β * cexp (-(2 * I * k) * x)) =
        β * (cexp (-(2 * I * k) * δ) - 1) * cexp (-(2 * I * k) * x) := by
      have : cexp (-(2 * I * k) * ((x + δ : ℝ) : ℂ)) =
        cexp (-(2 * I * k) * δ) * cexp (-(2 * I * k) * x) := by
          rw [← Complex.exp_add]; push_cast; ring_nf
      rw [this]; ring
    rw [e, norm_mul, norm_mul]
    refine le_mul_of_one_le_right (by positivity) ?_
    rw [Complex.norm_exp]
    apply Real.one_le_exp
    have : (-(2 * I * k) * x).re = 2 * k.im * x := by simp
    rw [this]; positivity
  subst hβ
  simp only [zero_mul, add_zero] at h
  exact ⟨tendsto_nhds_unique tendsto_const_nhds h, rfl⟩

variable {q : ℝ → ℂ}

/-- A solution at zero energy that tends to zero at `+∞` vanishes, provided its derivative
tends to a limit. -/
theorem Sol.eq_zero_of_wr {f f' g g' : ℝ → ℂ} {E : ℂ} (hq : LocallyIntegrable q)
    (h : Sol q E f f') (hg : Sol q E g g') (hw : wr f f' g g' 0 = 0)
    (hg1 : Tendsto g atTop (𝓝 1)) (hf : Tendsto f atTop (𝓝 0)) (x : ℝ) : f x = 0 := by
  obtain ⟨X, hX⟩ := eventually_atTop.1 (hg1.eventually_ne one_ne_zero)
  have hd : ∀ x ∈ Ici X, HasDerivAt (fun x => f x / g x) 0 x := by
    intro x hx
    have h1 := (h.fst.hasDerivAt h.snd.continuous x).div (hg.fst.hasDerivAt hg.snd.continuous x)
      (hX x hx)
    refine h1.congr_deriv ?_
    have := h.wr_const hg x 0
    rw [hw, wr] at this
    rw [div_eq_zero_iff]; left; linear_combination -this
  have h0 : ∀ x ∈ Ici X, f x = 0 := by
    intro x hx
    have hc : ∀ y ∈ Ici x, f y / g y = f x / g x := fun y hy =>
      constant_of_has_deriv_right_zero (a := x) (b := y)
        (fun t ht => (hd t (le_trans (mem_Ici.1 hx) ht.1)).continuousAt.continuousWithinAt)
        (fun t ht => (hd t (le_trans (mem_Ici.1 hx) ht.1)).hasDerivWithinAt) y ⟨hy, le_rfl⟩
    have h2 : Tendsto (fun y => f y / g y) atTop (𝓝 (0 / 1)) := hf.div hg1 one_ne_zero
    have h3 : Tendsto (fun y => f y / g y) atTop (𝓝 (f x / g x)) :=
      tendsto_const_nhds.congr' ((eventually_ge_atTop x).mono fun y hy => (hc y hy).symm)
    have h4 := tendsto_nhds_unique h3 h2
    rw [zero_div, div_eq_zero_iff] at h4
    exact h4.resolve_right (hX x hx)
  have h1 : f' (X + 1) = 0 := by
    have h2 := h.fst.hasDerivAt h.snd.continuous (X + 1)
    refine h2.unique ((hasDerivAt_const (X + 1) (0 : ℂ)).congr_of_eventuallyEq ?_)
    filter_upwards [Ioi_mem_nhds (by linarith : X < X + 1)] with y hy using h0 y (mem_Ioi.1 hy).le
  exact h.eq_zero hq (h0 (X + 1) (mem_Ici.2 (by linarith))) h1 x

theorem Sol.eq_zero_of_tendsto (hq : EM q) {k : ℂ} (hk : 0 ≤ k.im) {f f' : ℝ → ℂ}
    (h : Sol q (k ^ 2) f f')
    (hf : Tendsto (fun x : ℝ => f x * cexp (-I * k * x)) atTop (𝓝 0)) (x : ℝ) : f x = 0 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · have ha := tendsto_jostA hq 0
    have ha' := tendsto_wr_aux hq 0
    have hf0 : Tendsto f atTop (𝓝 0) := by simpa using hf
    have hs := sol_fP hq 0
    have e1 : fP q 0 = jostA q 0 := by ext x; simp [fP]
    have hd : Tendsto (fP' q 0) atTop (𝓝 0) := by
      have e2 : fP' q 0 = fun x => I * 0 - I * 0 * (jostA q 0 x - 1) - jostJ q 0 x := by
        ext x; simp [fP']
      rw [e2]; simpa using ha'
    rw [e1] at hs
    set c := wr f f' (jostA q 0) (fP' q 0) 0
    have h1 : Tendsto f' atTop (𝓝 ((0 * 0 - c) / 1)) := by
      refine (((hf0.mul hd).sub_const c).div ha one_ne_zero).congr' ?_
      filter_upwards [ha.eventually_ne one_ne_zero] with y hy
      have := h.wr_const hs y 0
      rw [wr] at this
      rw [Pi.div_apply, div_eq_iff hy]; linear_combination this
    have hc : c = 0 := by simpa using h.fst.lim_eq_zero hf0 h1
    exact h.eq_zero_of_wr hq.integrable.locallyIntegrable hs hc ha hf0 x
  · have hs := sol_fP hq k
    have hs' : Sol q (k ^ 2) (fP q (-k)) (fP' q (-k)) := by simpa using sol_fP hq (-k)
    have hw0 : -(2 * I * k) ≠ 0 := by simp [hk0]
    have he := h.expand hs hs' (wr_fP hq k 0) hw0
    set α := wr f f' (fP q (-k)) (fP' q (-k)) 0 / -(2 * I * k)
    set β := wr (fP q k) (fP' q k) f f' 0 / -(2 * I * k)
    have h1 : Tendsto (fun x : ℝ => α + β * cexp (-(2 * I * k) * x)) atTop (𝓝 0) := by
      have h2 := ((hf.sub ((tendsto_jostA hq k).const_mul α)).div (tendsto_jostA hq (-k))
        one_ne_zero).const_add α
      rw [show α + (0 - α * 1) / 1 = 0 by ring] at h2
      refine h2.congr' ?_
      filter_upwards [(tendsto_jostA hq (-k)).eventually_ne one_ne_zero] with y hy
      have e1 : cexp (I * k * y) * cexp (-I * k * y) = 1 := by rw [← Complex.exp_add]; simp
      have e2 : cexp (I * (-k) * y) * cexp (-I * k * y) = cexp (-(2 * I * k) * y) := by
        rw [← Complex.exp_add]; ring_nf
      rw [Pi.div_apply, he y, fP, fP, add_right_inj, div_eq_iff hy]
      linear_combination α * jostA q k y * e1 + β * jostA q (-k) y * e2
    obtain ⟨hα, hβ⟩ := coeff_zero_of_tendsto hk hk0 h1
    rw [he x, hα, hβ]; ring

/-! ### Both ends -/

/-- The reflected potential. -/
def refl (q : ℝ → ℂ) (x : ℝ) : ℂ := q (-x)

theorem em_refl (hq : EM q) : EM (refl q) := hq.neg_arg

/-- The Jost solution `f₋(x,k)`. -/
def fM (q : ℝ → ℂ) (k : ℂ) (x : ℝ) : ℂ := fP (refl q) k (-x)

/-- The derivative of `fM`. -/
def fM' (q : ℝ → ℂ) (k : ℂ) (x : ℝ) : ℂ := -fP' (refl q) k (-x)

theorem sol_fM (hq : EM q) (k : ℂ) : Sol q (k ^ 2) (fM q k) (fM' q k) := by
  have := (sol_fP (em_refl hq) k).comp_neg
  rwa [show (fun x => refl q (-x)) = q by ext x; simp [refl]] at this

theorem tendsto_fP (hq : EM q) (k : ℂ) :
    Tendsto (fun x : ℝ => fP q k x * cexp (-I * k * x)) atTop (𝓝 1) := by
  refine (tendsto_jostA hq k).congr fun x => ?_
  have : cexp (I * k * x) * cexp (-I * k * x) = 1 := by rw [← Complex.exp_add]; simp
  rw [fP]; linear_combination -(jostA q k x) * this

theorem tendsto_fM (hq : EM q) (k : ℂ) :
    Tendsto (fun x : ℝ => fM q k x * cexp (I * k * x)) atBot (𝓝 1) := by
  refine ((tendsto_fP (em_refl hq) k).comp tendsto_neg_atBot_atTop).congr fun x => ?_
  simp [fM]

variable {V : ℝ → ℝ}

/-- The complex-valued version of the potential. -/
abbrev cpx (V : ℝ → ℝ) (x : ℝ) : ℂ := V x

theorem isJostPlus_iff (hV : EM V) {k : ℂ} (hk : 0 ≤ k.im) {f : ℝ → ℂ} :
    IsJostPlus V k f ↔ f = fP (cpx V) k := by
  have hq : EM (cpx V) := hV.ofReal
  constructor
  · rintro ⟨h1, h2⟩
    ext x
    refine sub_eq_zero.1 (((h1.sol hV.integrable.locallyIntegrable).sub
      (sol_fP hq k)).eq_zero_of_tendsto hq hk ?_ x)
    have := h2.sub (tendsto_fP hq k)
    rw [sub_self] at this
    exact this.congr fun x => by ring
  · rintro rfl
    exact ⟨(sol_fP hq k).isSolution, tendsto_fP hq k⟩

theorem isJostMinus_iff (hV : EM V) {k : ℂ} (hk : 0 ≤ k.im) {f : ℝ → ℂ} :
    IsJostMinus V k f ↔ f = fM (cpx V) k := by
  have hq : EM (cpx V) := hV.ofReal
  constructor
  · rintro ⟨h1, h2⟩
    ext x
    refine sub_eq_zero.1 ?_
    have hs := ((h1.sol hV.integrable.locallyIntegrable).sub (sol_fM hq k)).comp_neg
    have := (h2.sub (tendsto_fM hq k)).comp tendsto_neg_atTop_atBot
    rw [sub_self] at this
    have h0 := hs.eq_zero_of_tendsto (em_refl hq) hk (this.congr fun x => by simp; ring) (-x)
    simpa using h0
  · rintro rfl
    exact ⟨(sol_fM hq k).isSolution, tendsto_fM hq k⟩

theorem existsUnique_jost' (hV : EM V) (k : ℂ) (hk : 0 ≤ k.im) :
    (∃! f : ℝ → ℂ, IsJostMinus V k f) ∧ ∃! f : ℝ → ℂ, IsJostPlus V k f :=
  ⟨⟨_, (isJostMinus_iff hV hk).2 rfl, fun _ h => (isJostMinus_iff hV hk).1 h⟩,
    ⟨_, (isJostPlus_iff hV hk).2 rfl, fun _ h => (isJostPlus_iff hV hk).1 h⟩⟩

end RapidDecay
