module

public import RapidDecay.Eigenvalues

/-!
# The derivative of the Jost function at an eigenvalue

At a zero `iκ`, `κ > 0`, of the Jost function `w` we have `f₋ = c f₊` with real `c ≠ 0`, and
`w'(iκ) = 2iκ (c ∫₀^∞ f₊² + c⁻¹ ∫_{-∞}^0 f₋²)`, `b(iκ) = 2κc`. Hence `N w'(iκ) = i b(iκ)`, `N > 0`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

variable {q : ℝ → ℂ}

theorem norm_kap_le_exp {k : ℂ} (hk : 0 ≤ k.im) {s : ℝ} (hs : 0 ≤ s) :
    ‖kap k s‖ ≤ 1 * Real.exp (1 * s) := by
  have h1 : ‖kap k s‖ ≤ 1 * |s - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => ?_
    rw [uIoc_of_le hs] at hv
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    have : 0 ≤ k.im * v := mul_nonneg hk hv.1.le
    simp; linarith
  rw [sub_zero, abs_of_nonneg hs, one_mul] at h1
  rw [one_mul, one_mul]
  linarith [Real.add_one_le_exp s]

/-- A bound for `f₊`, uniform in the closed upper half-plane. -/
theorem fP_bdd (hq : EM q) : ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℂ, 0 ≤ k.im → ∀ x : ℝ, 0 ≤ x →
    ‖fP q k x‖ ≤ M := by
  have hw : ∀ c x : ℝ, 0 ≤ x → 0 ≤ wtail q c x ∧ wtail q c x ≤ wtail q c 0 := fun c x hx =>
    ⟨tail_nonneg (fun y => by positivity) x,
      tail_anti (fun y => by positivity) (hq.mul_exp c) hx⟩
  refine ⟨1 + wtail q 1 0 * Real.exp (wtail q 0 0), by have := (hw 1 0 le_rfl).1; positivity,
    fun k hk x hx => ?_⟩
  have h1 := norm_jostA_sub_one_le hq (K := 1) (c := 1) (fun s hs => norm_kap_le_exp hk hs) x
  have h2 := norm_expIk_le hk hx
  have h3 : ‖jostA q k x - 1‖ ≤ wtail q 1 0 * Real.exp (wtail q 0 0) := by
    refine h1.trans ?_
    rw [one_mul, one_mul]
    have h4 : Real.exp (-1 * x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    calc _ ≤ 1 * wtail q 1 0 * Real.exp (wtail q 0 0) := by
          have := (hw 1 x hx).1
          have h5 := (hw 1 0 le_rfl).1
          exact mul_le_mul (mul_le_mul h4 (hw 1 x hx).2 this zero_le_one)
            (Real.exp_le_exp.2 (hw 0 x hx).2) (Real.exp_pos _).le (by positivity)
      _ = _ := by rw [one_mul]
  have h4 : ‖jostA q k x‖ ≤ 1 + ‖jostA q k x - 1‖ := by
    calc _ = ‖1 + (jostA q k x - 1)‖ := by ring_nf
      _ ≤ _ := (norm_add_le _ _).trans (by simp)
  rw [fP, norm_mul]
  calc _ ≤ 1 * ‖jostA q k x‖ := by gcongr
    _ ≤ _ := by linarith

theorem integrable_exp_Ioi {a : ℝ} (ha : 0 < a) (C : ℝ) :
    IntegrableOn (fun x : ℝ => C * Real.exp (-a * x)) (Ioi 0) :=
  (exp_neg_integrableOn_Ioi 0 ha).const_mul C

/-- The Wronskian of `f₊(·,iκ)` and `f₊(·,k)` at the point `0`. -/
theorem wr_fP_eq (hq : EM q) {p k : ℂ} (hp : 0 < p.im) (hk : 0 < k.im) :
    wr (fP q p) (fP' q p) (fP q k) (fP' q k) 0 =
      (k ^ 2 - p ^ 2) * ∫ x in Ioi (0 : ℝ), fP q p x * fP q k x := by
  have h := (sol_fP hq p).lagrange (sol_fP hq k)
  obtain ⟨M, hM0, hM⟩ := fP_bdd hq
  obtain ⟨C, hC⟩ := fP_decay hq p
  obtain ⟨C', hC'⟩ := fP_decay hq k
  have c1 := (isPrim_fP hq p).continuous
  have c2 := (isPrim_fP hq k).continuous
  have hC0 : 0 ≤ C := by
    have := (norm_nonneg _).trans (hC 0 le_rfl).1; simpa using this
  have hC0' : 0 ≤ C' := by
    have := (norm_nonneg _).trans (hC' 0 le_rfl).1; simpa using this
  have hint : IntegrableOn (fun x => (p ^ 2 - k ^ 2) * (fP q p x * fP q k x)) (Ioi 0) := by
    refine Integrable.const_mul ((integrable_exp_Ioi hp (C * M)).mono'
      (by fun_prop : Continuous fun x => fP q p x * fP q k x).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => ?_)) _
    have hx' : (0 : ℝ) ≤ x := (mem_Ioi.1 hx).le
    rw [norm_mul]
    calc _ ≤ C * Real.exp (-p.im * x) * M := by
          gcongr
          · exact (hC x hx').1
          · exact hM k hk.le x hx'
      _ = _ := by ring
  have hlim : Tendsto (wr (fP q p) (fP' q p) (fP q k) (fP' q k)) atTop (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ => 2 * C * C' * Real.exp (-(p.im + k.im) * x)) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_atBot.comp ((tendsto_id (α := ℝ)).const_mul_atTop_of_neg
        (show -(p.im + k.im) < 0 by linarith))).const_mul (2 * C * C')
      simpa using this
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [eventually_ge_atTop 0] with x hx
    have h1 := hC x hx; have h2 := hC' x hx
    have h3 : Real.exp (-(p.im + k.im) * x) = Real.exp (-p.im * x) * Real.exp (-k.im * x) := by
      rw [← Real.exp_add]; ring_nf
    rw [wr, h3]
    calc _ ≤ ‖fP q p x‖ * ‖fP' q k x‖ + ‖fP' q p x‖ * ‖fP q k x‖ :=
          (norm_sub_le _ _).trans (by rw [norm_mul, norm_mul])
      _ ≤ C * Real.exp (-p.im * x) * (C' * Real.exp (-k.im * x)) +
          C * Real.exp (-p.im * x) * (C' * Real.exp (-k.im * x)) := by
          gcongr
          exacts [h1.1, h2.2, h1.2, h2.1]
      _ = _ := by ring
  have h1 := intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have h2 : Tendsto (fun x : ℝ => ∫ t in (0 : ℝ)..id x, (p ^ 2 - k ^ 2) * (fP q p t * fP q k t))
      atTop (𝓝 (0 - wr (fP q p) (fP' q p) (fP q k) (fP' q k) 0)) := by
    refine (hlim.sub_const _).congr fun x => ?_
    exact h.eq 0 x
  have h3 := tendsto_nhds_unique h1 h2
  rw [integral_const_mul] at h3
  linear_combination h3

/-- The derivative in `k` of the Wronskian of `f₊(·,iκ)` and `f₊(·,k)`. -/
theorem hasDerivAt_wr_fP (hq : EM q) {p : ℂ} (hp : 0 < p.im) :
    HasDerivAt (fun k => wr (fP q p) (fP' q p) (fP q k) (fP' q k) 0)
      (2 * p * ∫ x in Ioi (0 : ℝ), fP q p x ^ 2) p := by
  obtain ⟨M, hM0, hM⟩ := fP_bdd hq
  obtain ⟨C, hC⟩ := fP_decay hq p
  have hopen : {k : ℂ | 0 < k.im} ∈ 𝓝 p := (isOpen_lt continuous_const continuous_im).mem_nhds hp
  have c1 := (isPrim_fP hq p).continuous
  have hcont : ContinuousAt (fun k => ∫ x in Ioi (0 : ℝ), fP q p x * fP q k x) p := by
    refine continuousAt_of_dominated (bound := fun x => C * M * Real.exp (-p.im * x)) ?_ ?_
      (integrable_exp_Ioi hp (C * M)) ?_
    · filter_upwards with k
      have c2 := (isPrim_fP hq k).continuous
      exact (by fun_prop : Continuous fun x => fP q p x * fP q k x).aestronglyMeasurable
    · filter_upwards [hopen] with k hk
      refine (ae_restrict_mem measurableSet_Ioi).mono fun x hx => ?_
      have hx' : (0 : ℝ) ≤ x := (mem_Ioi.1 hx).le
      rw [norm_mul]
      have hk' : (0 : ℝ) ≤ k.im := (show 0 < k.im from hk).le
      have h1 := (hC x hx').1
      calc _ ≤ C * Real.exp (-p.im * x) * M :=
            mul_le_mul h1 (hM k hk' x hx') (norm_nonneg _) ((norm_nonneg _).trans h1)
        _ = _ := by ring
    · refine Eventually.of_forall fun x => ?_
      have := (differentiable_jostA hq x).continuous
      have h2 : Continuous fun k => fP q p x * fP q k x := by unfold fP; fun_prop
      exact h2.continuousAt
  have h1 : ContinuousAt (fun k => (k + p) * ∫ x in Ioi (0 : ℝ), fP q p x * fP q k x) p :=
    (by fun_prop : Continuous fun k : ℂ => k + p).continuousAt.mul hcont
  have h2 : HasDerivAt (fun k => (k - p) * ((k + p) * ∫ x in Ioi (0 : ℝ), fP q p x * fP q k x))
      ((p + p) * ∫ x in Ioi (0 : ℝ), fP q p x * fP q p x) p := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine (h1.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k hk
    have : k - p ≠ 0 := sub_ne_zero.2 hk
    rw [slope_def_field, sub_self, zero_mul, sub_zero, mul_div_cancel_left₀ _ this]
  refine (h2.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hopen] with k hk
    rw [wr_fP_eq hq hp hk]; ring
  · simp only [sq]; ring

/-- `∫₀^∞ f₊(x,iκ)² dx` is positive. -/
theorem integral_fP_sq_pos {V : ℝ → ℝ} (hV : EM V) {κ : ℝ} (hκ : 0 < κ) :
    ∃ A : ℝ, 0 < A ∧ ∫ x in Ioi (0 : ℝ), fP (cpx V) (κ * I) x ^ 2 = A := by
  have hq : EM (cpx V) := hV.ofReal
  set g : ℝ → ℝ := fun x => (fP (cpx V) (κ * I) x).re
  have hr : ∀ x, fP (cpx V) (κ * I) x = g x := fun x => by
    have h := fP_conj V (κ * I) x
    rw [show -conj (κ * I : ℂ) = κ * I by simp] at h
    exact (conj_eq_iff_re.1 h.symm).symm
  have hg : Continuous g := by have := (isPrim_fP hq (κ * I)).continuous; fun_prop
  obtain ⟨C, hC⟩ := fP_decay hq (κ * I)
  have him : ((κ : ℂ) * I).im = κ := by simp
  have hint : IntegrableOn (fun x => g x ^ 2) (Ioi 0) := by
    refine (integrable_exp_Ioi (by linarith : 0 < 2 * κ) (C ^ 2)).mono'
      (hg.pow 2).aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => ?_)
    have h1 := (hC x (mem_Ioi.1 hx).le).1
    rw [hr, norm_real, him] at h1
    rw [norm_pow]
    calc _ ≤ (C * Real.exp (-κ * x)) ^ 2 := by gcongr
      _ = _ := by rw [mul_pow, ← Real.exp_natCast_mul]; push_cast; ring_nf
  refine ⟨∫ x in Ioi (0 : ℝ), g x ^ 2, ?_, ?_⟩
  · rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg _) hint]
    obtain ⟨x, hx, hx0⟩ : ∃ x, 0 < x ∧ g x ≠ 0 := by
      by_contra h
      push Not at h
      have h1 : Tendsto (fun x : ℝ => fP (cpx V) (κ * I) x * cexp (-I * (κ * I) * x)) atTop
          (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with x hx
        rw [hr, h x hx]; simp
      exact one_ne_zero (tendsto_nhds_unique (tendsto_fP hq (κ * I)) h1)
    have hopen : IsOpen (Function.support (fun x => g x ^ 2) ∩ Ioi 0) :=
      ((hg.pow 2).isOpen_support).inter isOpen_Ioi
    exact hopen.measure_pos volume ⟨x, by simpa using hx0, hx⟩
  · rw [← integral_complex_ofReal]
    congr 1; ext x; rw [hr]; push_cast; rfl

theorem wr_fM_eq (q : ℝ → ℂ) (p k : ℂ) : wr (fM q p) (fM' q p) (fM q k) (fM' q k) 0 =
    -wr (fP (refl q) p) (fP' (refl q) p) (fP (refl q) k) (fP' (refl q) k) 0 := by
  simp only [wr, fM, fM', neg_zero]; ring

/-- The norming relation at an eigenvalue. -/
theorem norming {V : ℝ → ℝ} (hV : EM V) {κ : ℝ} (hκ : 0 < κ) (hw : wJ (cpx V) (κ * I) = 0) :
    ∃ N : ℝ, 0 < N ∧ N * deriv (wJ (cpx V)) (κ * I) = I * bJ (cpx V) (κ * I) := by
  have hq : EM (cpx V) := hV.ofReal
  set p : ℂ := κ * I
  have hp : 0 < p.im := by simpa [p] using hκ
  have sP := sol_fP hq p
  have sM := sol_fM hq p
  obtain ⟨c, hc⟩ := sM.eq_smul hq.integrable.locallyIntegrable sP hw (exists_fP_ne hq p)
  have hc' : ∀ x, fM' (cpx V) p x = c * fP' (cpx V) p x := fun x => by
    have h1 := sM.deriv_eq
    have h2 := (sP.const_mul c).deriv_eq
    rw [← funext hc] at h2
    rw [← congrFun h1 x, ← congrFun h2 x]
  obtain ⟨x₀, hx₀⟩ := exists_fP_ne hq p
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact fM_ne_zero hq p (funext fun x => by rw [hc, zero_mul]; rfl)
  have hpc : -conj p = p := by simp [p]
  have hcr : ((c.re : ℝ) : ℂ) = c := by
    have h1 := hc x₀
    have h2 := fP_conj V p x₀
    have h3 := fP_conj (fun x => V (-x)) p (-x₀)
    rw [hpc] at h2 h3
    have h4 := congrArg conj h1
    rw [map_mul, ← h2, fM, refl_cpx, ← h3, ← refl_cpx, ← fM, h1] at h4
    exact conj_eq_iff_re.1 (mul_right_cancel₀ hx₀ h4).symm
  obtain ⟨A, hA, eA⟩ := integral_fP_sq_pos hV hκ
  obtain ⟨A', hA', eA'⟩ := integral_fP_sq_pos (V := fun x => V (-x)) hV.neg_arg hκ
  have d1 := hasDerivAt_wr_fP hq hp
  have d2 := hasDerivAt_wr_fP (em_refl hq) hp
  rw [eA] at d1
  rw [refl_cpx, eA', ← refl_cpx] at d2
  -- the derivative of `w`
  have a1 := (differentiable_fP0 hq p).hasDerivAt
  have a2 := (differentiable_fP'0 hq p).hasDerivAt
  have a3 := (differentiable_fP0 (em_refl hq) p).hasDerivAt
  have a4 := (differentiable_fP'0 (em_refl hq) p).hasDerivAt
  have e1 := d1.unique ((a2.const_mul (fP (cpx V) p 0)).fun_sub (a1.const_mul (fP' (cpx V) p 0)))
  have e2 := d2.unique ((a4.const_mul (fP (refl (cpx V)) p 0)).fun_sub
    (a3.const_mul (fP' (refl (cpx V)) p 0)))
  have a5 : HasDerivAt (wJ (cpx V)) _ p :=
    ((a3.fun_mul a2).fun_sub (a4.fun_neg.fun_mul a1)).congr_of_eventuallyEq (Eventually.of_forall fun k => by simp [wJ, wr, fM, fM'])
  have h0 := hc 0
  have h0' := hc' 0
  simp only [fM, fM', neg_zero] at h0 h0'
  have hder : c * deriv (wJ (cpx V)) p = 2 * p * (c ^ 2 * A + A') := by
    rw [a5.deriv]
    have h5 : fP' (refl (cpx V)) p 0 = -(c * fP' (cpx V) p 0) := by rw [← h0', neg_neg]
    rw [h5, h0] at e2
    rw [h5, h0]
    linear_combination -c ^ 2 * e1 - e2
  have hb : bJ (cpx V) p = 2 * κ * c := by
    have h1 := wr_fP hq p 0
    have h2 : bJ (cpx V) p = c * wr (fP (cpx V) p) (fP' (cpx V) p) (fP (cpx V) (-p))
        (fP' (cpx V) (-p)) 0 := by
      simp only [bJ, wr]; rw [hc, hc']; ring
    rw [h2, h1]; simp only [p]; linear_combination -2 * c * κ * I_sq
  have hcr0 : c.re ≠ 0 := fun h => hc0 (by rw [← hcr, h]; simp)
  refine ⟨c.re ^ 2 / (c.re ^ 2 * A + A'), by positivity, ?_⟩
  have hden : ((c.re ^ 2 * A + A' : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : c.re ^ 2 * A + A' ≠ 0)
  rw [hb, ofReal_div]
  refine mul_left_cancel₀ hc0 ?_
  field_simp
  push_cast at hden ⊢
  rw [hcr] at hden ⊢
  linear_combination c * hder

end RapidDecay
