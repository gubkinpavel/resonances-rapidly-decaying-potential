module

public import RapidDecay.Bounds

/-!
# Eigenvalues and zeros of the Jost function

A square integrable solution of `-f'' + V f = k² f`, `Im k ≥ 0`, is proportional to both Jost
solutions. Hence the eigenvalues are the numbers `-κ²`, `κ > 0`, with `w(iκ) = 0`. All zeros of `w`
in the open upper half-plane lie on the imaginary axis, and `w` has no real zeros except possibly
zero.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

variable {q : ℝ → ℂ}

theorem frequently_norm_le_one {f : ℝ → ℂ} (hf : Integrable fun x => ‖f x‖ ^ 2) :
    ∃ᶠ x in atTop, ‖f x‖ ≤ 1 := by
  intro h
  obtain ⟨X, hX⟩ := eventually_atTop.1 h
  have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ici X) := by
    refine hf.integrableOn.mono' aestronglyMeasurable_const
      ((ae_restrict_mem measurableSet_Ici).mono fun x hx => ?_)
    have := not_le.1 (hX x hx)
    rw [norm_one]; nlinarith
  rw [integrableOn_const_iff (by simp)] at h1
  simp at h1

theorem norm_expIk_le {k : ℂ} (hk : 0 ≤ k.im) {x : ℝ} (hx : 0 ≤ x) :
    ‖cexp (I * k * x)‖ ≤ 1 := by
  rw [Complex.norm_exp]
  apply Real.exp_le_one_iff.2
  simp; positivity

theorem fP_eventually_bdd (hq : EM q) {k : ℂ} (hk : 0 ≤ k.im) :
    ∀ᶠ x in atTop, ‖fP q k x‖ ≤ ‖k‖ + 2 ∧ ‖fP' q k x‖ ≤ ‖k‖ + 2 := by
  have h1 := (tendsto_jostA hq k).norm.eventually_le_const
    (show ‖(1 : ℂ)‖ < ‖k‖ + 2 by rw [norm_one]; linarith [norm_nonneg k])
  have h2 := (tendsto_wr_aux hq k).norm.eventually_le_const
    (show ‖I * k‖ < ‖k‖ + 2 by simp)
  filter_upwards [h1, h2, eventually_ge_atTop 0] with x hx1 hx2 hx
  have := norm_expIk_le hk hx
  rw [fP, fP', norm_mul, norm_mul]
  exact ⟨(mul_le_of_le_one_left (norm_nonneg _) this).trans hx1,
    (mul_le_of_le_one_left (norm_nonneg _) this).trans hx2⟩

theorem wr_eq_zero_of_memLp (hq : EM q) {k : ℂ} (hk : 0 ≤ k.im) {f f' : ℝ → ℂ}
    (h : Sol q (k ^ 2) f f') (hf : MemLp f 2) : wr f f' (fP q k) (fP' q k) 0 = 0 := by
  have hs := sol_fP hq k
  set c := wr f f' (fP q k) (fP' q k) 0
  have hi : Integrable fun x => ‖f x‖ ^ 2 := hf.integrable_norm_pow two_ne_zero
  set M := ∫ x, ‖f x‖ ^ 2
  set C := ‖k‖ + 2
  have hC : 0 < C := by positivity
  by_contra hc
  have hc0 : 0 < ‖c‖ := norm_pos_iff.2 hc
  obtain ⟨X, hX⟩ := eventually_atTop.1 (fP_eventually_bdd hq hk)
  set ε := ‖c‖ / (4 * C)
  have hε : 0 < ε := by positivity
  have hfc := h.fst.continuous
  have hP := hs.fst.continuous
  have hP' := hs.snd.continuous
  have key : ∀ x, X ≤ x → ‖f x‖ ≤ 1 →
      ‖c‖ * (x - X) ≤ 2 * (C * (ε * (x - X) + M / ε)) + C + C * ‖f X‖ := by
    intro x hx hfx
    have e1 := (h.fst.mul hs.fst).eq X x
    have e2 : ∫ t in X..x, f' t * fP q k t + f t * fP' q k t =
        2 * (∫ t in X..x, f t * fP' q k t) - c * (x - X) := by
      have : ∀ t, f' t * fP q k t + f t * fP' q k t = 2 * (f t * fP' q k t) - c := fun t => by
        have := h.wr_const hs t 0
        rw [wr] at this
        linear_combination -this
      simp_rw [this]
      rw [intervalIntegral.integral_sub ((by fun_prop : Continuous fun t =>
        2 * (f t * fP' q k t)).intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
      simp [mul_comm]
    have e3 : ‖∫ t in X..x, f t * fP' q k t‖ ≤ C * (ε * (x - X) + M / ε) := by
      have b1 : ‖∫ t in X..x, f t * fP' q k t‖ ≤ ∫ t in X..x, C * (ε + ‖f t‖ ^ 2 / ε) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hx
          (Eventually.of_forall fun t ht => ?_)
          ((by fun_prop : Continuous fun t => C * (ε + ‖f t‖ ^ 2 / ε)).intervalIntegrable _ _)
        rw [norm_mul, mul_comm]
        have h1 : ‖f t‖ ≤ ε + ‖f t‖ ^ 2 / ε := by
          have : ε + ‖f t‖ ^ 2 / ε - ‖f t‖ = ((ε - ‖f t‖ / 2) ^ 2 + 3 / 4 * ‖f t‖ ^ 2) / ε := by
            field_simp; ring
          have h2 : 0 ≤ ((ε - ‖f t‖ / 2) ^ 2 + 3 / 4 * ‖f t‖ ^ 2) / ε := by positivity
          linarith
        gcongr
        exact (hX t ht.1.le).2
      refine b1.trans ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        intervalIntegrable_const ((hi.div_const ε).intervalIntegrable),
        intervalIntegral.integral_const, intervalIntegral.integral_div, smul_eq_mul]
      gcongr C * ?_
      have h2 : ∫ t in X..x, ‖f t‖ ^ 2 ≤ M := by
        rw [intervalIntegral.integral_of_le hx]
        exact setIntegral_le_integral hi (Eventually.of_forall fun t => by positivity)
      have : (∫ t in X..x, ‖f t‖ ^ 2) / ε ≤ M / ε := by gcongr
      linarith
    have e4 : c * (x - X : ℝ) = 2 * (∫ t in X..x, f t * fP' q k t) - f x * fP q k x +
        f X * fP q k X := by
      rw [e2] at e1; push_cast; linear_combination e1
    calc ‖c‖ * (x - X) = ‖c * (x - X : ℝ)‖ := by
          rw [norm_mul, norm_real, Real.norm_of_nonneg (by linarith)]
      _ ≤ ‖2 * (∫ t in X..x, f t * fP' q k t)‖ + ‖f x * fP q k x‖ + ‖f X * fP q k X‖ := by
          rw [e4]; exact (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
      _ ≤ _ := by
          rw [norm_mul, norm_mul, norm_mul, norm_ofNat]
          have h1 := (hX x hx).1
          have h2 := (hX X le_rfl).1
          have h3 : ‖f x‖ * ‖fP q k x‖ ≤ 1 * C := by gcongr
          have h4 : ‖f X‖ * ‖fP q k X‖ ≤ ‖f X‖ * C := by gcongr
          linarith
  have hfr := (frequently_norm_le_one hi).and_eventually
    (eventually_gt_atTop (max X (X + (2 * (C * (M / ε)) + C + C * ‖f X‖) / (‖c‖ / 2))))
  obtain ⟨x, hx1, hx2⟩ := hfr.exists
  have h1 := key x ((le_max_left _ _).trans hx2.le) hx1
  have h2 := (le_max_right _ _).trans_lt hx2
  have h3 : (2 * (C * (M / ε)) + C + C * ‖f X‖) / (‖c‖ / 2) < x - X := by linarith
  rw [div_lt_iff₀ (by positivity)] at h3
  have h4 : 2 * (C * (ε * (x - X))) = ‖c‖ / 2 * (x - X) := by simp only [ε]; field_simp; ring
  linarith

/-- Two solutions with zero Wronskian are proportional. -/
theorem Sol.eq_smul (hq : LocallyIntegrable q) {E : ℂ} {f f' g g' : ℝ → ℂ} (h : Sol q E f f')
    (hg : Sol q E g g') (hw : wr f f' g g' 0 = 0) (hg0 : ∃ x, g x ≠ 0) :
    ∃ c : ℂ, ∀ x, f x = c * g x := by
  obtain ⟨x₀, hx₀⟩ := hg0
  refine ⟨f x₀ / g x₀, fun x => ?_⟩
  refine sub_eq_zero.1 ((h.sub (hg.const_mul (f x₀ / g x₀))).eq_zero hq (x₀ := x₀) ?_ ?_ x)
  · field_simp; ring
  · have := h.wr_const hg x₀ 0
    rw [hw, wr] at this
    field_simp
    linear_combination -this

theorem exists_fP_ne (hq : EM q) (k : ℂ) : ∃ x, fP q k x ≠ 0 := by
  obtain ⟨x, hx⟩ := ((tendsto_jostA hq k).eventually_ne one_ne_zero).exists
  exact ⟨x, mul_ne_zero (Complex.exp_ne_zero _) hx⟩

theorem eq_smul_fP_of_memLp (hq : EM q) {k : ℂ} (hk : 0 ≤ k.im) {f f' : ℝ → ℂ}
    (h : Sol q (k ^ 2) f f') (hf : MemLp f 2) : ∃ c : ℂ, ∀ x, f x = c * fP q k x :=
  h.eq_smul hq.integrable.locallyIntegrable (sol_fP hq k) (wr_eq_zero_of_memLp hq hk h hf)
    (exists_fP_ne hq k)

theorem eq_smul_fM_of_memLp (hq : EM q) {k : ℂ} (hk : 0 ≤ k.im) {f f' : ℝ → ℂ}
    (h : Sol q (k ^ 2) f f') (hf : MemLp f 2) : ∃ c : ℂ, ∀ x, f x = c * fM q k x := by
  obtain ⟨c, hc⟩ := eq_smul_fP_of_memLp (em_refl hq) hk h.comp_neg
    (hf.comp_measurePreserving (Measure.measurePreserving_neg _))
  exact ⟨c, fun x => by simpa [fM] using hc (-x)⟩

/-- A nonzero square integrable solution forces `w(k) = 0`. -/
theorem wJ_eq_zero_of_memLp (hq : EM q) {k : ℂ} (hk : 0 ≤ k.im) {f f' : ℝ → ℂ}
    (h : Sol q (k ^ 2) f f') (hf : MemLp f 2) (h0 : f ≠ 0) : wJ q k = 0 := by
  obtain ⟨c, hc⟩ := eq_smul_fP_of_memLp hq hk h hf
  obtain ⟨d, hd⟩ := eq_smul_fM_of_memLp hq hk h hf
  have hd0 : d ≠ 0 := by
    rintro rfl; exact h0 (funext fun x => by simpa using hd x)
  have h1 : fM q k = fun x => c / d * fP q k x := by
    ext x
    have := (hc x).symm.trans (hd x)
    field_simp; linear_combination -this
  have h2 : fM' q k = fun x => c / d * fP' q k x := by
    rw [← (sol_fM hq k).deriv_eq, ← ((sol_fP hq k).const_mul (c / d)).deriv_eq, ← h1]
  rw [wJ, h1, h2]; unfold wr; ring

/-! ### Zeros in the upper half-plane -/

theorem exists_bound_Ici {f : ℝ → ℂ} (hf : Continuous f) {c : ℂ} (h : Tendsto f atTop (𝓝 c)) :
    ∃ C, ∀ x, 0 ≤ x → ‖f x‖ ≤ C := by
  obtain ⟨X, hX⟩ := eventually_atTop.1 (h.norm.eventually_le_const (lt_add_one ‖c‖))
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := X)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C (‖c‖ + 1), fun x hx => ?_⟩
  rcases le_total x X with h | h
  · exact (hC x ⟨hx, h⟩).trans (le_max_left _ _)
  · exact (hX x h).trans (le_max_right _ _)

theorem fP_decay (hq : EM q) (k : ℂ) :
    ∃ C, ∀ x, 0 ≤ x → ‖fP q k x‖ ≤ C * Real.exp (-k.im * x) ∧
      ‖fP' q k x‖ ≤ C * Real.exp (-k.im * x) := by
  obtain ⟨C1, h1⟩ := exists_bound_Ici (continuous_jostA hq k) (tendsto_jostA hq k)
  obtain ⟨C2, h2⟩ := exists_bound_Ici (by
      have h1 := continuous_jostA hq k
      have h2 := (isPrim_jostJ hq k).continuous
      fun_prop) (tendsto_wr_aux hq k)
  have he : ∀ x : ℝ, ‖cexp (I * k * x)‖ = Real.exp (-k.im * x) := fun x => by
    rw [Complex.norm_exp]; simp
  refine ⟨max C1 C2, fun x hx => ?_⟩
  rw [fP, fP', norm_mul, norm_mul, he, mul_comm, mul_comm (Real.exp _)]
  exact ⟨by gcongr; exact (h1 x hx).trans (le_max_left _ _),
    by gcongr; exact (h2 x hx).trans (le_max_right _ _)⟩

/-- At a zero of `w` in the open upper half-plane `f₋` is proportional to `f₊` and decays
exponentially at both ends. -/
theorem fM_decay (hq : EM q) {k : ℂ} (hw : wJ q k = 0) :
    ∃ C, ∀ x, ‖fM q k x‖ ≤ C * Real.exp (-k.im * |x|) ∧
      ‖fM' q k x‖ ≤ C * Real.exp (-k.im * |x|) := by
  obtain ⟨c, hc⟩ := (sol_fM hq k).eq_smul hq.integrable.locallyIntegrable (sol_fP hq k) hw
    (exists_fP_ne hq k)
  have hc' : fM' q k = fun x => c * fP' q k x := by
    rw [← (sol_fM hq k).deriv_eq, ← ((sol_fP hq k).const_mul c).deriv_eq, ← funext hc]
  obtain ⟨C1, h1⟩ := fP_decay hq k
  obtain ⟨C2, h2⟩ := fP_decay (em_refl hq) k
  refine ⟨max (‖c‖ * C1) C2, fun x => ?_⟩
  rcases le_total 0 x with hx | hx
  · rw [hc, hc', norm_mul, norm_mul, abs_of_nonneg hx]
    have h3 := le_max_left (‖c‖ * C1) C2
    constructor
    · calc _ ≤ ‖c‖ * (C1 * Real.exp (-k.im * x)) := by gcongr; exact (h1 x hx).1
        _ ≤ _ := by rw [← mul_assoc]; gcongr
    · calc _ ≤ ‖c‖ * (C1 * Real.exp (-k.im * x)) := by gcongr; exact (h1 x hx).2
        _ ≤ _ := by rw [← mul_assoc]; gcongr
  · rw [fM, fM', norm_neg, abs_of_nonpos hx]
    have h3 := le_max_right (‖c‖ * C1) C2
    have h4 := h2 (-x) (by linarith)
    exact ⟨h4.1.trans (by gcongr), h4.2.trans (by gcongr)⟩

theorem fM_ne_zero (hq : EM q) (k : ℂ) : fM q k ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_fP_ne (em_refl hq) k
  intro h
  exact hx (by simpa [fM] using congrFun h (-x))

theorem integrable_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    Integrable fun x : ℝ => Real.exp (-a * |x|) := by
  have := integrable_exp_neg_abs'.comp_mul_left' ha.ne'
  refine this.congr (Eventually.of_forall fun x => ?_)
  simp [abs_mul, abs_of_pos ha]

theorem memLp_fM (hq : EM q) {k : ℂ} (hk : 0 < k.im) (hw : wJ q k = 0) :
    MemLp (fM q k) 2 := by
  obtain ⟨C, hC⟩ := fM_decay hq hw
  have hc := (sol_fM hq k).fst.continuous
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  refine ((integrable_exp_neg_mul_abs (show 0 < 2 * k.im by positivity)).const_mul (C ^ 2)).mono'
    (by fun_prop) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  calc ‖fM q k x‖ ^ 2 ≤ (C * Real.exp (-k.im * |x|)) ^ 2 := by gcongr; exact (hC x).1
    _ = _ := by rw [mul_pow, ← Real.exp_natCast_mul]; push_cast; ring_nf

theorem IsPrim.conj {F f : ℝ → ℂ} (h : IsPrim F f) :
    IsPrim (fun x => conj (F x)) (fun x => conj (f x)) := by
  refine ⟨h.loc.mono (continuous_conj.comp_aestronglyMeasurable h.loc.aestronglyMeasurable)
    (by simp), fun a b => ?_⟩
  rw [← map_sub, h.eq, intervalIntegral, intervalIntegral, map_sub, ← integral_conj,
    ← integral_conj]

theorem Sol.conj {V : ℝ → ℝ} {E : ℂ} {f f' : ℝ → ℂ} (h : Sol (cpx V) E f f') :
    Sol (cpx V) (conj E) (fun x => conj (f x)) (fun x => conj (f' x)) :=
  ⟨h.fst.conj, h.snd.conj.congr (Eventually.of_forall fun x => by simp)⟩

variable {V : ℝ → ℝ}

/-- The zeros of `w` in the open upper half-plane lie on the imaginary axis. -/
theorem re_eq_zero_of_wJ_eq_zero (hV : EM V) {k : ℂ} (hk : 0 < k.im) (hw : wJ (cpx V) k = 0) :
    k.re = 0 := by
  have hq : EM (cpx V) := hV.ofReal
  obtain ⟨C, hC⟩ := fM_decay hq hw
  have hs := sol_fM hq k
  have hc := hs.fst.continuous
  have hi : Integrable fun x => ‖fM (cpx V) k x‖ ^ 2 := (memLp_fM hq hk hw).integrable_norm_pow
    two_ne_zero
  have hL := hs.lagrange hs.conj
  set W := wr (fM (cpx V) k) (fM' (cpx V) k) (fun x => conj (fM (cpx V) k x))
    (fun x => conj (fM' (cpx V) k x))
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0).1
  have hWb : ∀ x, ‖W x‖ ≤ 2 * C ^ 2 * Real.exp (-k.im * |x|) := by
    intro x
    have h1 : Real.exp (-k.im * |x|) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg x])
    have h2 := Real.exp_pos (-k.im * |x|)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj]
    calc _ ≤ (C * Real.exp (-k.im * |x|)) * (C * 1) + (C * Real.exp (-k.im * |x|)) * (C * 1) := by
          have h3 := hC x
          gcongr
          · exact h3.1
          · exact h3.2.trans (by gcongr)
          · exact h3.2
          · exact h3.1.trans (by gcongr)
      _ = _ := by ring
  have he : Tendsto (fun x : ℝ => 2 * C ^ 2 * Real.exp (-k.im * x)) atTop (𝓝 0) := by
    have : Tendsto (fun x : ℝ => -k.im * x) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp this).const_mul (2 * C ^ 2)
  have hW1 : Tendsto W atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ he
    filter_upwards [eventually_ge_atTop 0] with x hx
    simpa [abs_of_nonneg hx] using hWb x
  have hW2 : Tendsto (fun x => W (-x)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ he
    filter_upwards [eventually_ge_atTop 0] with x hx
    simpa [abs_of_nonneg hx] using hWb (-x)
  have h1 : Tendsto (fun R : ℝ => ∫ x in -R..R, ‖fM (cpx V) k x‖ ^ 2) atTop
      (𝓝 (∫ x, ‖fM (cpx V) k x‖ ^ 2)) :=
    intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id
  have h2 : Tendsto (fun R : ℝ => (k ^ 2 - conj (k ^ 2)) *
      ((∫ x in -R..R, ‖fM (cpx V) k x‖ ^ 2 : ℝ) : ℂ)) atTop (𝓝 (0 - 0)) := by
    refine (hW1.sub hW2).congr fun R => ?_
    rw [hL.eq, intervalIntegral.integral_const_mul, ← intervalIntegral.integral_ofReal]
    congr 2; ext x
    rw [mul_conj, normSq_eq_norm_sq]
  have h3 := tendsto_nhds_unique (((continuous_ofReal.tendsto _).comp h1).const_mul
    (k ^ 2 - conj (k ^ 2))) h2
  rw [sub_zero, mul_eq_zero] at h3
  rcases h3 with h3 | h3
  · have h4 : (k ^ 2).im = 0 := by
      have := congrArg im h3
      simp only [sub_im, conj_im, zero_im] at this
      linarith
    rw [sq, mul_im] at h4
    have h5 : k.re * k.im = 0 := by linarith
    exact (mul_eq_zero.1 h5).resolve_right hk.ne'
  · exfalso
    rw [ofReal_eq_zero, integral_eq_zero_iff_of_nonneg (fun x => by positivity) hi] at h3
    have h4 : (fun x => ‖fM (cpx V) k x‖ ^ 2) = 0 :=
      (Continuous.ae_eq_iff_eq volume (by fun_prop) continuous_zero).1 h3
    exact fM_ne_zero hq k (funext fun x => by simpa using congrFun h4 x)

theorem isEigenvalue_iff' (hV : EM V) (E : ℝ) :
    IsEigenvalue V E ↔ ∃ κ : ℝ, 0 < κ ∧ E = -κ ^ 2 ∧ jostFunction V (κ * I) = 0 := by
  have hq : EM (cpx V) := hV.ofReal
  rw [jostFunction_eq hV]
  constructor
  · rintro ⟨f, hf0, hf, hL⟩
    have hs := hf.sol hV.integrable.locallyIntegrable
    rcases lt_or_ge E 0 with hE | hE
    · refine ⟨√(-E), Real.sqrt_pos.2 (by linarith), by rw [Real.sq_sqrt (by linarith)]; ring, ?_⟩
      have h1 : ((√(-E) : ℝ) * I : ℂ) ^ 2 = E := by
        rw [mul_pow, I_sq, ← ofReal_pow, Real.sq_sqrt (by linarith)]; simp
      rw [← h1] at hs
      exact wJ_eq_zero_of_memLp hq (by simp [Real.sqrt_nonneg]) hs hL hf0
    · exfalso
      have h1 : ((√E : ℝ) : ℂ) ^ 2 = E := by rw [← ofReal_pow, Real.sq_sqrt hE]
      rw [← h1] at hs
      have h2 := wJ_eq_zero_of_memLp hq (by simp) hs hL hf0
      have h3 : √E = 0 := by
        by_contra h; exact wJ_ne_zero hV h h2
      rw [h3] at hs
      obtain ⟨c, hc⟩ := eq_smul_fP_of_memLp hq (k := ((0 : ℝ) : ℂ)) (by simp) hs hL
      have hc0 : c ≠ 0 := by
        rintro rfl; exact hf0 (funext fun x => by simpa using hc x)
      have h4 : Tendsto (fun x => (2 / c) * f x) atTop (𝓝 2) := by
        have := (tendsto_jostA hq 0).const_mul 2
        rw [mul_one] at this
        refine this.congr fun x => ?_
        rw [hc x]; simp only [fP, ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
        field_simp
      have h5 := frequently_norm_le_one ((hL.const_mul (2 / c)).integrable_norm_pow two_ne_zero)
      have h6 := h4.norm.eventually_const_lt (show (1 : ℝ) < ‖(2 : ℂ)‖ by simp)
      obtain ⟨x, hx1, hx2⟩ := (h5.and_eventually h6).exists
      exact absurd hx1 (not_le.2 hx2)
  · rintro ⟨κ, hκ, rfl, hw⟩
    have him : 0 < (κ * I : ℂ).im := by simpa using hκ
    refine ⟨fM (cpx V) (κ * I), fM_ne_zero hq _, ?_, memLp_fM hq him hw⟩
    have := (sol_fM hq (κ * I)).isSolution
    rwa [show (κ * I : ℂ) ^ 2 = ((-κ ^ 2 : ℝ) : ℂ) by rw [mul_pow, I_sq]; push_cast; ring] at this

/-- `NoEigenvalues` means that `w` has no zeros in the open upper half-plane. -/
theorem noEigenvalues_iff (hV : EM V) :
    NoEigenvalues V ↔ ∀ k : ℂ, 0 < k.im → wJ (cpx V) k ≠ 0 := by
  constructor
  · intro h k hk hw
    have h1 := re_eq_zero_of_wJ_eq_zero hV hk hw
    refine h (-k.im ^ 2) ((isEigenvalue_iff' hV _).2 ⟨k.im, hk, rfl, ?_⟩)
    rw [jostFunction_eq hV, show (k.im * I : ℂ) = k by apply Complex.ext <;> simp [h1]]
    exact hw
  · intro h E hE
    obtain ⟨κ, hκ, -, hw⟩ := (isEigenvalue_iff' hV E).1 hE
    rw [jostFunction_eq hV] at hw
    exact h _ (by simpa using hκ) hw

end RapidDecay
