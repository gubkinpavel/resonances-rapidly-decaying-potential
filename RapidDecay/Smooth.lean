module

public import RapidDecay.OfPotential
public import RapidDecay.SmallData

/-!
# Scattering coefficients of smooth potentials

Lemma 5.1: if `V` is smooth and all its derivatives are integrable, then `2ikB(k)` decays on the real
axis faster than any power. The proof integrates by parts on the whole line.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

variable {q ψ P : ℝ → ℂ} {V : ℝ → ℝ}

/-- Smooth functions with integrable derivatives. -/
def SmoothInt (ψ : ℝ → ℂ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) ψ ∧ ∀ j : ℕ, Integrable (iteratedDeriv j ψ)

/-- Smooth functions with bounded derivatives. -/
def SmoothBdd (P : ℝ → ℂ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) P ∧ ∀ j : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedDeriv j P x‖ ≤ C

theorem SmoothInt.deriv (h : SmoothInt ψ) : SmoothInt (deriv ψ) :=
  ⟨(contDiff_infty_iff_deriv.1 h.1).2, fun j => by
    rw [← iteratedDeriv_succ']; exact h.2 (j + 1)⟩

theorem SmoothBdd.deriv (h : SmoothBdd P) : SmoothBdd (deriv P) :=
  ⟨(contDiff_infty_iff_deriv.1 h.1).2, fun j => by
    rw [← iteratedDeriv_succ']; exact h.2 (j + 1)⟩

theorem SmoothInt.integrable (h : SmoothInt ψ) : Integrable ψ := by simpa using h.2 0

theorem SmoothInt.hasDerivAt (h : SmoothInt ψ) (x : ℝ) : HasDerivAt ψ (_root_.deriv ψ x) x :=
  ((h.1.differentiable (by simp)) x).hasDerivAt

theorem SmoothInt.tendsto_atTop (h : SmoothInt ψ) : Tendsto ψ atTop (𝓝 0) :=
  tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0) (fun x _ => h.hasDerivAt x)
    h.deriv.integrable.integrableOn h.integrable.integrableOn

theorem SmoothInt.tendsto_atBot (h : SmoothInt ψ) : Tendsto ψ atBot (𝓝 0) :=
  tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := 0) (fun x _ => h.hasDerivAt x)
    h.deriv.integrable.integrableOn h.integrable.integrableOn

theorem SmoothInt.norm_le (h : SmoothInt ψ) (x : ℝ) : ‖ψ x‖ ≤ ∫ t, ‖_root_.deriv ψ t‖ := by
  have h1 := integral_Ioi_of_hasDerivAt_of_tendsto' (a := x) (fun y _ => h.hasDerivAt y)
    h.deriv.integrable.integrableOn h.tendsto_atTop
  rw [← norm_neg, show -ψ x = 0 - ψ x by ring, ← h1]
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_le_integral h.deriv.integrable.norm (Eventually.of_forall fun _ => norm_nonneg _))

theorem SmoothInt.smoothBdd (h : SmoothInt ψ) : SmoothBdd ψ := by
  refine ⟨h.1, fun j => ?_⟩
  induction j generalizing ψ with
  | zero => exact ⟨_, fun x => by simpa using h.norm_le x⟩
  | succ j ih => rw [iteratedDeriv_succ']; exact ih h.deriv

/-- The product of an integrable and a bounded function. -/
theorem SmoothInt.mul (h : SmoothInt ψ) (hP : SmoothBdd P) : SmoothInt fun t => ψ t * P t := by
  refine ⟨h.1.mul hP.1, fun j => ?_⟩
  induction j generalizing ψ P with
  | zero =>
    obtain ⟨C, hC⟩ := hP.2 0
    simp only [iteratedDeriv_zero] at hC ⊢
    exact h.integrable.mul_bdd (c := C) hP.1.continuous.aestronglyMeasurable
      (Eventually.of_forall hC)
  | succ j ih =>
    have e : _root_.deriv (fun t => ψ t * P t) =
        (fun t => _root_.deriv ψ t * P t) + fun t => ψ t * _root_.deriv P t := by
      funext t
      exact ((h.hasDerivAt t).mul ((hP.1.differentiable (by simp)) t).hasDerivAt).deriv
    have c1 : ContDiff ℝ (⊤ : ℕ∞) fun t => _root_.deriv ψ t * P t := h.deriv.1.mul hP.1
    have c2 : ContDiff ℝ (⊤ : ℕ∞) fun t => ψ t * _root_.deriv P t := h.1.mul hP.deriv.1
    rw [iteratedDeriv_succ', e]
    have e2 : iteratedDeriv j ((fun t => _root_.deriv ψ t * P t) + fun t => ψ t * _root_.deriv P t) =
        iteratedDeriv j (fun t => _root_.deriv ψ t * P t) +
          iteratedDeriv j (fun t => ψ t * _root_.deriv P t) := by
      funext x
      exact iteratedDeriv_add ((c1.of_le (by exact_mod_cast le_top)).contDiffAt)
        ((c2.of_le (by exact_mod_cast le_top)).contDiffAt)
    rw [e2]
    exact (ih h.deriv hP).add (ih h hP.deriv)

/-- The primitive `∫_{-∞}^t ψ`. -/
def primB (ψ : ℝ → ℂ) (s : ℝ) : ℂ := ∫ t in Iic s, ψ t

theorem SmoothInt.hasDerivAt_primB (h : SmoothInt ψ) (s : ℝ) : HasDerivAt (primB ψ) (ψ s) s := by
  have e : primB ψ = fun s => primB ψ 0 + ∫ t in (0 : ℝ)..s, ψ t := by
    funext s
    rw [← intervalIntegral.integral_Iic_sub_Iic h.integrable.integrableOn h.integrable.integrableOn]
    simp [primB]
  rw [e]
  exact (intervalIntegral.integral_hasDerivAt_right (h.1.continuous.intervalIntegrable _ _)
    (h.1.continuous.stronglyMeasurableAtFilter _ _) h.1.continuous.continuousAt).const_add _

theorem SmoothInt.primB_le (h : SmoothInt ψ) (s : ℝ) : ‖primB ψ s‖ ≤ ∫ t, ‖ψ t‖ :=
  (norm_integral_le_integral_norm _).trans
    (setIntegral_le_integral h.integrable.norm (Eventually.of_forall fun _ => norm_nonneg _))

theorem SmoothInt.primB_smoothBdd (h : SmoothInt ψ) : SmoothBdd (primB ψ) := by
  have hd : _root_.deriv (primB ψ) = ψ := funext fun s => (h.hasDerivAt_primB s).deriv
  refine ⟨contDiff_infty_iff_deriv.2 ⟨fun s => (h.hasDerivAt_primB s).differentiableAt, ?_⟩, ?_⟩
  · rw [hd]; exact h.1
  · rintro (_ | j)
    · exact ⟨_, fun x => by simpa using h.primB_le x⟩
    · rw [iteratedDeriv_succ', hd]; exact h.smoothBdd.2 j

theorem tendsto_primB (ψ : ℝ → ℂ) : Tendsto (primB ψ) atBot (𝓝 0) :=
  tendsto_integral_Iic_zero tendsto_id

/-! ### Oscillatory integrals -/

/-- `e^{2ikt} a₊'(t,k)`. -/
def oscA (q : ℝ → ℂ) (k : ℂ) (t : ℝ) : ℂ :=
  cexp (2 * I * k * t) * (-(2 * I * k) * (jostA q k t - 1) - jostJ q k t)

/-- `∫ e^{2ikt} ψ(t) a₊(t,k) dt`. -/
def oscInt (q : ℝ → ℂ) (k : ℂ) (ψ : ℝ → ℂ) : ℂ := ∫ t : ℝ, cexp (2 * I * k * t) * ψ t * jostA q k t

theorem hasDerivAt_exp2 (k : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => cexp (2 * I * k * t)) (2 * I * k * cexp (2 * I * k * t)) t := by
  have h1 : HasDerivAt (fun v : ℝ => 2 * I * k * (v : ℂ)) (2 * I * k * 1) t :=
    ofRealCLM.hasDerivAt.const_mul (2 * I * k)
  simpa [mul_comm] using h1.cexp

theorem isPrim_oscA (hq : EM q) (k : ℂ) :
    IsPrim (oscA q k) fun t => cexp (2 * I * k * t) * q t * jostA q k t := by
  have h1 : IsPrim (fun _ : ℝ => (1 : ℂ)) fun _ => 0 :=
    IsPrim.of_hasDerivAt (fun t => hasDerivAt_const t _) continuous_const
  have h2 := (((isPrim_jostA hq k).sub h1).const_mul (-(2 * I * k))).sub (isPrim_jostJ hq k)
  refine ((IsPrim.of_hasDerivAt (hasDerivAt_exp2 k) (by fun_prop)).mul h2).congr
    (Eventually.of_forall fun t => ?_)
  simp only; ring

theorem norm_exp2 (u t : ℝ) : ‖cexp (2 * I * u * t)‖ = 1 := by
  rw [Complex.norm_exp, Real.exp_eq_one_iff]; simp

/-- Bounds on the real axis outside `(-1,1)`, uniform in both variables. -/
theorem jost_real_bdd (hq : EM q) : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, 1 ≤ |u| → ∀ t : ℝ,
    ‖jostA q u t‖ ≤ M ∧ ‖jostJ q u t‖ ≤ M := by
  set N := ∫ y, ‖q y‖
  have hN : 0 ≤ N := integral_nonneg fun _ => norm_nonneg _
  set A := N * Real.exp N
  have hA : 0 ≤ A := by positivity
  refine ⟨1 + A + N * (1 + A), by positivity, fun u hu t => ?_⟩
  have hu' : 1 ≤ ‖(u : ℂ)‖ := by rwa [norm_real]
  have h1 : ∀ t : ℝ, ‖jostA q u t - 1‖ ≤ A := fun t => by
    have h1 := norm_jostA_sub_one_le_sig hq hu' t
    rw [sig_eq_zero (by simp), neg_zero, zero_mul, Real.exp_zero, one_mul] at h1
    have h5 : ‖(u : ℂ)‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu'
    have h6 := wtail_nonneg q 0 t
    have h7 : ‖(u : ℂ)‖⁻¹ * (wtail q 0 t * Real.exp N) ≤ 1 * (N * Real.exp N) := by
      gcongr
      exact wtail_zero_le hq t
    simpa using h1.trans h7
  have h2 : ‖jostA q u t‖ ≤ 1 + A := by
    have h3 : ‖jostA q u t‖ ≤ ‖jostA q u t - 1‖ + 1 := by
      simpa using norm_add_le (jostA q u t - 1) 1
    linarith [h1 t]
  have h3 := norm_jostJ_le hq (x := t) fun y _ => h1 y
  have h4 : wtail q 0 t * (1 + A) ≤ N * (1 + A) := by gcongr; exact wtail_zero_le hq t
  have : 0 ≤ N * (1 + A) := by positivity
  constructor <;> linarith

theorem tendsto_oscA (hq : EM q) (u : ℝ) : Tendsto (oscA q u) atTop (𝓝 0) := by
  have h1 := (((tendsto_jostA hq u).sub_const 1).const_mul (-(2 * I * u))).sub (tendsto_jostJ hq u)
  rw [sub_self, mul_zero, sub_zero, tendsto_zero_iff_norm_tendsto_zero] at h1
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact h1.congr fun t => by rw [oscA, norm_mul, norm_exp2, one_mul]

theorem oscA_bdd (hq : EM q) {u : ℝ} (hu : 1 ≤ |u|) : ∃ C : ℝ, ∀ t, ‖oscA q u t‖ ≤ C := by
  obtain ⟨M, hM, h⟩ := jost_real_bdd hq
  refine ⟨2 * |u| * (M + 1) + M, fun t => ?_⟩
  obtain ⟨h1, h2⟩ := h u hu t
  rw [oscA, norm_mul, norm_exp2, one_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ h2)
  rw [norm_mul, norm_neg, norm_mul, norm_mul, norm_I, norm_ofNat, norm_real, Real.norm_eq_abs, mul_one]
  gcongr
  exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)

theorem integrable_osc (hq : EM q) {ψ : ℝ → ℂ} (h : Integrable ψ) {u : ℝ} (hu : 1 ≤ |u|) :
    Integrable fun t : ℝ => cexp (2 * I * u * t) * ψ t * jostA q u t := by
  obtain ⟨M, hM, hb⟩ := jost_real_bdd hq
  have h1 : Integrable fun t : ℝ => cexp (2 * I * u * t) * ψ t :=
    h.bdd_mul (c := 1) (by fun_prop) (Eventually.of_forall fun t => (norm_exp2 u t).le)
  exact h1.mul_bdd (c := M) (continuous_jostA hq u).aestronglyMeasurable
    (Eventually.of_forall fun t => (hb u hu t).1)

theorem tendsto_mul_bdd {f g : ℝ → ℂ} {l : Filter ℝ} (hf : Tendsto f l (𝓝 0)) {C : ℝ}
    (hg : ∀ t, ‖g t‖ ≤ C) : Tendsto (fun t => f t * g t) l (𝓝 0) := by
  refine squeeze_zero_norm (a := fun t => ‖f t‖ * C) (fun t => ?_) (by simpa using hf.norm.mul_const C)
  rw [norm_mul]; gcongr; exact hg t

/-- Integration by parts. -/
theorem osc_parts (hq : EM q) (hqS : SmoothInt q) (h : SmoothInt ψ) {u : ℝ} (hu : 1 ≤ |u|) :
    2 * I * u * oscInt q u ψ =
      oscInt q u (fun t => q t * primB ψ t) - oscInt q u (_root_.deriv ψ) := by
  obtain ⟨C, hC⟩ := oscA_bdd hq hu
  obtain ⟨M, hM, hb⟩ := jost_real_bdd hq
  have hac := continuous_jostA hq u
  have hqc := hqS.1.continuous
  have cJ : Continuous (jostJ q u) := (isPrim_jostJ hq u).continuous
  have dA : ∀ t, HasDerivAt (jostA q u) (-(2 * I * u) * (jostA q u t - 1) - jostJ q u t) t :=
    (isPrim_jostA hq u).hasDerivAt (by fun_prop)
  have dO : ∀ t : ℝ, HasDerivAt (oscA q u) (cexp (2 * I * u * t) * q t * jostA q u t) t :=
    (isPrim_oscA hq u).hasDerivAt (by fun_prop)
  have cO : Continuous (oscA q u) := (isPrim_oscA hq u).continuous
  have i1 := integrable_osc hq h.integrable hu
  have i2 := integrable_osc hq h.deriv.integrable hu
  have i3 : Integrable fun t => ψ t * oscA q u t :=
    h.integrable.mul_bdd (c := C) cO.aestronglyMeasurable (Eventually.of_forall hC)
  have i4 := integrable_osc hq (hqS.mul h.primB_smoothBdd).integrable hu
  -- the first identity
  have f1 := integral_of_hasDerivAt_of_tendsto (m := 0) (n := 0)
    (f := fun t : ℝ => ψ t * (cexp (2 * I * u * t) * jostA q u t))
    (f' := fun t : ℝ => 2 * I * u * (cexp (2 * I * u * t) * ψ t * jostA q u t) +
      cexp (2 * I * u * t) * _root_.deriv ψ t * jostA q u t + ψ t * oscA q u t)
    (fun t => ((h.hasDerivAt t).mul ((hasDerivAt_exp2 u t).mul (dA t))).congr_deriv (by
      simp only [oscA, Pi.mul_apply]; ring)) (((i1.const_mul _).add i2).add i3)
    (tendsto_mul_bdd h.tendsto_atBot (C := M) fun t => by
      rw [norm_mul, norm_exp2, one_mul]; exact (hb u hu t).1)
    (tendsto_mul_bdd h.tendsto_atTop (C := M) fun t => by
      rw [norm_mul, norm_exp2, one_mul]; exact (hb u hu t).1)
  have f2 := integral_of_hasDerivAt_of_tendsto (m := 0) (n := 0)
    (f := fun t : ℝ => primB ψ t * oscA q u t)
    (f' := fun t : ℝ => ψ t * oscA q u t +
      cexp (2 * I * u * t) * (q t * primB ψ t) * jostA q u t)
    (fun t => ((h.hasDerivAt_primB t).mul (dO t)).congr_deriv (by ring)) (i3.add i4)
    (tendsto_mul_bdd (tendsto_primB ψ) hC)
    ((tendsto_mul_bdd (tendsto_oscA hq u) h.primB_le).congr fun t => mul_comm _ _)
  rw [integral_add (f := fun t : ℝ => 2 * I * u * (cexp (2 * I * u * t) * ψ t * jostA q u t) +
      cexp (2 * I * u * t) * _root_.deriv ψ t * jostA q u t) ((i1.const_mul _).add i2) i3,
    integral_add (i1.const_mul _) i2, integral_const_mul] at f1
  rw [integral_add i3 i4] at f2
  simp only [oscInt]
  linear_combination f1 - f2

/-- Rapid decay on the real line. -/
theorem osc_decay (hq : EM q) (hqS : SmoothInt q) (n : ℕ) : ∀ ψ, SmoothInt ψ →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, 1 ≤ |u| → ‖oscInt q u ψ‖ ≤ C * (|u| ^ n)⁻¹ := by
  induction n with
  | zero =>
    intro ψ h
    obtain ⟨M, hM, hb⟩ := jost_real_bdd hq
    refine ⟨∫ t : ℝ, ‖ψ t‖ * M, integral_nonneg fun _ => by positivity, fun u hu => ?_⟩
    rw [pow_zero, inv_one, mul_one]
    refine norm_integral_le_of_norm_le (h.integrable.norm.mul_const M)
      (Eventually.of_forall fun t => ?_)
    rw [norm_mul, norm_mul, norm_exp2, one_mul]
    gcongr
    exact (hb u hu t).1
  | succ n ih =>
    intro ψ h
    obtain ⟨C₁, h1, hC₁⟩ := ih _ (hqS.mul h.primB_smoothBdd)
    obtain ⟨C₂, h2, hC₂⟩ := ih _ h.deriv
    refine ⟨C₁ + C₂, by positivity, fun u hu => ?_⟩
    have hu0 : 0 < |u| := by linarith
    have e := congrArg norm (osc_parts hq hqS h hu)
    rw [norm_mul] at e
    have h3 : ‖2 * I * (u : ℂ)‖ = 2 * |u| := by simp
    rw [h3] at e
    have h4 := (norm_sub_le _ _).trans (add_le_add (hC₁ u hu) (hC₂ u hu))
    rw [← e] at h4
    have h5 := norm_nonneg (oscInt q u ψ)
    rw [pow_succ, mul_inv, ← mul_assoc, ← div_eq_mul_inv _ |u|, le_div_iff₀ hu0]
    nlinarith [mul_nonneg h5 hu0.le]

/-- The limit of the antiderivative at `-∞` is the numerator. -/
theorem tendsto_oscA_bot (hq : EM q) {u : ℝ} (hu : 1 ≤ |u|) :
    Tendsto (oscA q (-u : ℝ)) atBot (𝓝 (bJ q u)) := by
  have hu' : 1 ≤ |-u| := by rwa [abs_neg]
  obtain ⟨M, hM, hb⟩ := jost_real_bdd hq
  have hr := em_refl hq
  have a1 : Tendsto (fun x : ℝ => jostA (refl q) u (-x) - 1) atBot (𝓝 0) := by
    simpa using ((tendsto_jostA hr u).comp tendsto_neg_atBot_atTop).sub_const 1
  have a2 : Tendsto (fun x : ℝ => jostJ (refl q) u (-x)) atBot (𝓝 0) :=
    (tendsto_jostJ hr u).comp tendsto_neg_atBot_atTop
  have e : ∀ x : ℝ, oscA q (-u : ℝ) x = bJ q u - (jostA (refl q) u (-x) - 1) *
      (cexp (2 * I * (-u : ℝ) * x) * (I * (-u : ℝ) - I * (-u : ℝ) * (jostA q (-u : ℝ) x - 1) -
        jostJ q (-u : ℝ) x - I * u * jostA q (-u : ℝ) x)) -
      jostJ (refl q) u (-x) * (cexp (2 * I * (-u : ℝ) * x) * (-jostA q (-u : ℝ) x)) := fun x => by
    rw [bJ, (sol_fM hq u).wr_const (sol_fP_neg hq u) 0 x]
    simp only [wr, fM, fM', fP, fP', oscA, ofReal_neg]
    have : cexp (2 * I * -u * x) = cexp (I * u * (-x)) * cexp (I * -u * x) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [this]; ring
  have b1 := tendsto_mul_bdd a1 (C := |u| + |u| * (M + 1) + M + |u| * M) (g := fun x : ℝ =>
      (cexp (2 * I * (-u : ℝ) * x) * (I * (-u : ℝ) - I * (-u : ℝ) * (jostA q (-u : ℝ) x - 1) -
        jostJ q (-u : ℝ) x - I * u * jostA q (-u : ℝ) x))) fun x => by
    obtain ⟨h1, h2⟩ := hb _ hu' x
    have h3 : ‖jostA q (-u : ℝ) x - 1‖ ≤ M + 1 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    rw [norm_mul, norm_exp2, one_mul]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) h2)) ?_)
    · simp
    · rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs, abs_neg]; gcongr
    · rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]; gcongr
  have b2 := tendsto_mul_bdd a2 (C := M) (g := fun x : ℝ =>
      cexp (2 * I * (-u : ℝ) * x) * (-jostA q (-u : ℝ) x)) fun x => by
    rw [norm_mul, norm_exp2, one_mul, norm_neg]; exact (hb _ hu' x).1
  have := (b1.const_sub (bJ q u)).sub b2
  rw [sub_zero, sub_zero] at this
  exact this.congr fun x => (e x).symm

/-- An integral over the real line in terms of the limits of an antiderivative. -/
theorem IsPrim.integral_eq {F f : ℝ → ℂ} (h : IsPrim F f) (hi : Integrable f) {m n : ℂ}
    (hm : Tendsto F atBot (𝓝 m)) (hn : Tendsto F atTop (𝓝 n)) : ∫ t, f t = n - m := by
  have h1 := intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id
  refine tendsto_nhds_unique h1 (((hn.comp tendsto_id).sub (hm.comp tendsto_neg_atTop_atBot)).congr
    fun x => ?_)
  exact h.eq _ _

/-- The numerator as an oscillatory integral. -/
theorem bJ_eq_osc (hq : EM q) {u : ℝ} (hu : 1 ≤ |u|) : bJ q u = -oscInt q (-u : ℝ) q := by
  have hu' : 1 ≤ |-u| := by rwa [abs_neg]
  rw [oscInt, (isPrim_oscA hq _).integral_eq (integrable_osc hq hq.integrable hu')
    (tendsto_oscA_bot hq hu) (tendsto_oscA hq _)]
  ring

/-- **Lemma 5.1.** -/
theorem bJ_smooth_tendsto (hq : EM q) (hqS : SmoothInt q) (n : ℕ) :
    Tendsto (fun u : ℝ => (u : ℂ) ^ n * bJ q u) atTop (𝓝 0) := by
  obtain ⟨C, hC, h⟩ := osc_decay hq hqS (n + 1) q hqS
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := C)).div_atTop tendsto_id)
  filter_upwards [eventually_ge_atTop 1] with u hu
  have hu0 : 0 < u := by linarith
  have h1 := h (-u) (by rw [abs_neg, abs_of_pos hu0]; exact hu)
  rw [abs_neg, abs_of_pos hu0] at h1
  rw [bJ_eq_osc hq (by rwa [abs_of_pos hu0]), norm_mul, norm_neg, norm_pow, norm_real,
    Real.norm_of_nonneg hu0.le]
  calc _ ≤ u ^ n * (C * (u ^ (n + 1))⁻¹) := by gcongr
    _ = _ := by rw [id, pow_succ]; field_simp

theorem iteratedDeriv_cpx (h : ContDiff ℝ (⊤ : ℕ∞) V) (j : ℕ) :
    iteratedDeriv j (cpx V) = cpx (iteratedDeriv j V) := by
  induction j generalizing V with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ', ← ih (contDiff_infty_iff_deriv.1 h).2]
    congr 1
    funext x
    exact (((h.differentiable (by simp)) x).hasDerivAt.ofReal_comp).deriv

theorem smoothInt_cpx (h : ContDiff ℝ (⊤ : ℕ∞) V) (hi : ∀ j : ℕ, Integrable (iteratedDeriv j V)) :
    SmoothInt (cpx V) :=
  ⟨ofRealCLM.contDiff.comp h, fun j => by rw [iteratedDeriv_cpx h]; exact (hi j).ofReal⟩

end RapidDecay
