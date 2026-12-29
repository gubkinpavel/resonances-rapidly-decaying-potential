module

public import RapidDecay.PotConv
public import RapidDecay.Classes
public import RapidDecay.Growth

/-!
# Weak limits in the weighted space

A sequence of potentials with `∫ V_n² e^{c|x|^{1+δ}} ≤ A` has a subsequence that converges in the
sense of `PotConv` to a potential of the class `𝒲_δ`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set
open scoped InnerProductSpace

namespace RapidDecay

/-- Bounded sequences in `L²(ℝ)` have weakly converging subsequences. -/
theorem weak_subseq (u : ℕ → Lp ℝ 2 (volume : Measure ℝ)) {R : ℝ} (hb : ∀ n, ‖u n‖ ≤ R) :
    ∃ (φ : ℕ → ℕ) (v : Lp ℝ 2 (volume : Measure ℝ)), StrictMono φ ∧
      ∀ f : Lp ℝ 2 (volume : Measure ℝ), Tendsto (fun n => ⟪u (φ n), f⟫_ℝ) atTop (𝓝 ⟪v, f⟫_ℝ) := by
  set J := InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume : Measure ℝ))
  set x : ℕ → WeakDual ℝ (Lp ℝ 2 (volume : Measure ℝ)) := fun n => StrongDual.toWeakDual (J (u n))
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨a, -, φ, hφ, ht⟩ := WeakDual.isSeqCompact_closedBall ℝ (Lp ℝ 2 (volume : Measure ℝ)) 0 R
    (x := x) fun n => by
      simp only [mem_preimage, mem_closedBall_zero_iff]
      show ‖J (u n)‖ ≤ R
      rw [J.norm_map]; exact hb n
  refine ⟨φ, J.symm (WeakDual.toStrongDual a), hφ, fun f => ?_⟩
  have h1 := WeakDual.tendsto_iff_forall_eval_tendsto.1 ht f
  have e : ⟪J.symm (WeakDual.toStrongDual a), f⟫_ℝ = a f := by
    rw [InnerProductSpace.toDual_symm_apply]; rfl
  rw [e]
  exact h1

variable {δ c A : ℝ}

/-- The square root of the weight. -/
def swt (δ c x : ℝ) : ℝ := Real.exp (c / 2 * |x| ^ (1 + δ))

theorem swt_pos (δ c x : ℝ) : 0 < swt δ c x := Real.exp_pos _

theorem swt_sq (δ c x : ℝ) : swt δ c x ^ 2 = Real.exp (c * |x| ^ (1 + δ)) := by
  rw [swt, ← Real.exp_natCast_mul]; congr 1; push_cast; ring

theorem measurable_swt (δ c : ℝ) : Measurable (swt δ c) := by unfold swt; fun_prop

/-- Exponentials are square integrable with the inverse weight. -/
theorem memLp_exp_div (hδ : 0 < δ) (hc : 0 < c) (m M : ℝ) :
    MemLp (fun x : ℝ => M * Real.exp (m * |x|) / swt δ c x) 2 := by
  have hm : Measurable fun x : ℝ => M * Real.exp (m * |x|) / swt δ c x :=
    Measurable.div (by fun_prop) (measurable_swt δ c)
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ?_
  obtain ⟨C, -, hC⟩ := linear_le_rpow hδ (a := 2 * |m| + 1) (by positivity) hc
  refine (integrable_exp_neg_abs'.const_mul (M ^ 2 * Real.exp C)).mono'
    (hm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), div_pow, swt_sq, mul_pow, mul_div_assoc,
    ← Real.exp_natCast_mul, ← Real.exp_sub, mul_assoc, ← Real.exp_add]
  gcongr
  have h1 := hC |x| (abs_nonneg x)
  have h2 : m * |x| ≤ |m| * |x| := by gcongr; exact le_abs_self m
  push_cast; linarith

theorem norm_integral_mul_le {u : ℝ → ℝ} {F : ℝ → ℂ} (hu : MemLp u 2) (hF : MemLp F 2) :
    Integrable (fun x => (u x : ℂ) * F x) ∧
    ‖∫ x, (u x : ℂ) * F x‖ ≤ √(∫ x, u x ^ 2) * √(∫ x, ‖F x‖ ^ 2) := by
  have h2 : MemLp (fun x => (u x : ℂ)) 2 := hu.ofReal
  have hi : Integrable (fun x => (u x : ℂ) * F x) := h2.integrable_mul hF
  refine ⟨hi, (norm_integral_le_integral_norm _).trans ?_⟩
  have := integral_mul_norm_le_Lp_mul_Lq (μ := (volume : Measure ℝ)) (f := u) (g := fun x => ‖F x‖)
    Real.HolderConjugate.two_two (by simpa using hu) (by simpa using hF.norm)
  simp only [norm_norm] at this
  simp only [norm_mul, norm_real]
  refine this.trans (le_of_eq ?_)
  simp [Real.sqrt_eq_rpow]

theorem exists_weak_limit (hδ : 0 < δ) (hc : 0 < c) {Vn : ℕ → ℝ → ℝ}
    (hm : ∀ n, AEStronglyMeasurable (Vn n))
    (hi : ∀ n, Integrable fun x => Vn n x ^ 2 * Real.exp (c * |x| ^ (1 + δ)))
    (hA : ∀ n, ∫ x, Vn n x ^ 2 * Real.exp (c * |x| ^ (1 + δ)) ≤ A) :
    ∃ (φ : ℕ → ℕ) (V : ℝ → ℝ), StrictMono φ ∧ DecayClass δ V ∧ PotConv (fun n => Vn (φ n)) V := by
  have hW := measurable_swt δ c
  have A0 : 0 ≤ A := (integral_nonneg fun x => by positivity).trans (hA 0)
  have hsq : ∀ n x, (Vn n x * swt δ c x) ^ 2 = Vn n x ^ 2 * Real.exp (c * |x| ^ (1 + δ)) :=
    fun n x => by rw [mul_pow, swt_sq]
  have hu : ∀ n, MemLp (fun x => Vn n x * swt δ c x) 2 := fun n =>
    (memLp_two_iff_integrable_sq ((hm n).mul hW.aestronglyMeasurable)).2 (by
      simp only [Pi.mul_apply]
      simpa only [hsq] using hi n)
  have hun : ∀ n, ∫ x, (Vn n x * swt δ c x) ^ 2 ≤ A := fun n => by simp only [hsq]; exact hA n
  obtain ⟨φ, v, hφ, hv⟩ := weak_subseq (fun n => (hu n).toLp) (R := √A) fun n => by
    have h1 : ‖(hu n).toLp‖ ^ 2 = ∫ x, (Vn n x * swt δ c x) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hu n).coeFn_toLp] with x hx
      rw [hx]; simp only [RCLike.inner_apply, conj_trivial]; ring
    exact Real.le_sqrt_of_sq_le (h1 ▸ hun n)
  have hv2 : MemLp v 2 := Lp.memLp v
  set V : ℝ → ℝ := fun x => v x / swt δ c x
  have eV : ∀ x, V x * swt δ c x = v x := fun x => div_mul_cancel₀ _ (swt_pos _ _ _).ne'
  have hVm : AEStronglyMeasurable V := hv2.aestronglyMeasurable.mul (hW.inv.aestronglyMeasurable) |>.congr
    (Eventually.of_forall fun x => by simp [V, div_eq_mul_inv])
  have one_le : ∀ x, 1 ≤ swt δ c x := fun x => Real.one_le_exp (by positivity)
  have hVd : DecayClass δ V := by
    refine ⟨hv2.mono hVm (Eventually.of_forall fun x => ?_), c, hc, ?_⟩
    · rw [← eV x, norm_mul, Real.norm_of_nonneg (swt_pos _ _ _).le]
      exact le_mul_of_one_le_right (norm_nonneg _) (one_le x)
    · refine ((memLp_two_iff_integrable_sq hv2.aestronglyMeasurable).1 hv2).congr (Eventually.of_forall fun x => ?_)
      simp only
      rw [← eV x, mul_pow, swt_sq]
  have hVn : ∀ n, DecayClass δ (Vn n) := fun n =>
    ⟨(hu n).mono (hm n) (Eventually.of_forall fun x => by
      rw [norm_mul, Real.norm_of_nonneg (swt_pos _ _ _).le]
      exact le_mul_of_one_le_right (norm_nonneg _) (one_le x)), c, hc, hi n⟩
  refine ⟨φ, V, hφ, hVd, fun n => (hVn _).em hδ, hVd.em hδ, fun m => ?_, fun Gn G m M h1 h2 h3 => ?_⟩
  · -- the moments
    have hE := memLp_exp_div hδ hc m 1
    refine ⟨(A + ∫ x, (1 * Real.exp (m * |x|) / swt δ c x) ^ 2) / 2, fun n => ?_⟩
    have i1 := (memLp_two_iff_integrable_sq (hu (φ n)).aestronglyMeasurable).1 (hu (φ n))
    have i2 := (memLp_two_iff_integrable_sq hE.aestronglyMeasurable).1 hE
    calc _ ≤ ∫ x, ((Vn (φ n) x * swt δ c x) ^ 2 + (1 * Real.exp (m * |x|) / swt δ c x) ^ 2) / 2 := by
          refine integral_mono (((hVn (φ n)).em hδ).ofReal.2 m) ((i1.add i2).div_const 2) fun x => ?_
          have h4 := two_mul_le_add_sq (|Vn (φ n) x| * swt δ c x) (1 * Real.exp (m * |x|) / swt δ c x)
          have h5 : 2 * (|Vn (φ n) x| * swt δ c x) * (1 * Real.exp (m * |x|) / swt δ c x) =
              2 * (|Vn (φ n) x| * Real.exp (m * |x|)) := by
            have := (swt_pos δ c x).ne'; field_simp
          rw [h5, mul_pow, sq_abs, ← mul_pow] at h4
          rw [norm_real, Real.norm_eq_abs]; linarith
      _ ≤ _ := by
          rw [integral_div, integral_add i1 i2]
          gcongr
          exact hun _
  · -- the convergence
    set D : ℝ → ℝ := fun x => M * Real.exp (m * |x|) / swt δ c x
    have hD : MemLp D 2 := memLp_exp_div hδ hc m M
    have Gm : AEStronglyMeasurable G := aestronglyMeasurable_of_tendsto_ae atTop h1
      (Eventually.of_forall h3)
    have hWc : AEStronglyMeasurable (fun x => ((swt δ c x)⁻¹ : ℂ)) :=
      (continuous_ofReal.measurable.comp hW).inv.aestronglyMeasurable
    set H : ℝ → ℂ := fun x => G x * (swt δ c x : ℂ)⁻¹
    set Hn : ℕ → ℝ → ℂ := fun n x => Gn n x * (swt δ c x : ℂ)⁻¹
    have nW : ∀ x, ‖(swt δ c x : ℂ)⁻¹‖ = (swt δ c x)⁻¹ := fun x => by
      rw [norm_inv, norm_real, Real.norm_of_nonneg (swt_pos _ _ _).le]
    have bn : ∀ n x, ‖Hn n x‖ ≤ D x := fun n x => by
      simp only [Hn, D]; rw [norm_mul, nW, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (h2 n x) (inv_nonneg.2 (swt_pos _ _ _).le)
    have bH : ∀ x, ‖H x‖ ≤ D x := fun x =>
      le_of_tendsto ((h3 x).mul_const _).norm (Eventually.of_forall fun n => bn n x)
    have mH : MemLp H 2 := hD.mono (Gm.mul hWc) (Eventually.of_forall fun x =>
      (bH x).trans (le_abs_self _))
    have mHn : ∀ n, MemLp (Hn n) 2 := fun n => hD.mono ((h1 n).mul hWc)
      (Eventually.of_forall fun x => (bn n x).trans (le_abs_self _))
    -- the fixed function
    have weak : ∀ F : ℝ → ℝ, MemLp F 2 → Tendsto (fun n => ∫ x, (Vn (φ n) x * swt δ c x) * F x) atTop
        (𝓝 (∫ x, v x * F x)) := fun F hF => by
      have e : ∀ (w : Lp ℝ 2 (volume : Measure ℝ)), ⟪w, hF.toLp⟫_ℝ = ∫ x, w x * F x := fun w => by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hF.coeFn_toLp] with x hx
        rw [hx]; simp [mul_comm]
      have := hv hF.toLp
      simp only [e] at this
      refine this.congr fun n => integral_congr_ae ?_
      filter_upwards [(hu (φ n)).coeFn_toLp] with x hx
      rw [hx]
    have t1 : Tendsto (fun n => ∫ x, ((Vn (φ n) x * swt δ c x : ℝ) : ℂ) * H x) atTop
        (𝓝 (∫ x, (v x : ℂ) * H x)) := by
      have e : ∀ w : ℝ → ℝ, MemLp w 2 → ∫ x, (w x : ℂ) * H x =
          ((∫ x, w x * (H x).re : ℝ) : ℂ) + ((∫ x, w x * (H x).im : ℝ) : ℂ) * I := fun w hw => by
        have hj := (norm_integral_mul_le hw mH).1
        have a1 := integral_re hj
        have a2 := integral_im hj
        apply Complex.ext
        · refine Eq.trans a1.symm ?_
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero]
          congr 1; ext x; exact re_ofReal_mul _ _
        · refine Eq.trans a2.symm ?_
          simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one,
            zero_add, add_zero]
          congr 1; ext x; exact im_ofReal_mul _ _
      rw [e _ hv2]
      simp only [e _ (hu (φ _))]
      exact ((continuous_ofReal.tendsto _).comp (weak _ mH.re)).add
        (((continuous_ofReal.tendsto _).comp (weak _ mH.im)).mul_const I)
    have t2 : Tendsto (fun n => ∫ x, ((Vn (φ n) x * swt δ c x : ℝ) : ℂ) * (Hn n x - H x)) atTop
        (𝓝 0) := by
      have t3 : Tendsto (fun n => ∫ x, ‖Hn n x - H x‖ ^ 2) atTop (𝓝 0) := by
        have hD2 := ((memLp_two_iff_integrable_sq hD.aestronglyMeasurable).1 hD).const_mul 4
        have := tendsto_integral_of_dominated_convergence (F := fun n x => ‖Hn n x - H x‖ ^ 2)
          (f := fun _ => (0 : ℝ)) _ (fun n => (((mHn n).aestronglyMeasurable.sub mH.aestronglyMeasurable).norm.pow 2)) hD2
          (fun n => Eventually.of_forall fun x => by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            have h4 : ‖Hn n x - H x‖ ≤ 2 * D x :=
              (norm_sub_le _ _).trans (by linarith [bn n x, bH x])
            calc _ ≤ (2 * D x) ^ 2 := by gcongr
              _ = _ := by ring) (Eventually.of_forall fun x => by
            have := (((h3 x).mul_const (swt δ c x : ℂ)⁻¹).sub_const (H x)).norm.pow 2
            simpa [H] using this)
        simpa using this
      have t4 := (t3.sqrt).const_mul (√A)
      rw [Real.sqrt_zero, mul_zero] at t4
      refine squeeze_zero_norm (fun n => ?_) t4
      refine (norm_integral_mul_le (hu (φ n)) ((mHn n).sub mH)).2.trans ?_
      simp only [Pi.sub_apply]
      gcongr
      exact hun _
    have t5 := t1.add t2
    rw [add_zero] at t5
    refine (t5.congr fun n => ?_).trans (le_of_eq ?_)
    · refine (integral_add (norm_integral_mul_le (hu (φ n)) mH).1
        (norm_integral_mul_le (hu (φ n)) ((mHn n).sub mH)).1).symm.trans ?_
      congr 1; ext x
      have : (swt δ c x : ℂ) ≠ 0 := by exact_mod_cast (swt_pos δ c x).ne'
      simp only [Hn, H, Pi.sub_apply]; push_cast; field_simp; ring
    · congr 2; ext x
      have : (swt δ c x : ℂ) ≠ 0 := by exact_mod_cast (swt_pos δ c x).ne'
      rw [← eV x]; simp only [H]; push_cast; field_simp

end RapidDecay
