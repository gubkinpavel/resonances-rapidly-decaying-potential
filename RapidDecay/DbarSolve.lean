module

public import RapidDecay.DbarId
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Weighted estimates for `∂̄`

If `Δψ ≥ μ/2 > 0`, then the equation `(∂₁ + i∂₂) v = G` has a weak solution with
`∫ |v|² e^{-2ψ} ≤ ∫ |G|² e^{-2ψ} / μ`. In one complex variable this follows from the identity of
`RapidDecay.DbarId` and the Riesz representation theorem.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Complex Set Topology
open scoped ComplexConjugate

namespace RapidDecay

/-- A functional bounded by `‖T β‖` is given by a vector. -/
theorem exists_riesz {E H : Type*} [AddCommGroup E] [Module ℂ E] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : E →ₗ[ℂ] H) (l : E →ₗ[ℂ] ℂ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ β, ‖l β‖ ≤ M * ‖T β‖) : ∃ u : H, ‖u‖ ≤ M ∧ ∀ β, inner ℂ u (T β) = l β := by
  have hk : LinearMap.ker T ≤ LinearMap.ker l := fun β hβ => by
    have h1 := h β
    rw [LinearMap.mem_ker.1 hβ, norm_zero, mul_zero] at h1
    exact LinearMap.mem_ker.2 (norm_le_zero_iff.1 h1)
  set f : LinearMap.range T →ₗ[ℂ] ℂ :=
    ((LinearMap.ker T).liftQ l hk).comp T.quotKerEquivRange.symm.toLinearMap with hf
  have hfT : ∀ β, f ⟨T β, LinearMap.mem_range_self T β⟩ = l β := fun β => by
    have h1 : T.quotKerEquivRange.symm ⟨T β, LinearMap.mem_range_self T β⟩ =
        (LinearMap.ker T).mkQ β := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    rw [hf, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h1]
    exact Submodule.liftQ_apply _ _ _
  have hb : ∀ y : LinearMap.range T, ‖f y‖ ≤ M * ‖y‖ := by
    rintro ⟨-, β, rfl⟩
    rw [hfT]; exact h β
  obtain ⟨g, hg, hn⟩ := exists_extension_norm_eq (LinearMap.range T) (f.mkContinuous M hb)
  refine ⟨(InnerProductSpace.toDual ℂ H).symm g, ?_, fun β => ?_⟩
  · rw [LinearIsometryEquiv.norm_map, hn]
    exact LinearMap.mkContinuous_norm_le _ hM _
  · rw [InnerProductSpace.toDual_symm_apply]
    have := hg ⟨T β, LinearMap.mem_range_self T β⟩
    rw [LinearMap.mkContinuous_apply, hfT] at this
    exact this

variable {ψ : ℂ → ℝ}

/-- Test functions of class `C²`. -/
def testSpace : Submodule ℂ (ℂ → ℂ) where
  carrier := {β | ContDiff ℝ 2 β ∧ HasCompactSupport β}
  add_mem' h h' := ⟨h.1.add h'.1, h.2.add h'.2⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  smul_mem' c _ h := ⟨h.1.const_smul c, h.2.smul_left (f := fun _ => c)⟩

/-- The operator `(∂₁ - ψ₁) - i(∂₂ - ψ₂)`. -/
def adj (ψ : ℂ → ℝ) (β : ℂ → ℂ) (k : ℂ) : ℂ :=
  Dv 1 β k - Dv 1 ψ k * β k - I * (Dv I β k - Dv I ψ k * β k)

theorem adj_continuous (hψ : ContDiff ℝ 2 ψ) {β : ℂ → ℂ} (h : ContDiff ℝ 2 β) :
    Continuous (adj ψ β) := by
  have h1 := fun v => Dv_continuous (h.of_le (by norm_num)) v
  have h2 := fun v => Dv_continuous (hψ.of_le (by norm_num)) v
  have h3 := h.continuous
  unfold adj
  fun_prop

theorem adj_support {β : ℂ → ℂ} (h : HasCompactSupport β) : HasCompactSupport (adj ψ β) := by
  refine h.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun k hk => ?_)
    (isClosed_tsupport _))
  by_contra h1
  have d : ∀ v, Dv v β k = 0 := fun v => by
    rw [Dv, image_eq_zero_of_notMem_tsupport fun h' => h1 (tsupport_fderiv_subset ℝ h')]; rfl
  exact hk (by simp [adj, d, image_eq_zero_of_notMem_tsupport h1])

theorem adj_memLp (hψ : ContDiff ℝ 2 ψ) {β : ℂ → ℂ} (h : β ∈ testSpace) :
    MemLp (adj ψ β) 2 (volume : Measure ℂ) :=
  (adj_continuous hψ h.1).memLp_of_hasCompactSupport (adj_support h.2)

/-- `adj` as a linear map to `L²`. -/
def adjL (hψ : ContDiff ℝ 2 ψ) : testSpace →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℂ) where
  toFun β := (adj_memLp hψ β.2).toLp _
  map_add' β γ := by
    rw [← MemLp.toLp_add]
    refine (MemLp.toLp_eq_toLp_iff _ _).2 (.of_forall fun k => ?_)
    have a := ((β.2.1.differentiable (by norm_num)) k).hasFDerivAt
    have b := ((γ.2.1.differentiable (by norm_num)) k).hasFDerivAt
    have e : ∀ v, Dv v ((β + γ : testSpace) : ℂ → ℂ) k = Dv v β k + Dv v γ k := fun v => by
      rw [Dv, show ((β + γ : testSpace) : ℂ → ℂ) = (β : ℂ → ℂ) + γ from rfl, (a.add b).fderiv]
      rfl
    simp only [adj, Pi.add_apply]
    rw [e, e, show ((β + γ : testSpace) : ℂ → ℂ) k = (β : ℂ → ℂ) k + (γ : ℂ → ℂ) k from rfl]
    ring
  map_smul' c β := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine (MemLp.toLp_eq_toLp_iff _ _).2 (.of_forall fun k => ?_)
    have a := ((β.2.1.differentiable (by norm_num)) k).hasFDerivAt
    have e : ∀ v, Dv v ((c • β : testSpace) : ℂ → ℂ) k = c * Dv v β k := fun v => by
      rw [Dv, show ((c • β : testSpace) : ℂ → ℂ) = c • (β : ℂ → ℂ) from rfl, (a.const_smul c).fderiv]
      rfl
    simp only [adj, Pi.smul_apply, smul_eq_mul]
    rw [e, e, show ((c • β : testSpace) : ℂ → ℂ) k = c * (β : ℂ → ℂ) k from rfl]
    ring

/-- The estimate from below for `adj`. -/
theorem adj_lower (hψ : ContDiff ℝ 2 ψ) {β : ℂ → ℂ} (h : β ∈ testSpace) :
    2 * ∫ k, lapl ψ k * ‖β k‖ ^ 2 ≤ ∫ k, ‖adj ψ β k‖ ^ 2 := by
  set p : ℂ → ℝ := fun k => (β k).re
  set q : ℂ → ℝ := fun k => (β k).im
  have hp : ContDiff ℝ 2 p := reCLM.contDiff.comp h.1
  have hq : ContDiff ℝ 2 q := imCLM.contDiff.comp h.1
  have cp : HasCompactSupport p := h.2.comp_left (g := re) rfl
  have cq : HasCompactSupport q := h.2.comp_left (g := im) rfl
  have dp : ∀ v k, Dv v p k = (Dv v β k).re := fun v k => by
    have a := ((h.1.differentiable (by norm_num)) k).hasFDerivAt
    change fderiv ℝ (⇑reCLM ∘ β) k v = _
    rw [(reCLM.hasFDerivAt.comp k a).fderiv]; rfl
  have dq : ∀ v k, Dv v q k = (Dv v β k).im := fun v k => by
    have a := ((h.1.differentiable (by norm_num)) k).hasFDerivAt
    change fderiv ℝ (⇑imCLM ∘ β) k v = _
    rw [(imCLM.hasFDerivAt.comp k a).fderiv]; rfl
  have h1 := weighted_identity hψ hp hq cp cq
  have h2 : ∀ k, ‖adj ψ β k‖ ^ 2 = (Dv 1 p k - Dv 1 ψ k * p k + (Dv I q k - Dv I ψ k * q k)) ^ 2 +
      (Dv 1 q k - Dv 1 ψ k * q k - (Dv I p k - Dv I ψ k * p k)) ^ 2 := fun k => by
    rw [← normSq_eq_norm_sq, normSq_apply, dp, dp, dq, dq, adj]
    simp [p, q]; ring
  have h3 : ∀ k, ‖β k‖ ^ 2 = p k ^ 2 + q k ^ 2 := fun k => by
    rw [← normSq_eq_norm_sq, normSq_apply]; ring
  simp only [h2, h3]
  rw [h1]
  have : 0 ≤ ∫ k, ((Dv 1 p k + Dv 1 ψ k * p k - (Dv I q k + Dv I ψ k * q k)) ^ 2 +
        (Dv 1 q k + Dv 1 ψ k * q k + (Dv I p k + Dv I ψ k * p k)) ^ 2) :=
    integral_nonneg fun k => by positivity
  linarith

/-- Cauchy's inequality with a weight. -/
theorem integral_mul_le_weight {X : Type*} [MeasurableSpace X] {m : Measure X} {f g μ : X → ℝ}
    (hμ : ∀ k, 0 < μ k) (f0 : ∀ k, 0 ≤ f k) (g0 : ∀ k, 0 ≤ g k)
    (hf : Integrable (fun k => f k ^ 2 / μ k) m) (hg : Integrable (fun k => μ k * g k ^ 2) m)
    (hfg : Integrable (fun k => f k * g k) m) :
    ∫ k, f k * g k ∂m ≤ √(∫ k, f k ^ 2 / μ k ∂m) * √(∫ k, μ k * g k ^ 2 ∂m) := by
  set a := ∫ k, f k ^ 2 / μ k ∂m with ha
  set b := ∫ k, μ k * g k ^ 2 ∂m with hb
  have a0 : 0 ≤ a := integral_nonneg fun k => div_nonneg (by positivity) (hμ k).le
  have b0 : 0 ≤ b := integral_nonneg fun k => mul_nonneg (hμ k).le (by positivity)
  have key : ∀ s : ℝ, 0 < s → 2 * ∫ k, f k * g k ∂m ≤ s * a + b / s := fun s hs => by
    rw [ha, hb, ← integral_const_mul, ← integral_const_mul, ← integral_div,
      ← integral_add (hf.const_mul s) (hg.div_const s)]
    refine integral_mono (hfg.const_mul 2) ((hf.const_mul s).add (hg.div_const s)) fun k => ?_
    have h1 := hμ k
    have : s * (f k ^ 2 / μ k) + μ k * g k ^ 2 / s - 2 * (f k * g k) =
        (s * f k - μ k * g k) ^ 2 / (s * μ k) := by field_simp; ring
    have h2 : 0 ≤ (s * f k - μ k * g k) ^ 2 / (s * μ k) := by positivity
    simp only
    linarith
  rw [← Real.sqrt_mul a0]
  refine Real.le_sqrt_of_sq_le ?_
  set J := ∫ k, f k * g k ∂m
  have J0 : 0 ≤ J := integral_nonneg fun k => mul_nonneg (f0 k) (g0 k)
  rcases eq_or_lt_of_le J0 with h | h
  · rw [← h]; simpa using mul_nonneg a0 b0
  · rcases eq_or_lt_of_le a0 with h1 | h1
    · have := key ((b + 1) / J) (by positivity)
      rw [← h1, mul_zero, zero_add, div_div_eq_mul_div, le_div_iff₀ (by positivity)] at this
      nlinarith
    · have := key (J / a) (by positivity)
      have e : J / a * a = J := by field_simp
      rw [e, div_div_eq_mul_div] at this
      have h3 : J ≤ b * a / J := by linarith
      rw [le_div_iff₀ h] at h3
      nlinarith

/-- **The weighted estimate for `∂̄`.** -/
theorem dbar_solve (hψ : ContDiff ℝ 2 ψ) {μ : ℂ → ℝ} (cμ : Continuous μ) (hμ : ∀ k, 0 < μ k)
    (h : ∀ k, μ k ≤ 2 * lapl ψ k) {G : ℂ → ℂ} (cG : Continuous G)
    (hM : Integrable fun k => (‖G k‖ * Real.exp (-ψ k)) ^ 2 / μ k) :
    ∃ u : ℂ → ℂ, MemLp u 2 ∧ ∫ k, ‖u k‖ ^ 2 ≤ ∫ k, (‖G k‖ * Real.exp (-ψ k)) ^ 2 / μ k ∧
      ∀ η : ℂ → ℂ, ContDiff ℝ 2 η → HasCompactSupport η →
        ∫ k, u k * Real.exp (ψ k) * (Dv 1 η k + I * Dv I η k) = -∫ k, G k * η k := by
  set M := ∫ k, (‖G k‖ * Real.exp (-ψ k)) ^ 2 / μ k with hMdef
  have cψ := hψ.continuous
  have ci : ∀ β ∈ testSpace, Integrable fun k => β k * (conj (G k) * Real.exp (-ψ k)) :=
    fun β hβ => by
      have := hβ.1.continuous
      exact Continuous.integrable_of_hasCompactSupport (by fun_prop) hβ.2.mul_right
  set l : testSpace →ₗ[ℂ] ℂ :=
    { toFun := fun β => -∫ k, (β : ℂ → ℂ) k * (conj (G k) * Real.exp (-ψ k))
      map_add' := fun β γ => by
        rw [← neg_add, ← integral_add (ci β β.2) (ci γ γ.2)]
        congr 2; funext k
        rw [← add_mul]; rfl
      map_smul' := fun c β => by
        rw [RingHom.id_apply, smul_neg, smul_eq_mul, ← integral_const_mul]
        congr 2; funext k
        exact mul_assoc c ((β : ℂ → ℂ) k) _ } with hl
  have hbound : ∀ β, ‖l β‖ ≤ √M * ‖adjL hψ β‖ := fun β => by
    have hβ := β.2
    have cβ : Continuous (β : ℂ → ℂ) := hβ.1.continuous
    have e1 : ‖adjL hψ β‖ = √(∫ k, ‖adj ψ β k‖ ^ 2) := by
      rw [show adjL hψ β = (adj_memLp hψ β.2).toLp _ from rfl, Lp.norm_toLp,
        (adj_memLp hψ β.2).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
        ENNReal.toReal_ofReal (by positivity), Real.sqrt_eq_rpow]
      norm_num
    have i2 : Integrable fun k => μ k * ‖(β : ℂ → ℂ) k‖ ^ 2 :=
      Continuous.integrable_of_hasCompactSupport (by fun_prop)
        ((hβ.2.comp_left (g := fun z => ‖z‖ ^ 2) (by simp)).mul_left)
    have i4 : Integrable fun k => lapl ψ k * ‖(β : ℂ → ℂ) k‖ ^ 2 :=
      Continuous.integrable_of_hasCompactSupport ((lapl_continuous hψ).mul (by fun_prop))
        ((hβ.2.comp_left (g := fun z => ‖z‖ ^ 2) (by simp)).mul_left)
    have i3 : Integrable fun k => ‖G k‖ * Real.exp (-ψ k) * ‖(β : ℂ → ℂ) k‖ :=
      Continuous.integrable_of_hasCompactSupport (by fun_prop) hβ.2.norm.mul_left
    calc ‖l β‖ ≤ ∫ k, ‖G k‖ * Real.exp (-ψ k) * ‖(β : ℂ → ℂ) k‖ := by
          rw [hl]
          change ‖-∫ k, (β : ℂ → ℂ) k * (conj (G k) * Real.exp (-ψ k))‖ ≤ _
          rw [norm_neg]
          refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun k => ?_))
          simp only [norm_mul, RCLike.norm_conj, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
          ring
      _ ≤ √M * √(∫ k, μ k * ‖(β : ℂ → ℂ) k‖ ^ 2) :=
          integral_mul_le_weight hμ (fun k => by positivity) (fun k => norm_nonneg _) hM i2 i3
      _ ≤ √M * ‖adjL hψ β‖ := by
          rw [e1]
          refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
          refine le_trans ?_ (adj_lower hψ hβ)
          rw [← integral_const_mul]
          refine integral_mono i2 (i4.const_mul 2) fun k => ?_
          have := mul_le_mul_of_nonneg_right (h k) (by positivity : 0 ≤ ‖(β : ℂ → ℂ) k‖ ^ 2)
          simp only
          linarith
  obtain ⟨u, hu, h1⟩ := exists_riesz (adjL hψ) l (Real.sqrt_nonneg M) hbound
  have M0 : 0 ≤ M := integral_nonneg fun k => div_nonneg (by positivity) (hμ k).le
  refine ⟨u, Lp.memLp u, ?_, fun η hη cη => ?_⟩
  · have e1 : ‖u‖ = √(∫ k, ‖u k‖ ^ 2) := by
      rw [Lp.norm_def, (Lp.memLp u).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
        ENNReal.toReal_ofReal (by positivity), Real.sqrt_eq_rpow]
      norm_num
    rw [e1] at hu
    exact (Real.sqrt_le_sqrt_iff M0).1 hu
  · set β : ℂ → ℂ := fun k => conj (η k) * Real.exp (ψ k) with hβ
    have e2 : ContDiff ℝ 2 fun k => ((Real.exp (ψ k) : ℝ) : ℂ) :=
      ofRealCLM.contDiff.comp (Real.contDiff_exp.comp hψ)
    have e3 : ContDiff ℝ 2 fun k => conj (η k) := conjCLE.contDiff.comp hη
    have hmem : β ∈ testSpace :=
      ⟨e3.mul e2, (cη.comp_left (g := conj) (map_zero _)).mul_right⟩
    have h2 := h1 ⟨β, hmem⟩
    have hadj : ∀ k, adj ψ β k = conj (Dv 1 η k + I * Dv I η k) * Real.exp (ψ k) := fun k => by
      have a := ((hη.differentiable (by norm_num)) k).hasFDerivAt
      have b := ((hψ.differentiable (by norm_num)) k).hasFDerivAt
      have d : ∀ v, Dv v β k = conj (Dv v η k) * Real.exp (ψ k) +
          conj (η k) * (Real.exp (ψ k) * Dv v ψ k) := fun v => by
        have a1 : HasFDerivAt (fun k => conj (η k)) (conjCLE.toContinuousLinearMap.comp
          (fderiv ℝ η k)) k := conjCLE.toContinuousLinearMap.hasFDerivAt.comp k a
        have a2 : HasFDerivAt (fun k => ((Real.exp (ψ k) : ℝ) : ℂ)) (ofRealCLM.comp
          (Real.exp (ψ k) • fderiv ℝ ψ k)) k := ofRealCLM.hasFDerivAt.comp k b.exp
        rw [Dv, hβ, (a1.fun_mul a2).fderiv]
        simp [Dv]; ring
      rw [adj, d, d, map_add, map_mul, conj_I]
      ring
    have h3 : inner ℂ u (adjL hψ ⟨β, hmem⟩) = ∫ k, conj (u k) * adj ψ β k := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(adj_memLp hψ hmem).coeFn_toLp] with k hk
      rw [show (adjL hψ ⟨β, hmem⟩ : ℂ → ℂ) k = adj ψ β k from hk, RCLike.inner_apply]
      ring
    rw [h3] at h2
    change _ = -∫ k, β k * (conj (G k) * Real.exp (-ψ k)) at h2
    have h4 := congrArg conj h2
    rw [map_neg, ← integral_conj, ← integral_conj] at h4
    calc _ = ∫ k, conj (conj (u k) * adj ψ β k) := by
          refine integral_congr_ae (.of_forall fun k => ?_)
          simp only [hadj, map_mul, conj_conj, conj_ofReal]
          ring
      _ = _ := h4
      _ = _ := by
          congr 1
          refine integral_congr_ae (.of_forall fun k => ?_)
          have : (Real.exp (ψ k) : ℂ) * Real.exp (-ψ k) = 1 := by
            rw [← ofReal_mul, ← Real.exp_add]; simp
          simp only [hβ, map_mul, conj_conj, conj_ofReal]
          linear_combination (η k * G k) * this

end RapidDecay
