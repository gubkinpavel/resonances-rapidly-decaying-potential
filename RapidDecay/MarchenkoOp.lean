module

public import RapidDecay.LineEq

/-!
# The Marchenko operator on a horizontal line

Let `KY Y = {z : Y|z|² ≤ -Im z}`: this is the image of `Im k ≥ Y` under `z = 1/k`, together with `0`,
a compact set. The operator of the Marchenko equation acts in the space of continuous functions of
`z ∈ KY Y` by `(T φ g)(z) = ∫ ω(u)⁻¹ φ(u) g(1/k') / (k + k') du`, `k' = u + iY`, `k = 1/z`,
`ω(u) = (1+|u|)^{3/2}`. It is linear and bounded in `φ`, and it is compact for every `φ`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set
open scoped BoundedContinuousFunction

namespace RapidDecay

theorem inv_wt_eq (u : ℝ) : ((1 + |u|) * √(1 + |u|))⁻¹ = (1 + ‖u‖) ^ (-(3 / 2) : ℝ) := by
  have h : 0 < 1 + |u| := by positivity
  rw [Real.norm_eq_abs, Real.rpow_neg h.le, Real.sqrt_eq_rpow]
  congr 1
  nth_rw 1 [← Real.rpow_one (1 + |u|)]
  rw [← Real.rpow_add h]; norm_num

theorem integrable_inv_wt : Integrable fun u : ℝ => ((1 + |u|) * √(1 + |u|))⁻¹ := by
  simp_rw [inv_wt_eq]
  exact integrable_one_add_norm (by simp; norm_num)

theorem integral_inv_wt : ∫ u : ℝ, ((1 + |u|) * √(1 + |u|))⁻¹ = 4 := by
  simp_rw [inv_wt_eq, Real.norm_eq_abs]
  rw [integral_comp_abs (f := fun u => (1 + u) ^ (-(3 / 2) : ℝ))]
  have h1 : ∫ u in Ioi (0 : ℝ), (1 + u) ^ (-(3 / 2) : ℝ) = ∫ u in Ioi (1 : ℝ), u ^ (-(3 / 2) : ℝ) := by
    have := (measurePreserving_add_left volume (1 : ℝ)).setIntegral_preimage_emb
      (measurableEmbedding_addLeft 1) (fun u : ℝ => u ^ (-(3 / 2) : ℝ)) (Ioi 1)
    simpa using this
  rw [h1, integral_Ioi_rpow_of_lt (by norm_num) one_pos]; norm_num

/-- The image of the half-plane `Im k ≥ Y` under `z = 1/k`, with the point `0` added. -/
def KY (Y : ℝ) : Set ℂ := {z | Y * ‖z‖ ^ 2 ≤ -z.im}

variable {Y : ℝ} [hY : Fact (0 < Y)]

instance : CompactSpace (KY Y) := by
  refine isCompact_iff_compactSpace.1 (Metric.isCompact_of_isClosed_isBounded ?_ ?_)
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1 / Y)).subset fun z hz => ?_
    have h1 : Y * ‖z‖ ^ 2 ≤ -z.im := hz
    have h2 := (abs_le.1 (abs_im_le_norm z)).1
    have h3 : ‖z‖ * (Y * ‖z‖) ≤ ‖z‖ * 1 := by nlinarith
    rw [mem_closedBall_zero_iff, le_div_iff₀ hY.out]
    rcases (norm_nonneg z).eq_or_lt with h | h
    · rw [← h]; simp
    · linarith [le_of_mul_le_mul_left h3 h]

theorem ln_ne_zero (u : ℝ) : ln Y u ≠ 0 := fun h => by
  have := congrArg im h; rw [ln_im, zero_im] at this; exact hY.out.ne' this

/-- The point `1/(u+iY)` of `KY Y`. -/
def pt (Y : ℝ) [hY : Fact (0 < Y)] (u : ℝ) : KY Y := ⟨(ln Y u)⁻¹, by
  have h := norm_pos_iff.2 (ln_ne_zero (Y := Y) u)
  show Y * ‖(ln Y u)⁻¹‖ ^ 2 ≤ -((ln Y u)⁻¹).im
  rw [inv_im, ln_im, normSq_eq_norm_sq, norm_inv]
  refine le_of_eq ?_
  field_simp⟩

theorem continuous_pt : Continuous (pt Y) :=
  Continuous.subtype_mk ((continuous_ln Y).inv₀ ln_ne_zero) _

/-- The kernel `1/(k + k')` in the variable `z = 1/k`. -/
def ker (z : KY Y) (u : ℝ) : ℂ := z * (1 + z * ln Y u)⁻¹

theorem ker_aux (z : KY Y) (u : ℝ) : 1 + (z : ℂ) * ln Y u ≠ 0 ∧
    2 * Y * ‖(z : ℂ)‖ ≤ ‖1 + (z : ℂ) * ln Y u‖ := by
  obtain ⟨z, hz⟩ := z
  have h1 : Y * ‖z‖ ^ 2 ≤ -z.im := hz
  have h2 : 2 * Y * ‖z‖ ^ 2 ≤ ‖z‖ * ‖1 + z * ln Y u‖ := by
    have h3 := im_le_norm ((starRingEnd ℂ) z * (1 + z * ln Y u))
    rw [norm_mul, RCLike.norm_conj] at h3
    refine le_trans ?_ h3
    have h4 : (starRingEnd ℂ) z * (1 + z * ln Y u) =
        (starRingEnd ℂ) z + ((‖z‖ ^ 2 : ℝ) : ℂ) * ln Y u := by
      rw [← normSq_eq_norm_sq, ← mul_conj]; ring
    rw [h4, add_im, conj_im, im_ofReal_mul, ln_im]
    linarith
  have h0 := hY.out
  constructor
  · intro h
    simp only at h
    rw [h, norm_zero, mul_zero] at h2
    have h5 : ‖z‖ = 0 := by
      by_contra h6
      have : 0 < ‖z‖ ^ 2 := by positivity
      nlinarith
    rw [norm_eq_zero.1 h5] at h; simp at h
  · rcases (norm_nonneg z).eq_or_lt with h | h
    · simp only; rw [← h]; simp
    · simp only
      refine le_of_mul_le_mul_left ?_ h
      linarith

theorem norm_ker_le (z : KY Y) (u : ℝ) : ‖ker z u‖ ≤ (2 * Y)⁻¹ := by
  obtain ⟨h1, h2⟩ := ker_aux z u
  have h0 := hY.out
  have h3 := norm_pos_iff.2 h1
  rw [ker, norm_mul, norm_inv, ← div_eq_mul_inv, div_le_iff₀ h3, ← div_eq_inv_mul,
    le_div_iff₀ (by positivity)]
  linarith

theorem continuous_ker : Continuous fun p : KY Y × ℝ => ker p.1 p.2 := by
  have h1 : Continuous fun p : KY Y × ℝ => ln Y p.2 := (continuous_ln Y).comp continuous_snd
  have h2 : Continuous fun p : KY Y × ℝ => (p.1 : ℂ) := continuous_subtypeVal.comp continuous_fst
  exact h2.mul ((continuous_const.add (h2.mul h1)).inv₀ fun p => (ker_aux p.1 p.2).1)

theorem ker_pt (v u : ℝ) : ker (pt Y v) u = (ln Y u + ln Y v)⁻¹ := by
  have h1 := ln_ne_zero (Y := Y) v
  simp only [ker, pt]
  rw [← mul_inv_rev₀_aux h1]
where
  mul_inv_rev₀_aux {a b : ℂ} (h : a ≠ 0) : (b + a)⁻¹ = a⁻¹ * (1 + a⁻¹ * b)⁻¹ := by
    rw [← mul_inv]; congr 1; field_simp; ring

/-- The integrals `∫ ω(u)⁻¹ κ(u) φ(u) g(1/k') du`. -/
def pairInt (κ : ℝ → ℂ) (φ : ℝ →ᵇ ℂ) (g : KY Y →ᵇ ℂ) : ℂ :=
  ∫ u, (((1 + |u|) * √(1 + |u|))⁻¹ : ℝ) * (κ u * φ u * g (pt Y u))

theorem norm_pairInt_integrand {κ : ℝ → ℂ} {M : ℝ} (hM : ∀ u, ‖κ u‖ ≤ M) (φ : ℝ →ᵇ ℂ)
    (g : KY Y →ᵇ ℂ) (u : ℝ) :
    ‖((((1 + |u|) * √(1 + |u|))⁻¹ : ℝ) : ℂ) * (κ u * φ u * g (pt Y u))‖ ≤ M * ‖φ‖ * ‖g‖ * ((1 + |u|) * √(1 + |u|))⁻¹ := by
  have h0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity), mul_comm]
  gcongr
  rw [norm_mul, norm_mul]
  gcongr
  · exact hM u
  · exact φ.norm_coe_le_norm u
  · exact g.norm_coe_le_norm _

theorem integrable_pairInt {κ : ℝ → ℂ} (hκ : Continuous κ) {M : ℝ} (hM : ∀ u, ‖κ u‖ ≤ M)
    (φ : ℝ →ᵇ ℂ) (g : KY Y →ᵇ ℂ) :
    Integrable fun u => ((((1 + |u|) * √(1 + |u|))⁻¹ : ℝ) : ℂ) * (κ u * φ u * g (pt Y u)) := by
  refine (integrable_inv_wt.const_mul (M * ‖φ‖ * ‖g‖)).mono' ?_
    (Eventually.of_forall (norm_pairInt_integrand hM φ g))
  have h1 : Continuous fun u : ℝ => ((((1 + |u|) * √(1 + |u|))⁻¹ : ℝ) : ℂ) :=
    continuous_ofReal.comp ((by fun_prop : Continuous fun u : ℝ => (1 + |u|) * √(1 + |u|)).inv₀ fun u => by
      positivity)
  have h2 := g.continuous.comp (continuous_pt (Y := Y))
  exact (h1.mul ((hκ.mul φ.continuous).mul h2)).aestronglyMeasurable

theorem norm_pairInt_le {κ : ℝ → ℂ} {M : ℝ} (hM : ∀ u, ‖κ u‖ ≤ M) (φ : ℝ →ᵇ ℂ) (g : KY Y →ᵇ ℂ) :
    ‖pairInt κ φ g‖ ≤ M * 4 * ‖φ‖ * ‖g‖ := by
  refine (norm_integral_le_of_norm_le (integrable_inv_wt.const_mul _)
    (Eventually.of_forall (norm_pairInt_integrand hM φ g))).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_inv_wt]; ring

/-- `pairInt κ` as a bounded bilinear functional. -/
def pairL (κ : ℝ → ℂ) (hκ : Continuous κ) (M : ℝ) (hM : ∀ u, ‖κ u‖ ≤ M) :
    (ℝ →ᵇ ℂ) →L[ℂ] (KY Y →ᵇ ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℂ (pairInt κ)
    (fun φ φ' g => by
      unfold pairInt
      rw [← integral_add (integrable_pairInt hκ hM φ g) (integrable_pairInt hκ hM φ' g)]
      congr 1; ext u; rw [add_apply]; ring)
    (fun c φ g => by
      unfold pairInt
      rw [smul_eq_mul, ← integral_const_mul]
      congr 1; ext u; rw [smul_apply, smul_eq_mul]; ring)
    (fun φ g g' => by
      unfold pairInt
      rw [← integral_add (integrable_pairInt hκ hM φ g) (integrable_pairInt hκ hM φ g')]
      congr 1; ext u; rw [add_apply]; ring)
    fun c φ g => by
      unfold pairInt
      rw [smul_eq_mul, ← integral_const_mul]
      congr 1; ext u; rw [smul_apply, smul_eq_mul]; ring)
    (M * 4) (norm_pairInt_le hM)

theorem pairL_apply (κ : ℝ → ℂ) (hκ : Continuous κ) (M : ℝ) (hM : ∀ u, ‖κ u‖ ≤ M) (φ : ℝ →ᵇ ℂ)
    (g : KY Y →ᵇ ℂ) : pairL κ hκ M hM φ g = pairInt κ φ g := rfl

/-- The modulus of continuity of the kernel. -/
def omg (z₀ z : KY Y) : ℝ := ∫ u, ((1 + |u|) * √(1 + |u|))⁻¹ * ‖ker z u - ker z₀ u‖

theorem continuous_ker_right (z : KY Y) : Continuous (ker z) :=
  continuous_ker.comp (by fun_prop : Continuous fun u : ℝ => (z, u))

theorem continuous_omg (z₀ : KY Y) : Continuous (omg z₀) := by
  have hc : Continuous fun u : ℝ => ((1 + |u|) * √(1 + |u|))⁻¹ :=
    (by fun_prop : Continuous fun u : ℝ => (1 + |u|) * √(1 + |u|)).inv₀ fun u => by positivity
  refine continuous_of_dominated (bound := fun u => ((1 + |u|) * √(1 + |u|))⁻¹ * ((2 * Y)⁻¹ + (2 * Y)⁻¹))
    (fun z => ?_) (fun z => Eventually.of_forall fun u => ?_)
    (integrable_inv_wt.mul_const _) (Eventually.of_forall fun u => ?_)
  · exact (hc.mul ((continuous_ker_right z).sub (continuous_ker_right z₀)).norm).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity)]
    gcongr
    exact (norm_sub_le _ _).trans (add_le_add (norm_ker_le _ _) (norm_ker_le _ _))
  · exact continuous_const.mul (((continuous_ker.comp (by fun_prop :
      Continuous fun z : KY Y => (z, u))).sub continuous_const).norm)

omit hY in
theorem omg_self (z₀ : KY Y) : omg z₀ z₀ = 0 := by simp [omg]

theorem norm_pairInt_ker_sub_le (φ : ℝ →ᵇ ℂ) (g : KY Y →ᵇ ℂ) (z₀ z : KY Y) :
    ‖pairInt (ker z) φ g - pairInt (ker z₀) φ g‖ ≤ ‖φ‖ * ‖g‖ * omg z₀ z := by
  unfold pairInt omg
  rw [← integral_sub (integrable_pairInt (continuous_ker_right z) (norm_ker_le z) φ g)
    (integrable_pairInt (continuous_ker_right z₀) (norm_ker_le z₀) φ g), ← integral_const_mul]
  have hc : Continuous fun u : ℝ => ((1 + |u|) * √(1 + |u|))⁻¹ :=
    (by fun_prop : Continuous fun u : ℝ => (1 + |u|) * √(1 + |u|)).inv₀ fun u => by positivity
  refine norm_integral_le_of_norm_le (Integrable.const_mul ?_ _) (Eventually.of_forall fun u => ?_)
  · refine (integrable_inv_wt.mul_const ((2 * Y)⁻¹ + (2 * Y)⁻¹)).mono'
      (hc.mul ((continuous_ker_right z).sub (continuous_ker_right z₀)).norm).aestronglyMeasurable
      (Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
    exact (norm_sub_le _ _).trans (add_le_add (norm_ker_le _ _) (norm_ker_le _ _))
  · rw [show ((((1 + |u|) * √(1 + |u|))⁻¹ : ℝ) : ℂ) * (ker z u * φ u * g (pt Y u)) -
      ((((1 + |u|) * √(1 + |u|))⁻¹ : ℝ) : ℂ) * (ker z₀ u * φ u * g (pt Y u)) =
      ((((1 + |u|) * √(1 + |u|))⁻¹ : ℝ) : ℂ) * ((ker z u - ker z₀ u) * φ u * g (pt Y u)) by ring]
    rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity), norm_mul, norm_mul]
    calc _ ≤ ((1 + |u|) * √(1 + |u|))⁻¹ * (‖ker z u - ker z₀ u‖ * ‖φ‖ * ‖g‖) := by
          gcongr
          · exact φ.norm_coe_le_norm u
          · exact g.norm_coe_le_norm _
      _ = _ := by ring

/-- The function `T φ g`. -/
def TmFun (φ : ℝ →ᵇ ℂ) (g : KY Y →ᵇ ℂ) : KY Y →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z => pairInt (ker z) φ g) (by
    refine continuous_iff_continuousAt.2 fun z₀ => tendsto_iff_norm_sub_tendsto_zero.2 ?_
    have h1 : Tendsto (fun z => ‖φ‖ * ‖g‖ * omg z₀ z) (𝓝 z₀) (𝓝 0) := by
      have := ((continuous_omg z₀).tendsto z₀).const_mul (‖φ‖ * ‖g‖)
      rwa [omg_self, mul_zero] at this
    exact squeeze_zero (fun _ => norm_nonneg _) (norm_pairInt_ker_sub_le φ g z₀) h1)
    ((2 * Y)⁻¹ * 4 * ‖φ‖ * ‖g‖) fun z => norm_pairInt_le (norm_ker_le z) φ g

theorem TmFun_apply (φ : ℝ →ᵇ ℂ) (g : KY Y →ᵇ ℂ) (z : KY Y) :
    TmFun φ g z = pairL (ker z) (continuous_ker_right z) _ (norm_ker_le z) φ g := rfl

/-- The Marchenko operator. -/
def Tm : (ℝ →ᵇ ℂ) →L[ℂ] (KY Y →ᵇ ℂ) →L[ℂ] (KY Y →ᵇ ℂ) :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℂ TmFun
    (fun φ φ' g => by ext z; simp [TmFun_apply])
    (fun c φ g => by ext z; simp [TmFun_apply])
    (fun φ g g' => by ext z; simp [TmFun_apply])
    fun c φ g => by ext z; simp [TmFun_apply])
    ((2 * Y)⁻¹ * 4) fun φ g => (BoundedContinuousFunction.norm_le (by
      have := hY.out; positivity)).2 fun z => norm_pairInt_le (norm_ker_le z) φ g

theorem Tm_apply (φ : ℝ →ᵇ ℂ) (g : KY Y →ᵇ ℂ) (z : KY Y) : Tm φ g z = pairInt (ker z) φ g := rfl

theorem norm_Tm_le (φ : ℝ →ᵇ ℂ) : ‖(Tm φ : (KY Y →ᵇ ℂ) →L[ℂ] (KY Y →ᵇ ℂ))‖ ≤
    (2 * Y)⁻¹ * 4 * ‖φ‖ := by
  have h0 := hY.out
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g =>
    (BoundedContinuousFunction.norm_le (by positivity)).2 fun z =>
      norm_pairInt_le (norm_ker_le z) φ g

/-- The Marchenko operator is compact. -/
theorem isCompactOperator_Tm (φ : ℝ →ᵇ ℂ) :
    IsCompactOperator (Tm φ : (KY Y →ᵇ ℂ) →L[ℂ] (KY Y →ᵇ ℂ)) := by
  have h0 := hY.out
  refine (isCompactOperator_iff_isCompact_closure_image_ball
    ((Tm φ : (KY Y →ᵇ ℂ) →L[ℂ] (KY Y →ᵇ ℂ)) : (KY Y →ᵇ ℂ) →ₗ[ℂ] (KY Y →ᵇ ℂ)) one_pos).2 ?_
  refine BoundedContinuousFunction.arzela_ascoli
    (Metric.closedBall (0 : ℂ) ((2 * Y)⁻¹ * 4 * ‖φ‖)) (isCompact_closedBall _ _) _ ?_ ?_
  · rintro _ z ⟨g, hg, rfl⟩
    have h1 : ‖g‖ ≤ 1 := by simpa using (mem_ball_zero_iff.1 hg).le
    rw [mem_closedBall_zero_iff]
    refine (norm_pairInt_le (norm_ker_le z) φ g).trans ?_
    exact mul_le_of_le_one_right (by positivity) h1
  · intro z₀
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    have h1 : Tendsto (fun z => ‖φ‖ * omg z₀ z) (𝓝 z₀) (𝓝 0) := by
      have := ((continuous_omg z₀).tendsto z₀).const_mul (‖φ‖)
      rwa [omg_self, mul_zero] at this
    filter_upwards [h1.eventually_lt_const hε] with z hz
    rintro ⟨_, g, hg, rfl⟩
    have h2 : ‖g‖ ≤ 1 := by simpa using (mem_ball_zero_iff.1 hg).le
    rw [dist_comm, dist_eq_norm]
    refine lt_of_le_of_lt (norm_pairInt_ker_sub_le φ g z₀ z) (lt_of_le_of_lt ?_ hz)
    have h3 : 0 ≤ omg z₀ z := integral_nonneg fun u => by positivity
    calc _ ≤ ‖φ‖ * 1 * omg z₀ z := by gcongr
      _ = _ := by ring

/-- The Fredholm alternative for the Marchenko equation. -/
theorem isUnit_one_sub_Tm (φ : ℝ →ᵇ ℂ) (h : ∀ g : KY Y →ᵇ ℂ, Tm φ g = g → g = 0) :
    IsUnit (1 - (Tm φ : (KY Y →ᵇ ℂ) →L[ℂ] (KY Y →ᵇ ℂ))) := by
  rcases (isCompactOperator_Tm (Y := Y) φ).hasEigenvalue_or_mem_resolventSet one_ne_zero
    with h1 | h1
  · obtain ⟨g, hg⟩ := h1.exists_hasEigenvector
    exact absurd (h g (by simpa using hg.apply_eq_smul)) hg.2
  · have := spectrum.mem_resolventSet_iff.1 h1
    simpa using this

end RapidDecay
