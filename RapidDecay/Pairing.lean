module

public import RapidDecay.Removable

/-!
# Scattering data and the pairing lemma

`ScatData w b K` lists the properties of `w = 2ik D`, `b = -2ik B` that hold for every real
superexponentially decreasing potential with eigenvalues `-κ²`, `κ ∈ K`. The pairing lemma says
that a solution `α`, `γ` of the homogeneous factorization problem
`2ik γ(k) = w(k) α(-k) - b(k) e^{2ikx} α(k)`, where `α`, `γ` are entire and `O(1/|k|)` in the closed
upper half-plane, is zero. It gives the uniqueness of the potential, the solvability of the
Marchenko equation and the agreement of the constructions at the two ends.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

/-- Properties of the scattering data `w = 2ik D`, `b = -2ik B`. -/
structure ScatData (w b : ℂ → ℂ) (K : Finset ℝ) : Prop where
  dw : Differentiable ℂ w
  db : Differentiable ℂ b
  unit : ∀ k, w k * w (-k) - b k * b (-k) = 4 * k ^ 2
  symw : ∀ k, w (-conj k) = conj (w k)
  symb : ∀ k, b (-conj k) = conj (b k)
  zero : b 0 = w 0
  pos : ∀ κ ∈ K, 0 < κ
  zeros : ∀ k : ℂ, 0 < k.im → w k = 0 → ∃ κ ∈ K, k = κ * I
  eig : ∀ κ ∈ K, w (κ * I) = 0 ∧ ∃ N : ℝ, 0 < N ∧ N * deriv w (κ * I) = I * b (κ * I)
  asym : ∃ C : ℝ, ∀ k : ℂ, 0 ≤ k.im → ‖w k - 2 * I * k‖ ≤ C

namespace ScatData

variable {w b : ℂ → ℂ} {K : Finset ℝ}

theorem norm_sq (h : ScatData w b K) (u : ℝ) : ‖w u‖ ^ 2 = 4 * u ^ 2 + ‖b u‖ ^ 2 := by
  have h1 := h.unit u
  have h2 := h.symw u
  have h3 := h.symb u
  rw [conj_ofReal] at h2 h3
  rw [h2, h3, mul_conj, mul_conj, normSq_eq_norm_sq, normSq_eq_norm_sq] at h1
  have h4 : ‖w u‖ ^ 2 - ‖b u‖ ^ 2 = 4 * u ^ 2 := by exact_mod_cast h1
  linarith

theorem real_ne (h : ScatData w b K) {u : ℝ} (hu : u ≠ 0) : w u ≠ 0 := by
  intro h0
  have := h.norm_sq u
  rw [h0, norm_zero] at this
  have : 0 < u ^ 2 := by positivity
  nlinarith [sq_nonneg ‖b u‖]

theorem ne_zero (h : ScatData w b K) {k : ℂ} (hk : 0 ≤ k.im) (hk0 : k ≠ 0)
    (hK : ∀ κ ∈ K, k ≠ κ * I) : w k ≠ 0 := by
  rcases hk.lt_or_eq with h1 | h1
  · intro h0
    obtain ⟨κ, hκ, e⟩ := h.zeros k h1 h0
    exact hK κ hκ e
  · have e : k = (k.re : ℂ) := by apply Complex.ext <;> simp [← h1]
    rw [e]
    exact h.real_ne fun h2 => hk0 (by rw [e, h2]; simp)

theorem eig' (h : ScatData w b K) {κ : ℝ} (hκ : κ ∈ K) :
    w (κ * I) = 0 ∧ deriv w (κ * I) ≠ 0 := by
  obtain ⟨h0, N, hN, h1⟩ := h.eig κ hκ
  refine ⟨h0, fun h2 => ?_⟩
  have h3 := h.unit (κ * I)
  rw [h2, mul_zero] at h1
  have h4 : b (κ * I) = 0 := by simpa using h1.symm
  rw [h0, h4, zero_mul, zero_mul, sub_zero] at h3
  have := (h.pos κ hκ).ne'
  simp [this] at h3

/-- `|b/w| ≤ 1` on the real line, with strict inequality away from zero. -/
theorem ratio_lt (h : ScatData w b K) {u : ℝ} (hu : u ≠ 0) : ‖b u / w u‖ < 1 := by
  have h1 := h.norm_sq u
  have h2 : 0 < ‖w u‖ := norm_pos_iff.2 (h.real_ne hu)
  rw [norm_div, div_lt_one h2]
  have : 0 < u ^ 2 := by positivity
  exact lt_of_pow_lt_pow_left₀ 2 h2.le (by linarith)

theorem tendsto_sq_div (h : ScatData w b K) :
    Tendsto (fun z => z ^ 2 / w z) (𝓝[≠] 0) (𝓝 0) := by
  by_cases h0 : w 0 = 0
  · have h1 := (h.dw 0).hasDerivAt.tendsto_slope
    have hne : deriv w 0 ≠ 0 := by
      intro hd
      rw [hd] at h1
      have h2 : Tendsto (fun u : ℝ => (u : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · exact ((continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds)
        · filter_upwards [self_mem_nhdsWithin] with u hu
          simpa using hu
      have h3 := (h1.comp h2).norm
      rw [norm_zero] at h3
      refine absurd (ge_of_tendsto h3 (b := 1) ?_) (by norm_num)
      filter_upwards [self_mem_nhdsWithin] with u hu
      have hu0 : 0 < |u| := abs_pos.2 hu
      rw [Function.comp_apply, slope_def_field, h0, sub_zero, sub_zero, norm_div, norm_real,
        Real.norm_eq_abs, le_div_iff₀ hu0, one_mul]
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [h.norm_sq, sq_abs]; nlinarith [sq_nonneg ‖b u‖, sq_nonneg u]
    have h2 : Tendsto (fun z : ℂ => z) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have h3 := h2.mul (h1.inv₀ hne)
    rw [zero_mul] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have : z ≠ 0 := hz
    rw [slope_def_field, h0, sub_zero, sub_zero, inv_div]
    field_simp
  · have : ContinuousAt (fun z => z ^ 2 / w z) 0 :=
      (continuousAt_id.pow 2).div h.dw.continuous.continuousAt h0
    have h1 := this.tendsto
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div] at h1
    exact h1.mono_left nhdsWithin_le_nhds

theorem norm_w_ge (h : ScatData w b K) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ k : ℂ, 0 ≤ k.im → R ≤ ‖k‖ → ‖k‖ ≤ ‖w k‖ := by
  obtain ⟨C, hC⟩ := h.asym
  refine ⟨max 1 C, le_max_left _ _, fun k hk hR => ?_⟩
  have h1 := hC k hk
  have h2 := norm_sub_norm_le (2 * I * k) (w k)
  rw [norm_sub_rev, norm_mul, norm_mul, norm_I, norm_ofNat] at h2
  linarith [(le_max_right _ _).trans hR]

/-- Entire functions that agree on `ℝ ∖ {0}` are equal. -/
theorem _root_.RapidDecay.eq_of_eq_real {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (hfg : ∀ u : ℝ, u ≠ 0 → f u = g u) : f = g := by
  refine (hf.differentiableOn.analyticOnNhd isOpen_univ).eq_of_frequently_eq (z₀ := 0)
    (hg.differentiableOn.analyticOnNhd isOpen_univ) ?_
  have ht : Tendsto (fun u : ℝ => (u : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2
      ⟨(continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu
    simpa using hu
  refine ht.frequently (Eventually.frequently ?_)
  filter_upwards [self_mem_nhdsWithin] with u hu using hfg u hu

theorem nonneg_of_bound {α : ℂ → ℂ} {R C : ℝ}
    (bα : ∀ k : ℂ, 0 ≤ k.im → R ≤ ‖k‖ → ‖α k‖ ≤ C / ‖k‖) : 0 ≤ C := by
  have h1 := (norm_nonneg _).trans (bα ((max R 1 : ℝ) : ℂ) (by simp) (by
    rw [norm_real]; exact (le_max_left _ _).trans (le_abs_self _)))
  have h2 : 0 < ‖((max R 1 : ℝ) : ℂ)‖ := by
    rw [norm_real, Real.norm_eq_abs, abs_pos]
    exact (lt_of_lt_of_le one_pos (le_max_right R 1)).ne'
  by_contra h3
  exact absurd h1 (not_le.2 (div_neg_of_neg_of_pos (not_le.1 h3) h2))

/-- The residues at the eigenvalues contribute with a negative sign. -/
theorem residues_nonpos (h : ScatData w b K) {x : ℝ} {α γ : ℂ → ℂ}
    (hrel : ∀ k, 2 * I * k * γ k = w k * α (-k) - b k * cexp (2 * I * k * x) * α k) :
    (∑ κ ∈ K, 2 * Real.pi * I * (2 * I * (κ * I) * γ (κ * I) * conj (α (-conj (κ * I : ℂ))) /
      deriv w (κ * I))).re ≤ 0 := by
  set N : ℂ → ℂ := fun k => 2 * I * k * γ k * conj (α (-conj k))
  rw [re_sum]
  refine Finset.sum_nonpos fun κ hκ => ?_
  obtain ⟨hw0, n, hn, hsgn⟩ := h.eig κ hκ
  have hd := (h.eig' hκ).2
  have e1 : N (κ * I) = -(b (κ * I) * cexp (2 * I * (κ * I) * x) * α (κ * I)) *
      conj (α (κ * I)) := by
    have e2 : conj (α (-conj (κ * I : ℂ))) = conj (α (κ * I)) := by simp
    simp only [N]
    rw [hrel, hw0, e2]; ring
  have e3 : cexp (2 * I * (κ * I) * x) = (Real.exp (-2 * κ * x) : ℂ) := by
    rw [ofReal_exp]; congr 1; push_cast; linear_combination (2 * κ * x : ℂ) * I_sq
  have e4 : b (κ * I) / deriv w (κ * I) = -(I * n) := by
    rw [div_eq_iff hd]
    linear_combination I * hsgn + b (κ * I) * I_sq
  have e5 : 2 * Real.pi * I * (N (κ * I) / deriv w (κ * I)) =
      ((-(2 * Real.pi * n * Real.exp (-2 * κ * x) * ‖α (κ * I)‖ ^ 2) : ℝ) : ℂ) := by
    rw [e1, e3]
    have e6 : α (κ * I) * conj (α (κ * I)) = ((‖α (κ * I)‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_conj, normSq_eq_norm_sq]
    rw [show -(b (κ * I) * (Real.exp (-2 * κ * x) : ℂ) * α (κ * I)) * conj (α (κ * I)) /
      deriv w (κ * I) = -(b (κ * I) / deriv w (κ * I)) * (Real.exp (-2 * κ * x) : ℂ) *
        (α (κ * I) * conj (α (κ * I))) by ring, e4, e6]
    push_cast
    linear_combination (2 * Real.pi * n * cexp (-2 * κ * x) * ‖α (κ * I)‖ ^ 2 : ℂ) * I_sq
  change (2 * Real.pi * I * (N (κ * I) / deriv w (κ * I))).re ≤ 0
  rw [e5, ofReal_re]
  have := Real.pi_pos
  have : 0 ≤ 2 * Real.pi * n * Real.exp (-2 * κ * x) * ‖α (κ * I)‖ ^ 2 := by positivity
  linarith

theorem integrable_sq {α : ℂ → ℂ} (hαc : Continuous α) {R C : ℝ}
    (hb : ∀ u : ℝ, R ≤ |u| → ‖α ((-u : ℝ))‖ ≤ C / |u|) :
    Integrable fun u : ℝ => ‖α ((-u : ℝ))‖ ^ 2 := by
  set A : ℝ → ℝ := fun u => ‖α ((-u : ℝ))‖ ^ 2
  have hAc : Continuous A := by fun_prop
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -max R 1) (b := max R 1)).exists_bound_of_continuousOn
    (f := fun u : ℝ => α ((-u : ℝ) : ℂ)) (by fun_prop)
  refine (integrable_inv_one_add_sq.const_mul (2 * C ^ 2 + M ^ 2 * (1 + (max R 1) ^ 2))).mono'
    hAc.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  rcases le_total (max R 1) |u| with hu | hu
  · have h1 := hb u ((le_max_left _ _).trans hu)
    have h2 : 1 ≤ |u| := (le_max_right _ _).trans hu
    have h4 : A u ≤ C ^ 2 / u ^ 2 := by
      calc A u ≤ (C / |u|) ^ 2 := by simp only [A]; gcongr
        _ = _ := by rw [div_pow, sq_abs]
    have h5 : 1 ≤ u ^ 2 := by rw [← sq_abs]; exact one_le_pow₀ h2
    calc A u * (1 + u ^ 2) ≤ C ^ 2 / u ^ 2 * (u ^ 2 + u ^ 2) := by gcongr
      _ = 2 * C ^ 2 := by
          have : u ≠ 0 := by rintro rfl; norm_num at h5
          field_simp; ring
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have h1 := hM u (abs_le.1 hu)
    have h2 : u ^ 2 ≤ (max R 1) ^ 2 := sq_le_sq' (abs_le.1 hu).1 (abs_le.1 hu).2
    calc A u * (1 + u ^ 2) ≤ M ^ 2 * (1 + (max R 1) ^ 2) := by simp only [A]; gcongr
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

theorem quotient_bound {C : ℝ} (hC : 0 ≤ C) {k g a W : ℂ} (r3 : 1 ≤ ‖k‖) (h2 : ‖k‖ ≤ ‖W‖)
    (hg : ‖g‖ ≤ C / ‖k‖) (h1 : ‖a‖ ≤ C / ‖k‖) :
    ‖2 * I * k * g * a / W‖ ≤ 4 * C ^ 2 / (1 + ‖k‖ ^ 2) := by
  rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_I, norm_ofNat]
  calc _ ≤ 2 * 1 * ‖k‖ * (C / ‖k‖) * (C / ‖k‖) / ‖k‖ := by
        gcongr
    _ = 2 * C ^ 2 / ‖k‖ ^ 2 := by field_simp
    _ ≤ _ := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_nonneg (sq_nonneg C) (sub_nonneg.2 (one_le_pow₀ r3 : 1 ≤ ‖k‖ ^ 2))]

/-- The lower bound for the real part of the integrand. -/
theorem re_quotient_ge (h : ScatData w b K) {x : ℝ} {α γ : ℂ → ℂ}
    (hrel : ∀ k, 2 * I * k * γ k = w k * α (-k) - b k * cexp (2 * I * k * x) * α k) {u : ℝ}
    (hu : u ≠ 0) :
    ‖α (-u)‖ ^ 2 - (‖b u / w u‖ * ‖α (-u)‖ ^ 2 + ‖b u / w u‖ * ‖α u‖ ^ 2) / 2 ≤
      (2 * I * u * γ u * conj (α (-conj (u : ℂ))) / w u).re := by
  have hwu := h.real_ne hu
  have e1 : 2 * I * u * γ u * conj (α (-conj (u : ℂ))) / w u = α (-u) * conj (α (-u)) -
      b u / w u * cexp (2 * I * u * x) * α u * conj (α (-u)) := by
    rw [hrel, conj_ofReal]; field_simp
  rw [e1, sub_re, mul_conj, ofReal_re, normSq_eq_norm_sq]
  have h1 := (re_le_norm (b u / w u * cexp (2 * I * u * x) * α u * conj (α (-u))))
  have h2 : ‖cexp (2 * I * u * x)‖ = 1 := by
    rw [Complex.norm_exp]; simp
  rw [norm_mul, norm_mul, norm_mul, h2, mul_one, RCLike.norm_conj] at h1
  have h5 : 0 ≤ ‖b u / w u‖ := norm_nonneg _
  nlinarith [mul_nonneg h5 (sq_nonneg (‖α u‖ - ‖α (-u)‖))]

/-- **The pairing lemma.** -/
theorem pairing (h : ScatData w b K) {x : ℝ} {α γ : ℂ → ℂ} (hα : Differentiable ℂ α)
    (hγ : Differentiable ℂ γ)
    (hrel : ∀ k, 2 * I * k * γ k = w k * α (-k) - b k * cexp (2 * I * k * x) * α k)
    {R C : ℝ} (bα : ∀ k : ℂ, 0 ≤ k.im → R ≤ ‖k‖ → ‖α k‖ ≤ C / ‖k‖)
    (bγ : ∀ k : ℂ, 0 ≤ k.im → R ≤ ‖k‖ → ‖γ k‖ ≤ C / ‖k‖) : α = 0 := by
  set αs : ℂ → ℂ := fun k => conj (α (-conj k))
  have hαs : Differentiable ℂ αs := by
    intro k
    have h1 : DifferentiableAt ℂ (fun z => α (-z)) (conj k) :=
      (hα _).comp _ differentiable_neg.differentiableAt
    simpa [Function.comp_def, αs] using h1.conj_conj
  set N : ℂ → ℂ := fun k => 2 * I * k * γ k * αs k
  have hN : Differentiable ℂ N := by fun_prop
  obtain ⟨R₀, hR₀, hw⟩ := h.norm_w_ge
  have hγc := hγ.continuous
  have hαsc := hαs.continuous
  have h0 : Tendsto (fun z => z * (N z / w z)) (𝓝[≠] 0) (𝓝 0) := by
    have h1 : Tendsto (fun z => 2 * I * γ z * αs z) (𝓝[≠] 0) (𝓝 (2 * I * γ 0 * αs 0)) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    have h2 := h1.mul h.tendsto_sq_div
    rw [mul_zero] at h2
    exact h2.congr fun z => by simp only [N]; ring
  have hC : 0 ≤ C := nonneg_of_bound bα
  have hb : ∀ k : ℂ, 0 ≤ k.im → max R R₀ ≤ ‖k‖ → ‖N k / w k‖ ≤ 4 * C ^ 2 / (1 + ‖k‖ ^ 2) :=
    fun k hk hR => quotient_bound hC (hR₀.trans ((le_max_right _ _).trans hR))
      (hw k hk ((le_max_right _ _).trans hR)) (bγ k hk ((le_max_left _ _).trans hR)) (by
        simpa [αs] using bα (-conj k) (by simpa using hk)
          (by simpa using (le_max_left _ _).trans hR))
  obtain ⟨hi, hint⟩ := integral_quotient hN h.dw h.pos (fun k hk hk0 hK => h.ne_zero hk hk0 hK)
    (fun κ hκ => h.eig' hκ) h0 hb
  have hle : (∫ u : ℝ, N u / w u).re ≤ 0 := by
    rw [hint]
    exact h.residues_nonpos hrel
  -- the lower bound for the real part
  set A : ℝ → ℝ := fun u => ‖α ((-u : ℝ))‖ ^ 2
  set r : ℝ → ℝ := fun u => ‖b u / w u‖
  have hαc := hα.continuous
  have hAc : Continuous A := by fun_prop
  have hae : ∀ᵐ u : ℝ, u ≠ 0 := by simp [ae_iff, measure_singleton]
  have hAi : Integrable A := integrable_sq hαc fun u hu => by
    simpa using bα ((-u : ℝ) : ℂ) (by simp) (by simpa using hu)
  have hrm : Measurable r := by
    have h1 := h.dw.continuous.measurable.comp measurable_ofReal
    have h2 := h.db.continuous.measurable.comp measurable_ofReal
    exact (h2.div h1).norm
  have hr1 : ∀ᵐ u, r u < 1 := hae.mono fun u hu => h.ratio_lt hu
  have hrA : ∀ B : ℝ → ℝ, Integrable B → Integrable fun u => r u * B u := fun B hB =>
    hB.norm.mono' (hrm.aestronglyMeasurable.mul hB.1) (hr1.mono fun u hu => by
      rw [norm_mul, Real.norm_of_nonneg (norm_nonneg _ : 0 ≤ r u)]
      exact mul_le_of_le_one_left (norm_nonneg _) hu.le)
  have hreven : ∀ u, r (-u) = r u := by
    intro u
    have h1 := h.symw u; have h2 := h.symb u
    rw [conj_ofReal] at h1 h2
    simp only [r]; push_cast
    rw [h1, h2, ← map_div₀, RCLike.norm_conj]
  have hlow : ∀ᵐ u : ℝ, A u - (r u * A u + r u * A (-u)) / 2 ≤ (N u / w u).re :=
    hae.mono fun u hu => by
      simpa [A, N, αs, r] using h.re_quotient_ge hrel hu
  have hA' : Integrable fun u => A (-u) := hAi.comp_neg
  have i1 := hrA A hAi
  have i2 := hrA _ hA'
  have hfin : ∫ u, (1 - r u) * A u ≤ 0 := by
    have e1 : ∫ u, r u * A (-u) = ∫ u, r u * A u := by
      rw [← integral_neg_eq_self]; simp [hreven]
    have e2 : ∫ u, (1 - r u) * A u = ∫ u, (A u - (r u * A u + r u * A (-u)) / 2) := by
      rw [integral_sub hAi ((i1.fun_add i2).div_const 2), integral_div, integral_add i1 i2, e1]
      simp_rw [sub_mul, one_mul]
      rw [integral_sub hAi i1]; ring
    rw [e2]
    refine (integral_mono_ae (hAi.sub ((i1.fun_add i2).div_const 2)) hi.re hlow).trans ?_
    have := integral_re hi
    simp only [RCLike.re_eq_complex_re] at this
    rw [show (∫ u : ℝ, RCLike.re (N u / w u)) = _ from this]
    exact hle
  have hnn : 0 ≤ᵐ[volume] fun u => (1 - r u) * A u := hr1.mono fun u hu =>
    mul_nonneg (by linarith) (by positivity)
  have hint1 : Integrable fun u => (1 - r u) * A u := by
    simp_rw [sub_mul, one_mul]; exact hAi.sub i1
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnn hint1).1
    (le_antisymm hfin (integral_nonneg_of_ae hnn))
  have hA0 : A = 0 := by
    refine (Continuous.ae_eq_iff_eq volume hAc continuous_zero).1 ?_
    filter_upwards [hz, hr1] with u hu hu1
    exact (mul_eq_zero.1 hu).resolve_left (by linarith)
  exact eq_of_eq_real hα (differentiable_const 0) fun u _ => by
    have := congrFun hA0 (-u)
    simpa [A] using this

end ScatData

end RapidDecay
