module

public import RapidDecay.Pairing
public import RapidDecay.LineEq

/-!
# The factorization problem

For scattering data `w`, `b` and real `x` we look for entire `α`, `γ` with
`2ik γ(k) = w(k) α(-k) - b(k) e^{2ikx} α(k)` that are `ε + O(1/|k|)` in the closed upper half-plane.
For the data of a potential and `ε = 1` the solution is `α = a₊(x,·)`, `γ = a₋(x,·)`. The solution is
unique; solutions of the Marchenko equation on a line give solutions of this problem.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

/-- `α, γ` solve the factorization problem with data `w, b` at the point `x`. -/
structure FP (w b : ℂ → ℂ) (x : ℝ) (ε : ℂ) (α γ : ℂ → ℂ) : Prop where
  da : Differentiable ℂ α
  dg : Differentiable ℂ γ
  rel : ∀ k, 2 * I * k * γ k = w k * α (-k) - b k * cexp (2 * I * k * x) * α k
  bound : ∃ R C : ℝ, ∀ k : ℂ, 0 ≤ k.im → R ≤ ‖k‖ →
    ‖α k - ε‖ ≤ C / ‖k‖ ∧ ‖γ k - ε‖ ≤ C / ‖k‖

variable {w b : ℂ → ℂ} {K : Finset ℝ} {x : ℝ} {ε : ℂ} {α γ α' γ' : ℂ → ℂ}

/-- The solution of the factorization problem is unique. -/
theorem FP.unique (h : ScatData w b K) (h1 : FP w b x ε α γ) (h2 : FP w b x ε α' γ') :
    α = α' ∧ γ = γ' := by
  obtain ⟨R₁, C₁, b1⟩ := h1.bound
  obtain ⟨R₂, C₂, b2⟩ := h2.bound
  have hα : (fun k => α k - α' k) = 0 := by
    refine h.pairing (x := x) (γ := fun k => γ k - γ' k) (R := max R₁ R₂) (C := C₁ + C₂)
      (h1.da.sub h2.da) (h1.dg.sub h2.dg) (fun k => ?_) (fun k hk hR => ?_) fun k hk hR => ?_
    · linear_combination h1.rel k - h2.rel k
    all_goals
      have e1 := b1 k hk ((le_max_left _ _).trans hR)
      have e2 := b2 k hk ((le_max_right _ _).trans hR)
      rw [add_div]
    · calc ‖α k - α' k‖ = ‖(α k - ε) - (α' k - ε)‖ := by ring_nf
        _ ≤ _ := (norm_sub_le _ _).trans (add_le_add e1.1 e2.1)
    · calc ‖γ k - γ' k‖ = ‖(γ k - ε) - (γ' k - ε)‖ := by ring_nf
        _ ≤ _ := (norm_sub_le _ _).trans (add_le_add e1.2 e2.2)
  have hα' : α = α' := funext fun k => sub_eq_zero.1 (congrFun hα k)
  refine ⟨hα', ?_⟩
  have hne : ∀ k ≠ 0, γ k = γ' k := fun k hk => by
    have e := h1.rel k
    rw [hα', ← h2.rel k] at e
    exact mul_left_cancel₀ (by simpa using hk) e
  refine Continuous.ext_on (dense_compl_singleton (0 : ℂ)) h1.dg.continuous h2.dg.continuous
    fun k hk => hne k hk

/-- Symmetry about the imaginary axis. -/
theorem FP.conj (h : ScatData w b K) (h1 : FP w b x 1 α γ) (k : ℂ) :
    α (-conj k) = conj (α k) ∧ γ (-conj k) = conj (γ k) := by
  have hd : ∀ f : ℂ → ℂ, Differentiable ℂ f → Differentiable ℂ fun k => conj (f (-conj k)) := by
    intro f hf k
    have h1 : DifferentiableAt ℂ (fun z => f (-z)) (conj k) :=
      (hf _).comp _ differentiable_neg.differentiableAt
    simpa [Function.comp_def] using h1.conj_conj
  have h2 : FP w b x 1 (fun k => conj (α (-conj k))) fun k => conj (γ (-conj k)) := by
    refine ⟨hd _ h1.da, hd _ h1.dg, fun k => ?_, ?_⟩
    · have e := congrArg conj (h1.rel (-conj k))
      rw [h.symw, h.symb] at e
      simp only [map_mul, map_sub, map_neg, conj_conj, conj_I, ← exp_conj, conj_ofReal,
        map_ofNat] at e
      rw [map_neg, neg_neg]
      rw [show 2 * I * k * (starRingEnd ℂ) (γ (-(starRingEnd ℂ) k)) =
        2 * -I * -k * (starRingEnd ℂ) (γ (-(starRingEnd ℂ) k)) by ring, e, neg_neg]
      ring_nf
    · obtain ⟨R, C, hb⟩ := h1.bound
      refine ⟨R, C, fun k hk hR => ?_⟩
      have := hb (-conj k) (by simpa using hk) (by simpa using hR)
      rw [norm_neg, RCLike.norm_conj] at this
      constructor
      · rw [← RCLike.norm_conj]; simpa using this.1
      · rw [← RCLike.norm_conj]; simpa using this.2
  obtain ⟨e1, e2⟩ := FP.unique h h1 h2
  constructor
  · have := congrFun e1 (-conj k); simpa using this
  · have := congrFun e2 (-conj k); simpa using this

/-- Reflection of the line exchanges `α` and `γ`. -/
theorem FP.refl (h : ScatData w b K) (h1 : FP w b x ε α γ) :
    FP w (fun k => b (-k)) (-x) ε γ α := by
  refine ⟨h1.dg, h1.da, fun k => ?_, ?_⟩
  · rcases eq_or_ne k 0 with rfl | hk
    · have := h.zero; simp [this]
    · have e1 := h1.rel k
      have e2 := h1.rel (-k)
      have e3 := h.unit k
      have e4 : cexp (2 * I * k * x) * cexp (2 * I * -k * x) = 1 := by
        rw [← Complex.exp_add]; ring_nf; simp
      rw [neg_neg] at e2
      have e5 : cexp (2 * I * k * ((-x : ℝ) : ℂ)) = cexp (2 * I * -k * x) := by
        congr 1; push_cast; ring
      rw [e5]
      have hk2 : -(2 * I * k) ≠ 0 := by simpa using hk
      refine mul_left_cancel₀ hk2 ?_
      linear_combination -w k * e2 - b (-k) * cexp (2 * I * -k * x) * e1 - α k * e3 +
        b (-k) * b k * α k * e4 - 4 * k ^ 2 * α k * I_sq
  · obtain ⟨R, C, hb⟩ := h1.bound
    exact ⟨R, C, fun k hk hR => (hb k hk hR).symm⟩

/-- Reflected data. -/
theorem ScatData.refl (h : ScatData w b K) : ScatData w (fun k => b (-k)) K := by
  refine ⟨h.dw, h.db.comp differentiable_neg, fun k => ?_, h.symw, fun k => ?_, ?_, h.pos,
    h.zeros, fun κ hκ => ?_, h.asym⟩
  · have := h.unit k; simp only [neg_neg]; linear_combination this
  · have := h.symb (-k); simpa using this
  · simpa using h.zero
  · obtain ⟨h0, N, hN, h1⟩ := h.eig κ hκ
    have hd := (h.eig' hκ).2
    have hκ0 : (κ : ℂ) ≠ 0 := by exact_mod_cast (h.pos κ hκ).ne'
    have hr : ((b (κ * I)).re : ℂ) = b (κ * I) := by
      have := h.symb (κ * I)
      rw [show -conj (κ * I : ℂ) = κ * I by simp] at this
      exact conj_eq_iff_re.1 this.symm
    have h3 := h.unit (κ * I)
    rw [h0, zero_mul, zero_sub] at h3
    have hb0 : b (κ * I) ≠ 0 := by
      intro h4; rw [h4, mul_zero] at h1
      exact hd ((mul_eq_zero.1 h1).resolve_left (by exact_mod_cast hN.ne'))
    have hb0' : (b (κ * I)).re ≠ 0 := by
      intro h4; rw [h4] at hr; exact hb0 (by simpa using hr.symm)
    refine ⟨h0, 4 * κ ^ 2 * N / (b (κ * I)).re ^ 2, by have := h.pos κ hκ; positivity, ?_⟩
    push_cast
    rw [hr]
    field_simp
    linear_combination 4 * κ ^ 2 * h1 + I * b (κ * I) * h3 + 4 * κ ^ 2 * I * b (κ * I) * I_sq

/-- The multiplier of the Marchenko equation: `m(k) = (i/2π) (b/w)(k) e^{2ikx}`. -/
def mrc (w b : ℂ → ℂ) (x : ℝ) (k : ℂ) : ℂ := I / (2 * Real.pi) * (b k / w k) * cexp (2 * I * k * x)

/-- Decay of `b` in horizontal strips. -/
def StripDecay (b : ℂ → ℂ) : Prop :=
  ∀ Y : ℝ, ∃ C : ℝ, ∀ k : ℂ, |k.im| ≤ Y → ‖b k‖ ≤ C * ((1 + ‖k‖) ^ 3)⁻¹

theorem StripDecay.refl (h : StripDecay b) : StripDecay fun k => b (-k) := fun Y => by
  obtain ⟨C, hC⟩ := h Y
  exact ⟨C, fun k hk => by simpa using hC (-k) (by simpa using hk)⟩

theorem inv_pow_four_le (k : ℂ) : ((1 + ‖k‖) ^ 4)⁻¹ ≤ ((1 + ‖k‖) ^ 3)⁻¹ := by
  gcongr
  · linarith [norm_nonneg k]
  · norm_num

theorem StripDecay.of_four (h : ∀ Y : ℝ, ∃ C : ℝ, ∀ k : ℂ, |k.im| ≤ Y →
    ‖b k‖ ≤ C * ((1 + ‖k‖) ^ 4)⁻¹) : StripDecay b := fun Y => by
  obtain ⟨C, hC⟩ := h Y
  refine ⟨C, fun k hk => (hC k hk).trans ?_⟩
  have C0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hC k hk)) (by positivity)
  exact mul_le_mul_of_nonneg_left (inv_pow_four_le k) C0

/-- A lower bound for `w` above all zeros. -/
theorem ScatData.exists_lower (h : ScatData w b K) {Y₀ : ℝ} (hY₀ : 0 < Y₀) (hK : ∀ κ ∈ K, κ < Y₀)
    (Y : ℝ) : ∃ c : ℝ, 0 < c ∧ ∀ k ∈ strip Y₀ Y, c * (1 + ‖k‖) ≤ ‖w k‖ := by
  obtain ⟨R, hR, hw⟩ := h.norm_w_ge
  have hne : ∀ k : ℂ, Y₀ ≤ k.im → w k ≠ 0 := fun k hk =>
    h.ne_zero (hY₀.le.trans hk) (fun h0 => by rw [h0, zero_im] at hk; linarith) fun κ hκ h0 => by
      rw [h0] at hk; simp at hk; linarith [hK κ hκ]
  have hc : IsCompact (Metric.closedBall (0 : ℂ) R ∩ {k | Y₀ ≤ k.im}) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hcont : ContinuousOn (fun k => (1 + ‖k‖) / ‖w k‖)
      (Metric.closedBall (0 : ℂ) R ∩ {k | Y₀ ≤ k.im}) := by
    have := h.dw.continuous
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun k hk => norm_ne_zero_iff.2 (hne k hk.2)
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hcont
  have hM' : 0 < max M 2 := lt_of_lt_of_le two_pos (le_max_right _ _)
  refine ⟨(max M 2)⁻¹, by positivity, fun k hk => ?_⟩
  rw [inv_mul_le_iff₀ hM']
  rcases le_total R ‖k‖ with h1 | h1
  · have := hw k (hY₀.le.trans hk.1) h1
    calc 1 + ‖k‖ ≤ 2 * ‖w k‖ := by linarith
      _ ≤ _ := by gcongr; exact le_max_right _ _
  · have h2 := hM k ⟨by simpa using h1, hk.1⟩
    have h3 : 0 < ‖w k‖ := norm_pos_iff.2 (hne k hk.1)
    rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ h3] at h2
    exact h2.trans (by gcongr; exact le_max_left _ _)

theorem norm_exp_ikx (k : ℂ) (x : ℝ) : ‖cexp (2 * I * k * x)‖ = Real.exp (-2 * k.im * x) := by
  rw [Complex.norm_exp]; simp

/-- Decay of `b/w` in strips above the zeros. -/
theorem ScatData.ratio_bound (h : ScatData w b K) (hb : StripDecay b) {Y₀ : ℝ} (hY₀ : 0 < Y₀)
    (hK : ∀ κ ∈ K, κ < Y₀) (Y : ℝ) :
    ∃ C : ℝ, ∀ k ∈ strip Y₀ Y, ‖b k / w k‖ ≤ C * ((1 + ‖k‖) ^ 4)⁻¹ := by
  obtain ⟨c, hc, h1⟩ := h.exists_lower hY₀ hK Y
  obtain ⟨C, hC⟩ := hb Y
  refine ⟨C / c, fun k hk => ?_⟩
  have h2 := hC k (abs_le.2 ⟨by linarith [hk.1, hk.2], hk.2⟩)
  have h3 := h1 k hk
  have hp : 0 < 1 + ‖k‖ := by positivity
  have hC0 : 0 ≤ C * ((1 + ‖k‖) ^ 3)⁻¹ := (norm_nonneg _).trans h2
  rw [norm_div]
  calc _ ≤ C * ((1 + ‖k‖) ^ 3)⁻¹ / (c * (1 + ‖k‖)) := by gcongr
    _ = _ := by field_simp

theorem ScatData.mult (h : ScatData w b K) (hb : StripDecay b) {Y₀ : ℝ} (hY₀ : 0 < Y₀)
    (hK : ∀ κ ∈ K, κ < Y₀) (x : ℝ) : Mult Y₀ (mrc w b x) := by
  refine ⟨fun k hk => ?_, fun Y => ?_⟩
  · have hne : w k ≠ 0 :=
      h.ne_zero (hY₀.le.trans hk) (fun h0 => by rw [h0, zero_im] at hk; linarith) fun κ hκ h0 => by
        rw [h0] at hk; simp at hk; linarith [hK κ hκ]
    exact (((h.db k).div (h.dw k) hne).const_mul _).mul (by fun_prop)
  · obtain ⟨C, hC⟩ := h.ratio_bound hb hY₀ hK Y
    refine ⟨‖I / (2 * Real.pi)‖ * C * Real.exp (2 * |Y| * |x|), fun k hk => ?_⟩
    have h1 := hC k hk
    have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h1) (by positivity)
    have h2 : -2 * k.im * x ≤ 2 * |Y| * |x| := by
      have h3 : |k.im| ≤ |Y| := abs_le_abs hk.2 (by linarith [hk.1, hk.2])
      calc -2 * k.im * x ≤ |-2 * k.im * x| := le_abs_self _
        _ = 2 * |k.im| * |x| := by rw [abs_mul, abs_mul]; norm_num
        _ ≤ _ := by gcongr
    have h4 : ((1 + ‖k‖) ^ 4)⁻¹ ≤ ((1 + ‖k‖) ^ 3)⁻¹ := by
      gcongr
      · linarith [norm_nonneg k]
      · norm_num
    rw [mrc, norm_mul, norm_mul, norm_exp_ikx]
    calc _ ≤ ‖I / (2 * Real.pi)‖ * (C * ((1 + ‖k‖) ^ 3)⁻¹) * Real.exp (2 * |Y| * |x|) := by
          gcongr
          exact h1.trans (by gcongr)
      _ = _ := by ring

end RapidDecay
