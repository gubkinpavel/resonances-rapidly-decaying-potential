module

public import RapidDecay.WeightDecayB

/-!
# The weights for compactly supported potentials: one node

For a node `ζ = a - id` the weight is `log((u-a)² + (s-d)² + ε) - log((u-a)² + (s+d)²)`, where
`s = s(y)` is a smooth function equal to `|y|` outside a neighbourhood of zero.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Complex Set Topology Metric
open scoped ComplexConjugate

namespace RapidDecay

/-- A smooth function equal to `|y|` for `|y| ≥ 7 δ₀ / 10`. -/
def foldY (δ₀ y : ℝ) : ℝ := y * osgn (y / δ₀)

variable {δ₀ : ℝ}

theorem foldY_contDiff (δ₀ : ℝ) : ContDiff ℝ 2 (foldY δ₀) :=
  contDiff_id.mul (osgn_contDiff.comp (contDiff_id.div_const _))

theorem foldY_neg (δ₀ y : ℝ) : foldY δ₀ (-y) = foldY δ₀ y := by
  rw [foldY, foldY, neg_div, osgn_neg]; ring

theorem foldY_of_le (h : 0 < δ₀) {y : ℝ} (hy : 7 / 10 * δ₀ ≤ y) : foldY δ₀ y = y := by
  rw [foldY, osgn_one ((le_div_iff₀ h).2 hy), mul_one]

theorem foldY_abs (h : 0 < δ₀) {y : ℝ} (hy : 7 / 10 * δ₀ ≤ |y|) : foldY δ₀ y = |y| := by
  rcases abs_choice y with e | e
  · rw [e] at hy ⊢; exact foldY_of_le h hy
  · rw [e] at hy ⊢; rw [← foldY_neg]; exact foldY_of_le h hy

theorem foldY_nonneg (h : 0 < δ₀) (y : ℝ) : 0 ≤ foldY δ₀ y := by
  have : ∀ y, 0 ≤ y → 0 ≤ foldY δ₀ y := fun y hy => by
    refine mul_nonneg hy ?_
    rw [osgn]
    rcases le_total (-(y / δ₀)) (1 / 2) with h1 | h1
    · rw [cutStep_zero h1, sub_zero]; exact (cutStep_mem _).1
    · have : 0 ≤ y / δ₀ := by positivity
      linarith
  rcases le_total 0 y with hy | hy
  · exact this y hy
  · rw [← foldY_neg]; exact this (-y) (by linarith)

theorem foldY_le (δ₀ y : ℝ) : foldY δ₀ y ≤ |y| := by
  refine (le_abs_self _).trans ?_
  rw [foldY, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_osgn_le _)

theorem foldY_deriv (δ₀ y : ℝ) : HasDerivAt (foldY δ₀) (deriv (foldY δ₀) y) y :=
  (((foldY_contDiff δ₀).differentiable (by norm_num)) y).hasDerivAt

theorem foldY_deriv2 (δ₀ y : ℝ) :
    HasDerivAt (deriv (foldY δ₀)) (deriv (deriv (foldY δ₀)) y) y :=
  (((contDiff_succ_iff_deriv (n := 1)).1 (foldY_contDiff δ₀)).2.2.differentiable
    (by norm_num) y).hasDerivAt

/-- The derivatives of `foldY`. -/
theorem foldY_bounds (h : 0 < δ₀) : ∃ D : ℝ, 0 ≤ D ∧
    (∀ y, |y| ≤ δ₀ → |deriv (foldY δ₀) y| ≤ D ∧ |deriv (deriv (foldY δ₀)) y| ≤ D) ∧
    ∀ y, δ₀ < |y| → deriv (foldY δ₀) y ^ 2 = 1 ∧ deriv (deriv (foldY δ₀)) y = 0 := by
  have c1 : ContDiff ℝ 1 (deriv (foldY δ₀)) :=
    ((contDiff_succ_iff_deriv (n := 1)).1 (foldY_contDiff δ₀)).2.2
  obtain ⟨D1, h1⟩ := (isCompact_Icc (a := -δ₀) (b := δ₀)).exists_bound_of_continuousOn
    c1.continuous.continuousOn
  obtain ⟨D2, h2⟩ := (isCompact_Icc (a := -δ₀) (b := δ₀)).exists_bound_of_continuousOn
    (c1.continuous_deriv le_rfl).continuousOn
  refine ⟨max D1 D2, ((norm_nonneg _).trans (h1 0 (by simp [h.le]))).trans (le_max_left _ _),
    fun t ht => ⟨(h1 t (abs_le.1 ht)).trans (le_max_left _ _),
      (h2 t (abs_le.1 ht)).trans (le_max_right _ _)⟩, fun y hy => ?_⟩
  have loc : ∃ c : ℝ, c ^ 2 = 1 ∧ foldY δ₀ =ᶠ[𝓝 y] fun t => c * t := by
    rcases lt_abs.1 hy with h | h
    · refine ⟨1, by norm_num, ?_⟩
      filter_upwards [lt_mem_nhds h] with s hs
      rw [foldY_of_le ‹0 < δ₀› (by linarith), one_mul]
    · refine ⟨-1, by norm_num, ?_⟩
      filter_upwards [gt_mem_nhds (show y < -δ₀ by linarith)] with s hs
      rw [← foldY_neg, foldY_of_le ‹0 < δ₀› (by linarith)]; ring
  obtain ⟨c, hc, hl⟩ := loc
  have dl : ∀ t : ℝ, deriv (fun t => c * t) t = c := fun t => by
    simp
  have e1 : deriv (foldY δ₀) =ᶠ[𝓝 y] fun _ => c := by
    filter_upwards [hl.eventuallyEq_nhds] with s hs
    rw [hs.deriv_eq, dl]
  exact ⟨by rw [e1.self_of_nhds, hc], by rw [e1.deriv_eq, deriv_const]⟩

/-- One logarithm. -/
def logPart (δ₀ a c e : ℝ) (k : ℂ) : ℝ :=
  Real.log ((k.re - a) ^ 2 + (foldY δ₀ k.im - c) ^ 2 + e)

/-- The argument of the logarithm. -/
def argP (δ₀ a c e : ℝ) (k : ℂ) : ℝ := (k.re - a) ^ 2 + (foldY δ₀ k.im - c) ^ 2 + e

variable {a c e d ε : ℝ}

theorem logPart_contDiff (h : ∀ k, 0 < argP δ₀ a c e k) : ContDiff ℝ 2 (logPart δ₀ a c e) := by
  refine ContDiff.log ?_ fun k => (h k).ne'
  exact (((reCLM.contDiff.sub contDiff_const).pow 2).add
    ((((foldY_contDiff δ₀).comp imCLM.contDiff).sub contDiff_const).pow 2)).add contDiff_const

/-- The Laplacian of one logarithm. -/
theorem lapl_logPart (h : ∀ k, 0 < argP δ₀ a c e k) (k : ℂ) : lapl (logPart δ₀ a c e) k =
    -(4 * (k.re - a) ^ 2 + 4 * (foldY δ₀ k.im - c) ^ 2 * deriv (foldY δ₀) k.im ^ 2) /
        argP δ₀ a c e k ^ 2 +
      (2 + 2 * deriv (foldY δ₀) k.im ^ 2 +
        2 * (foldY δ₀ k.im - c) * deriv (deriv (foldY δ₀)) k.im) / argP δ₀ a c e k := by
  have g1 : ∀ k : ℂ, HasDerivAt (fun t => Real.log (t + e))
      ((fun t => (t + e)⁻¹) ((k.re - a) ^ 2 + (foldY δ₀ k.im - c) ^ 2))
      ((k.re - a) ^ 2 + (foldY δ₀ k.im - c) ^ 2) := fun k => by
    simpa using ((hasDerivAt_id ((k.re - a) ^ 2 + (foldY δ₀ k.im - c) ^ 2)).add_const e).log
      (h k).ne'
  have g2 : ∀ k : ℂ, HasDerivAt (fun t => (t + e)⁻¹)
      ((fun t => -((t + e) ^ 2)⁻¹) ((k.re - a) ^ 2 + (foldY δ₀ k.im - c) ^ 2))
      ((k.re - a) ^ 2 + (foldY δ₀ k.im - c) ^ 2) := fun k => by
    simpa [neg_div] using ((hasDerivAt_id ((k.re - a) ^ 2 +
      (foldY δ₀ k.im - c) ^ 2)).add_const e).fun_inv (h k).ne'
  have b1 : ∀ y, HasDerivAt (fun y => (foldY δ₀ y - c) ^ 2)
      (2 * (foldY δ₀ y - c) * deriv (foldY δ₀) y) y := fun y => by
    simpa using ((foldY_deriv δ₀ y).sub_const c).fun_pow 2
  have b2 : ∀ y, HasDerivAt (fun y => 2 * (foldY δ₀ y - c) * deriv (foldY δ₀) y)
      (2 * deriv (foldY δ₀) y * deriv (foldY δ₀) y +
        2 * (foldY δ₀ y - c) * deriv (deriv (foldY δ₀)) y) y := fun y =>
    (((foldY_deriv δ₀ y).sub_const c).const_mul 2).fun_mul (foldY_deriv2 δ₀ y)
  have := lapl_comp_sep (g := fun t => Real.log (t + e)) (g1 := fun t => (t + e)⁻¹)
    (g2 := fun t => -((t + e) ^ 2)⁻¹) (hasDerivAt_sq_sub a) (hasDerivAt_two_sub a) b1 b2 g1 g2 k
  change lapl (logPart δ₀ a c e) k = _ at this
  rw [this]
  have p := (h k).ne'
  change _ * _ + _ * _ = _
  rw [argP] at p ⊢
  field_simp
  ring

/-- The weight of one node. -/
def nodeP (δ₀ ε : ℝ) (ζ k : ℂ) : ℝ :=
  logPart δ₀ ζ.re |ζ.im| ε k - logPart δ₀ ζ.re (-|ζ.im|) 0 k

/-- The Poisson kernel. -/
def poisK (ζ : ℂ) (x : ℝ) : ℝ := |ζ.im| / ((x - ζ.re) ^ 2 + ζ.im ^ 2)

variable {ζ : ℂ}

theorem argP_pos (hε : 0 < ε) (k : ℂ) : 0 < argP δ₀ a c ε k := by rw [argP]; positivity

theorem argP_ge (h : 0 < δ₀) (ζ k : ℂ) :
    (k.re - ζ.re) ^ 2 + ζ.im ^ 2 ≤ argP δ₀ ζ.re (-|ζ.im|) 0 k := by
  rw [argP, ← sq_abs ζ.im]
  nlinarith [mul_nonneg (foldY_nonneg h k.im) (abs_nonneg ζ.im), sq_nonneg (foldY δ₀ k.im)]

theorem argP_pos' (h : 0 < δ₀) (hζ : ζ.im ≠ 0) (k : ℂ) : 0 < argP δ₀ ζ.re (-|ζ.im|) 0 k :=
  lt_of_lt_of_le (by positivity) (argP_ge h ζ k)

theorem nodeP_contDiff (h : 0 < δ₀) (hε : 0 < ε) (hζ : ζ.im ≠ 0) : ContDiff ℝ 2 (nodeP δ₀ ε ζ) :=
  (logPart_contDiff (argP_pos hε)).sub (logPart_contDiff (argP_pos' h hζ))

theorem lapl_sub {f g : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (k : ℂ) :
    lapl (fun k => f k - g k) k = lapl f k - lapl g k := by
  have := lapl_add hf (contDiff_const.mul hg : ContDiff ℝ 2 fun k => (-1) * g k) k
  rw [lapl_const_mul] at this
  rw [show (fun k => f k - g k) = fun k => f k + (-1) * g k from funext fun k => by ring, this]
  ring

/-- The Laplacian is nonnegative away from the real axis. -/
theorem lapl_nodeP_nonneg (h : 0 < δ₀) (hε : 0 < ε) (hζ : ζ.im ≠ 0) {k : ℂ} (hk : δ₀ < |k.im|) :
    0 ≤ lapl (nodeP δ₀ ε ζ) k := by
  obtain ⟨D, -, -, hD⟩ := foldY_bounds h
  obtain ⟨h1, h2⟩ := hD _ hk
  have p1 := argP_pos (δ₀ := δ₀) (a := ζ.re) (c := |ζ.im|) hε k
  have p2 := argP_pos' h hζ k
  have e : lapl (nodeP δ₀ ε ζ) k = _ := lapl_sub (logPart_contDiff (argP_pos hε))
    (logPart_contDiff (argP_pos' h hζ)) k
  rw [e, lapl_logPart (argP_pos hε), lapl_logPart (argP_pos' h hζ), h1, h2]
  have e1 : -(4 * (k.re - ζ.re) ^ 2 + 4 * (foldY δ₀ k.im - |ζ.im|) ^ 2 * 1) /
      argP δ₀ ζ.re |ζ.im| ε k ^ 2 + (2 + 2 * 1 + 2 * (foldY δ₀ k.im - |ζ.im|) * 0) /
      argP δ₀ ζ.re |ζ.im| ε k = 4 * ε / argP δ₀ ζ.re |ζ.im| ε k ^ 2 := by
    field_simp; rw [argP]; ring
  have e2 : -(4 * (k.re - ζ.re) ^ 2 + 4 * (foldY δ₀ k.im - -|ζ.im|) ^ 2 * 1) /
      argP δ₀ ζ.re (-|ζ.im|) 0 k ^ 2 + (2 + 2 * 1 + 2 * (foldY δ₀ k.im - -|ζ.im|) * 0) /
      argP δ₀ ζ.re (-|ζ.im|) 0 k = 0 := by
    field_simp; rw [argP]; ring
  rw [e1, e2, sub_zero]; positivity

end RapidDecay
