module

public import RapidDecay.Volterra

/-!
# The Jost solution as a series

`jostA q k x` is the function `a₊(x,k) = e^{-ikx} f₊(x,k)` for the potential `q`. It is the sum of
the iterates `voltIt q k n x`. It is entire in `k`, solves the Volterra equation and tends to one
at `+∞`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

/-- `a₊(x,k) = e^{-ikx} f₊(x,k)`. -/
def jostA (q : ℝ → ℂ) (k : ℂ) (x : ℝ) : ℂ := ∑' n, voltIt q k n x

/-- The constant in the growth bound for `jostA`. -/
def growthC (q : ℝ → ℂ) (R : ℝ) : ℝ :=
  ∑' n : ℕ, (1 + (∫ y, ‖q y‖ * Real.exp ((2 * R + 1) * |y|))) ^ n / (n - 1).factorial

variable {q : ℝ → ℂ}

theorem growthC_nonneg (q : ℝ → ℂ) (R : ℝ) : 0 ≤ growthC q R := by
  have : 0 ≤ ∫ y, ‖q y‖ * Real.exp ((2 * R + 1) * |y|) :=
    integral_nonneg fun y => by positivity
  exact tsum_nonneg fun n => by positivity

theorem summable_voltIt (hq : EM q) (k : ℂ) (x : ℝ) : Summable fun n => voltIt q k n x :=
  Summable.of_norm_bounded ((summable_bound _).mul_right _) (voltIt_bound' hq le_rfl · x)

theorem jostA_growth (hq : EM q) {k : ℂ} {R : ℝ} (hR : ‖k‖ ≤ R) (x : ℝ) :
    ‖jostA q k x‖ ≤ growthC q R * Real.exp ((2 * R + 1) * |x|) := by
  rw [growthC, ← tsum_mul_right]
  exact tsum_of_norm_bounded ((summable_bound _).mul_right _).hasSum (voltIt_bound' hq hR · x)

/-- The main estimate for `a₊ - 1`. -/
theorem norm_jostA_sub_one_le (hq : EM q) {k : ℂ} {K c : ℝ}
    (hk : ∀ s, 0 ≤ s → ‖kap k s‖ ≤ K * Real.exp (c * s)) (x : ℝ) :
    ‖jostA q k x - 1‖ ≤
      K * Real.exp (-c * x) * wtail q c x * Real.exp (K * wtail q 0 x) := by
  rw [jostA, (summable_voltIt hq k x).tsum_eq_zero_add, voltIt, add_sub_cancel_left]
  have h1 : HasSum (fun n : ℕ => (K * wtail q 0 x) ^ n / n.factorial)
      (Real.exp (K * wtail q 0 x)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (K * wtail q 0 x)
  refine tsum_of_norm_bounded (h1.mul_left _) fun n =>
    (voltIt_bound hq hk n x).trans (le_of_eq ?_)
  rw [mul_pow, pow_succ]; ring

theorem continuous_jostA (hq : EM q) (k : ℂ) : Continuous (jostA q k) := by
  rw [continuous_iff_continuousAt]
  intro x
  have : ContinuousOn (jostA q k) (Metric.ball 0 (|x| + 1)) := by
    refine continuousOn_tsum (fun n => (continuous_voltIt hq k n).continuousOn)
      ((summable_bound (1 + (∫ y, ‖q y‖ * Real.exp ((2 * ‖k‖ + 1) * |y|)))).mul_right
        (Real.exp ((2 * ‖k‖ + 1) * (|x| + 1))))
      fun n y hy => (voltIt_bound' hq le_rfl n y).trans ?_
    have h1 : |y| ≤ |x| + 1 := by simpa using (mem_ball_zero_iff.1 hy).le
    have : 0 ≤ ∫ y, ‖q y‖ * Real.exp ((2 * ‖k‖ + 1) * |y|) :=
      integral_nonneg fun y => by positivity
    gcongr
  exact this.continuousAt (Metric.isOpen_ball.mem_nhds (by simp))

theorem differentiable_jostA (hq : EM q) (x : ℝ) : Differentiable ℂ fun k => jostA q k x := by
  intro k₀
  have : DifferentiableOn ℂ (fun k => ∑' n, voltIt q k n x) (Metric.ball 0 (‖k₀‖ + 1)) := by
    refine differentiableOn_tsum_of_summable_norm
      ((summable_bound _).mul_right (Real.exp ((2 * (‖k₀‖ + 1) + 1) * |x|)))
      (fun n => (differentiable_voltIt hq n x).differentiableOn) Metric.isOpen_ball
      fun n k hk => voltIt_bound' hq (mem_ball_zero_iff.1 hk).le n x
  exact this.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp))

theorem em_jostA (hq : EM q) (k : ℂ) : EM fun y => q y * jostA q k y :=
  hq.mul_bdd (continuous_jostA hq k).aestronglyMeasurable (jostA_growth hq le_rfl)

/-- The integral equation for the Jost solution. -/
theorem jostA_eq (hq : EM q) (k : ℂ) (x : ℝ) : jostA q k x = 1 + volt q k (jostA q k) x := by
  set R := ‖k‖
  set M := ∫ y, ‖q y‖ * Real.exp ((2 * R + 1) * |y|)
  have hM : 0 ≤ M := integral_nonneg fun y => by positivity
  have hle : ∀ (n : ℕ) y, ‖kap k (y - x) * (q y * voltIt q k n y)‖ ≤
      (1 + M) ^ n / (n - 1).factorial * (Real.exp ((2 * R + 1) * |x|) *
        (‖q y‖ * Real.exp ((2 * R + 1 + (2 * R + 1)) * |y|))) := by
    intro n y
    have h1 : ‖kap k (y - x)‖ ≤ Real.exp ((2 * R + 1) * |x|) * Real.exp ((2 * R + 1) * |y|) := by
      refine (norm_kap_le k _).trans ?_
      rw [← Real.exp_add, ← mul_add, add_comm |x|]
      have := abs_sub y x
      gcongr
    rw [norm_mul, norm_mul]
    calc _ ≤ (Real.exp ((2 * R + 1) * |x|) * Real.exp ((2 * R + 1) * |y|)) *
          (‖q y‖ * ((1 + M) ^ n / (n - 1).factorial * Real.exp ((2 * R + 1) * |y|))) := by
          gcongr
          exact voltIt_bound' hq le_rfl n y
      _ = _ := by rw [add_mul (2 * R + 1), Real.exp_add]; ring
  have hi : ∀ n, Integrable (fun y => kap k (y - x) * (q y * voltIt q k n y))
      (volume.restrict (Ioi x)) := by
    intro n
    have h1 := (continuous_kap k).comp (continuous_sub_right x)
    exact ((((hq.2 _).const_mul _).const_mul _).mono' (h1.aestronglyMeasurable.mul
      (hq.1.mul (continuous_voltIt hq k n).aestronglyMeasurable))
      (Eventually.of_forall (hle n))).restrict
  have hs : Summable fun n => ∫ y in Ioi x, ‖kap k (y - x) * (q y * voltIt q k n y)‖ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun y => norm_nonneg _) (fun n => ?_)
      ((summable_bound (1 + M)).mul_right (∫ y in Ioi x, Real.exp ((2 * R + 1) * |x|) *
        (‖q y‖ * Real.exp ((2 * R + 1 + (2 * R + 1)) * |y|))))
    rw [← integral_const_mul]
    exact integral_mono (hi n).norm (((hq.2 _).const_mul _).const_mul _).restrict (hle n)
  have := hasSum_integral_of_summable_integral_norm hi hs
  rw [jostA, (summable_voltIt hq k x).tsum_eq_zero_add, voltIt]
  congr 1
  refine this.tsum_eq.trans ?_
  rw [volt]
  congr 1; ext y
  rw [tsum_mul_left, tsum_mul_left, jostA]

/-- The tail `∫_x^∞ q a₊`, which enters the derivative of `a₊`. -/
def jostJ (q : ℝ → ℂ) (k : ℂ) (x : ℝ) : ℂ := tail (fun y => q y * jostA q k y) x

theorem isPrim_jostJ (hq : EM q) (k : ℂ) :
    IsPrim (jostJ q k) fun x => -(q x * jostA q k x) := isPrim_tail (em_jostA hq k).integrable

theorem isPrim_jostA (hq : EM q) (k : ℂ) :
    IsPrim (jostA q k) fun x => -(2 * I * k) * (jostA q k x - 1) - jostJ q k x := by
  have h := isPrim_volt (em_jostA hq k) k
  have he : ∀ x, volt q k (jostA q k) x = jostA q k x - 1 := fun x => by
    rw [jostA_eq hq k x]; ring
  refine ⟨?_, fun a b => ?_⟩
  · refine h.loc.congr (Eventually.of_forall fun x => ?_)
    simp only [he, jostJ]
  · have := h.eq a b
    simp only [he] at this
    rw [show jostA q k b - jostA q k a = jostA q k b - 1 - (jostA q k a - 1) by ring, this]
    rfl

theorem differentiable_jostJ (hq : EM q) (x : ℝ) : Differentiable ℂ fun k => jostJ q k x := by
  rw [← differentiableOn_univ]
  refine differentiableOn_integral isOpen_univ
    (fun z _ => (em_jostA hq z).1.restrict)
    (fun y => ((differentiable_jostA hq y).const_mul _).differentiableOn) fun z₀ _ => ?_
  refine ⟨1, one_pos, fun y => growthC q (‖z₀‖ + 1) *
    (‖q y‖ * Real.exp ((2 * (‖z₀‖ + 1) + 1) * |y|)), ((hq.2 _).const_mul _).restrict,
    fun z hz y => ?_⟩
  have hz' : ‖z‖ ≤ ‖z₀‖ + 1 := by
    have := norm_sub_norm_le z z₀
    rw [mem_ball_iff_norm] at hz; linarith
  rw [norm_mul]
  calc _ ≤ ‖q y‖ * (growthC q (‖z₀‖ + 1) * Real.exp ((2 * (‖z₀‖ + 1) + 1) * |y|)) := by
        gcongr; exact jostA_growth hq hz' y
    _ = _ := by ring

theorem tendsto_wtail (hq : EM q) (c : ℝ) : Tendsto (wtail q c) atTop (𝓝 0) :=
  tendsto_tail (hq.mul_exp c)

/-- For every `k` one has `a₊(x,k) → 1` as `x → +∞`. -/
theorem tendsto_jostA (hq : EM q) (k : ℂ) : Tendsto (jostA q k) atTop (𝓝 1) := by
  set c := 2 * ‖k‖ + 1
  have hc : 0 ≤ c := by positivity
  have hk : ∀ s, 0 ≤ s → ‖kap k s‖ ≤ 1 * Real.exp (c * s) := fun s hs => by
    simpa [abs_of_nonneg hs] using norm_kap_le k s
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun x => wtail q c x * Real.exp (wtail q 0 0)) atTop (𝓝 0) := by
    simpa using (tendsto_wtail hq c).mul_const (Real.exp (wtail q 0 0))
  refine squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _) ?_ h1
  filter_upwards [eventually_ge_atTop 0] with x hx
  refine (norm_jostA_sub_one_le hq hk x).trans ?_
  have h2 := wtail_nonneg q c x
  have h3 : Real.exp (-c * x) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have h4 := wtail_anti hq 0 hx
  calc _ ≤ 1 * 1 * wtail q c x * Real.exp (1 * wtail q 0 0) := by gcongr
    _ = _ := by ring_nf

theorem tendsto_jostJ (hq : EM q) (k : ℂ) : Tendsto (jostJ q k) atTop (𝓝 0) :=
  tendsto_tail (em_jostA hq k).integrable

/-! ### The Jost solution -/

/-- The Jost solution `f₊(x,k) = e^{ikx} a₊(x,k)`. -/
def fP (q : ℝ → ℂ) (k : ℂ) (x : ℝ) : ℂ := cexp (I * k * x) * jostA q k x

/-- The derivative of `fP`. -/
def fP' (q : ℝ → ℂ) (k : ℂ) (x : ℝ) : ℂ :=
  cexp (I * k * x) * (I * k - I * k * (jostA q k x - 1) - jostJ q k x)

theorem hasDerivAt_expIk (k : ℂ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => cexp (I * k * x)) (I * k * cexp (I * k * x)) x := by
  have := ((hasDerivAt_id (x : ℂ)).const_mul (I * k)).cexp.comp_ofReal
  refine this.congr_deriv ?_
  simp; ring

theorem continuous_fP' (hq : EM q) (k : ℂ) : Continuous (fP' q k) := by
  have h1 := continuous_jostA hq k
  have h2 := (isPrim_jostJ hq k).continuous
  unfold fP'; fun_prop

theorem isPrim_fP (hq : EM q) (k : ℂ) : IsPrim (fP q k) (fP' q k) := by
  refine ((IsPrim.of_hasDerivAt (hasDerivAt_expIk k) (by fun_prop)).mul
    (isPrim_jostA hq k)).congr (Eventually.of_forall fun x => ?_)
  simp only [fP']; ring

theorem hasDerivAt_fP (hq : EM q) (k : ℂ) (x : ℝ) : HasDerivAt (fP q k) (fP' q k x) x :=
  (isPrim_fP hq k).hasDerivAt (continuous_fP' hq k) x

theorem isPrim_fP' (hq : EM q) (k : ℂ) :
    IsPrim (fP' q k) fun x => (q x - k ^ 2) * fP q k x := by
  have h1 := isPrim_jostA hq k
  have h2 := isPrim_jostJ hq k
  have hc : IsPrim (fun _ : ℝ => I * k + I * k) (fun _ => 0) :=
    .of_hasDerivAt (fun x => hasDerivAt_const x _) continuous_const
  have h3 := (IsPrim.of_hasDerivAt (hasDerivAt_expIk k) (by fun_prop)).mul
    ((hc.sub (h1.const_mul (I * k))).sub h2)
  have h4 : fP' q k = fun x : ℝ => cexp (I * k * x) *
      (I * k + I * k - I * k * jostA q k x - jostJ q k x) := by
    ext x; rw [fP']; ring
  rw [h4]
  refine h3.congr (Eventually.of_forall fun x => ?_)
  simp only [fP]
  linear_combination (cexp (I * k * x) * k ^ 2 * jostA q k x) * I_sq

end RapidDecay
