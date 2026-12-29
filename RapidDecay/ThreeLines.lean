module

public import RapidDecay.Flip
public import RapidDecay.HolomorphicIntegral
public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Square integrability on the lines

Lemma 8.3: if `∫ (1+x²)^ε |Z(x)|² dx < ∞` for some `ε > 0` and `|Z(x+iy)| ≤ (1+|x|) exp(C(1+|y|)^ρ)`,
then the integrals of `|Z|²` over the horizontal lines are `O(exp(C(1+|y|)^ρ))`. The proof uses the
three lines theorem.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

variable {Z : ℂ → ℂ} {φ : ℝ → ℂ} {ε η N : ℝ}

theorem norm_integral_le_cs {f : ℝ → ℂ} {u v : ℝ → ℝ} (hu : MemLp u 2) (hv : MemLp v 2)
    (hu0 : ∀ t, 0 ≤ u t) (hv0 : ∀ t, 0 ≤ v t) (h : ∀ t, ‖f t‖ ≤ u t * v t) :
    ‖∫ t, f t‖ ≤ √(∫ t, u t ^ 2) * √(∫ t, v t ^ 2) := by
  refine (norm_integral_le_of_norm_le (hu.integrable_mul hv) (Eventually.of_forall h)).trans ?_
  have := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := (volume : Measure ℝ)) Real.HolderConjugate.two_two
    (Eventually.of_forall hu0) (Eventually.of_forall hv0) (by simpa using hu) (by simpa using hv)
  simpa [Real.sqrt_eq_rpow] using this

/-- The analytic family of weights `(1+t²)^{(ε-(ε+2)ζ)/2}`. -/
def wtz (ε : ℝ) (ζ : ℂ) (t : ℝ) : ℂ := cexp ((ε - (ε + 2) * ζ) / 2 * (Real.log (1 + t ^ 2) : ℂ))

theorem norm_wtz (ε : ℝ) (ζ : ℂ) (t : ℝ) :
    ‖wtz ε ζ t‖ = (1 + t ^ 2) ^ ((ε - (ε + 2) * ζ.re) / 2) := by
  rw [wtz, Complex.norm_exp, re_mul_ofReal, Real.rpow_def_of_pos (by positivity), mul_comm]
  congr 2
  have : ((ε : ℂ) - (ε + 2) * ζ) / 2 = ((1 / 2 : ℝ) : ℂ) * ((ε : ℂ) - ((ε + 2 : ℝ) : ℂ) * ζ) := by
    push_cast; ring
  rw [this, re_ofReal_mul, sub_re, ofReal_re, re_ofReal_mul]; ring

/-- The integrand of the analytic family. -/
def linF (Z : ℂ → ℂ) (φ : ℝ → ℂ) (ε η : ℝ) (ζ : ℂ) (t : ℝ) : ℂ :=
  cexp (ζ ^ 2) * Z (t + I * η * ζ) * wtz ε ζ t * φ t

theorem continuous_linF_aux (dZ : Differentiable ℂ Z) (ε η : ℝ) : Continuous fun p : ℂ × ℝ =>
    cexp (p.1 ^ 2) * Z (p.2 + I * η * p.1) * wtz ε p.1 p.2 := by
  have h1 : Continuous fun p : ℂ × ℝ => (Real.log (1 + p.2 ^ 2) : ℂ) :=
    continuous_ofReal.comp ((by fun_prop : Continuous fun p : ℂ × ℝ => 1 + p.2 ^ 2).log
      fun p => by positivity)
  have := dZ.continuous
  unfold wtz
  fun_prop

theorem differentiable_linF (dZ : Differentiable ℂ Z) (hφ : Measurable φ) {M : ℝ}
    (hM : ∀ t, ‖φ t‖ ≤ M) (hN : ∀ t, N < |t| → φ t = 0) (ε η : ℝ) :
    Differentiable ℂ fun ζ => ∫ t, linF Z φ ε η ζ t := by
  have hc := continuous_linF_aux dZ ε η
  rw [← differentiableOn_univ]
  refine differentiableOn_integral isOpen_univ (fun ζ _ => ?_) (fun t => ?_) fun ζ₀ _ => ?_
  · exact ((hc.comp (Continuous.prodMk_right ζ)).measurable.mul hφ).aestronglyMeasurable
  · refine Differentiable.differentiableOn ?_
    unfold linF wtz
    have : Differentiable ℂ fun ζ : ℂ => Z (t + I * η * ζ) := dZ.comp (by fun_prop)
    fun_prop
  · obtain ⟨B, hB⟩ := ((isCompact_closedBall ζ₀ 1).prod (isCompact_Icc (a := -N) (b := N))).exists_bound_of_continuousOn
      hc.continuousOn
    refine ⟨1, one_pos, (Icc (-N) N).indicator fun _ => |B| * M, ?_, fun ζ hζ t => ?_⟩
    · exact (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
    · by_cases ht : t ∈ Icc (-N) N
      · rw [indicator_of_mem ht, linF, norm_mul]
        gcongr
        · exact (hB (ζ, t) ⟨Metric.ball_subset_closedBall hζ, ht⟩).trans (le_abs_self B)
        · exact hM t
      · rw [indicator_of_notMem ht, linF, hN t (by
          by_contra h; exact ht (abs_le.1 (not_lt.1 h))), mul_zero, norm_zero]

theorem exp_sq_norm (ζ : ℂ) : ‖cexp (ζ ^ 2)‖ = Real.exp (ζ.re ^ 2 - ζ.im ^ 2) := by
  rw [Complex.norm_exp]; congr 1; simp [sq]

theorem arg_split (t η : ℝ) (ζ : ℂ) :
    ((t : ℂ) + I * η * ζ).re = t - η * ζ.im ∧ ((t : ℂ) + I * η * ζ).im = η * ζ.re := by
  constructor <;> simp [sub_eq_add_neg]

theorem gauss_absorb (η τ : ℝ) : Real.exp (-τ ^ 2) * (1 + |η * τ|) ≤ 1 + |η| := by
  have h1 : 1 + τ ^ 2 ≤ Real.exp (τ ^ 2) := by linarith [Real.add_one_le_exp (τ ^ 2)]
  have h2 : 1 + |η * τ| ≤ (1 + |η|) * (1 + τ ^ 2) := by
    rw [abs_mul]
    have : |τ| ≤ 1 + τ ^ 2 := by nlinarith [sq_abs τ, sq_nonneg (|τ| - 1)]
    nlinarith [abs_nonneg η, abs_nonneg τ, mul_nonneg (abs_nonneg η) (sq_nonneg τ)]
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  calc _ ≤ (1 + |η|) * (1 + τ ^ 2) := h2
    _ ≤ _ := by rw [mul_comm]; gcongr

/-- The bound on the left side of the strip. -/
theorem linF_left (dZ : Differentiable ℂ Z) (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (hJ : Integrable fun x : ℝ => (1 + x ^ 2) ^ ε * ‖Z x‖ ^ 2) (hφ : MemLp φ 2) {ζ : ℂ}
    (hζ : ζ.re = 0) : ‖∫ t, linF Z φ ε η ζ t‖ ≤
      √(2 * ∫ x : ℝ, (1 + x ^ 2) ^ ε * ‖Z x‖ ^ 2) * (1 + |η|) * √(∫ t, ‖φ t‖ ^ 2) := by
  set J := ∫ x : ℝ, (1 + x ^ 2) ^ ε * ‖Z x‖ ^ 2
  have hJ0 : 0 ≤ J := integral_nonneg fun x => by positivity
  set a := η * ζ.im
  set u : ℝ → ℝ := fun t => (1 + t ^ 2) ^ (ε / 2) * ‖Z ((t - a : ℝ) : ℂ)‖
  have hcw : ∀ s : ℝ, Continuous fun x : ℝ => (1 + x ^ 2) ^ s := fun s =>
    (by fun_prop : Continuous fun x : ℝ => 1 + x ^ 2).rpow_const fun x => Or.inl (by positivity)
  have hcu : Continuous u := (hcw _).mul (dZ.continuous.comp (by fun_prop)).norm
  have husq : ∀ t, u t ^ 2 = (1 + t ^ 2) ^ ε * ‖Z ((t - a : ℝ) : ℂ)‖ ^ 2 := fun t => by
    simp only [u, mul_pow]
    rw [← Real.rpow_natCast ((1 + t ^ 2) ^ (ε / 2)) 2, ← Real.rpow_mul (by positivity)]
    norm_num
  have hle : ∀ t, u t ^ 2 ≤ 2 * (1 + a ^ 2) * ((1 + (t - a) ^ 2) ^ ε * ‖Z ((t - a : ℝ) : ℂ)‖ ^ 2) :=
    fun t => by
      rw [husq, ← mul_assoc]
      gcongr
      have h1 : 1 + t ^ 2 ≤ 2 * (1 + a ^ 2) * (1 + (t - a) ^ 2) := by
        nlinarith [sq_nonneg (t - 2 * a), sq_nonneg (a * (t - a))]
      have h2 : (1 : ℝ) ≤ 2 * (1 + a ^ 2) := by nlinarith [sq_nonneg a]
      calc (1 + t ^ 2) ^ ε ≤ (2 * (1 + a ^ 2) * (1 + (t - a) ^ 2)) ^ ε := by gcongr
        _ = (2 * (1 + a ^ 2)) ^ ε * (1 + (t - a) ^ 2) ^ ε := Real.mul_rpow (by positivity) (by positivity)
        _ ≤ _ := by
            gcongr
            simpa using Real.rpow_le_rpow_of_exponent_le h2 hε'
  have hJ' := (hJ.comp_sub_right a).const_mul (2 * (1 + a ^ 2))
  have hui : Integrable fun t => u t ^ 2 := hJ'.mono' (hcu.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun t => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle t)
  have hu2 : MemLp u 2 := (memLp_two_iff_integrable_sq hcu.aestronglyMeasurable).2 hui
  have hu : ∫ t, u t ^ 2 ≤ 2 * (1 + a ^ 2) * J := by
    refine (integral_mono hui hJ' hle).trans_eq ?_
    rw [integral_const_mul, integral_sub_right_eq_self (fun x : ℝ => (1 + x ^ 2) ^ ε * ‖Z x‖ ^ 2) a]
  have h1 := norm_integral_le_cs (f := fun t => linF Z φ ε η ζ t)
    (u := fun t => Real.exp (-ζ.im ^ 2) * u t) (v := fun t => ‖φ t‖) (hu2.const_mul _) hφ.norm
    (fun t => by positivity) (fun t => norm_nonneg _) (fun t => by
      have e : (t : ℂ) + I * η * ζ = ((t - a : ℝ) : ℂ) := by
        obtain ⟨h1, h2⟩ := arg_split t η ζ
        exact Complex.ext h1 (by rw [h2, hζ, mul_zero, ofReal_im])
      rw [linF, norm_mul, norm_mul, norm_mul, exp_sq_norm, norm_wtz, e, hζ]
      simp only [u, mul_zero, sub_zero]
      apply le_of_eq; ring_nf)
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  simp only [mul_pow]
  rw [integral_const_mul, Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.exp_pos _).le]
  have h2 : √(∫ t, u t ^ 2) ≤ √(2 * J) * (1 + |a|) := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    refine hu.trans ?_
    have : 1 + a ^ 2 ≤ (1 + |a|) ^ 2 := by nlinarith [abs_nonneg a, sq_abs a]
    nlinarith
  calc _ ≤ Real.exp (-ζ.im ^ 2) * (√(2 * J) * (1 + |a|)) := by gcongr
    _ = √(2 * J) * (Real.exp (-ζ.im ^ 2) * (1 + |η * ζ.im|)) := by ring
    _ ≤ _ := by gcongr; exact gauss_absorb η ζ.im

end RapidDecay
