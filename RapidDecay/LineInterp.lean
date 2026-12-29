module

public import RapidDecay.Realize
public import RapidDecay.ThreeLines

/-!
# Square integrability on the lines: conclusion

The bounds on the right side of the strip and the proof of Lemma 8.3.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

variable {Z : ℂ → ℂ} {φ : ℝ → ℂ} {ε η N C δ : ℝ}

theorem one_add_abs_sub_le (t a : ℝ) : 1 + |t - a| ≤ (1 + |t|) * (1 + |a|) := by
  have := abs_sub t a
  nlinarith [abs_nonneg t, abs_nonneg a, mul_nonneg (abs_nonneg t) (abs_nonneg a)]

/-- The pointwise bound in the strip. -/
theorem linF_le (hδ : 0 < δ) (hC : 0 ≤ C)
    (hb : ∀ k : ℂ, ‖Z k‖ ≤ (1 + |k.re|) * Real.exp (C * (1 + |k.im|) ^ rho δ)) {ζ : ℂ}
    (h0 : 0 ≤ ζ.re) (h1 : ζ.re ≤ 1) (t : ℝ) : ‖linF Z φ ε η ζ t‖ ≤
      Real.exp 1 * (1 + |η|) * Real.exp (C * (1 + |η|) ^ rho δ) *
        ((1 + |t|) * (1 + t ^ 2) ^ ((ε - (ε + 2) * ζ.re) / 2)) * ‖φ t‖ := by
  obtain ⟨e1, e2⟩ := arg_split t η ζ
  have h2 := hb (t + I * η * ζ)
  rw [e1, e2] at h2
  have h3 : |η * ζ.re| ≤ |η| := by
    rw [abs_mul, abs_of_nonneg h0]; exact mul_le_of_le_one_right (abs_nonneg η) h1
  have h4 : Real.exp (C * (1 + |η * ζ.re|) ^ rho δ) ≤ Real.exp (C * (1 + |η|) ^ rho δ) := by
    have := one_le_rho hδ
    gcongr
  have h5 : Real.exp (ζ.re ^ 2 - ζ.im ^ 2) ≤ Real.exp 1 * Real.exp (-ζ.im ^ 2) := by
    rw [← Real.exp_add]; gcongr; nlinarith
  have h6 := one_add_abs_sub_le t (η * ζ.im)
  have h7 := gauss_absorb η ζ.im
  rw [linF, norm_mul, norm_mul, norm_mul, exp_sq_norm, norm_wtz]
  set W := (1 + t ^ 2) ^ ((ε - (ε + 2) * ζ.re) / 2)
  have hW : 0 ≤ W := by positivity
  set E := Real.exp (C * (1 + |η|) ^ rho δ)
  calc _ ≤ (Real.exp 1 * Real.exp (-ζ.im ^ 2)) * (((1 + |t|) * (1 + |η * ζ.im|)) * E) * W * ‖φ t‖ := by
        gcongr
        exact h2.trans (mul_le_mul h6 h4 (Real.exp_pos _).le (by positivity))
    _ = Real.exp 1 * (Real.exp (-ζ.im ^ 2) * (1 + |η * ζ.im|)) * E * ((1 + |t|) * W) * ‖φ t‖ := by ring
    _ ≤ _ := by gcongr

theorem linF_right (hδ : 0 < δ) (hC : 0 ≤ C)
    (hb : ∀ k : ℂ, ‖Z k‖ ≤ (1 + |k.re|) * Real.exp (C * (1 + |k.im|) ^ rho δ)) (hφ : MemLp φ 2)
    {ζ : ℂ} (hζ : ζ.re = 1) : ‖∫ t, linF Z φ ε η ζ t‖ ≤
      Real.exp 1 * √(2 * Real.pi) * (1 + |η|) * Real.exp (C * (1 + |η|) ^ rho δ) *
        √(∫ t, ‖φ t‖ ^ 2) := by
  set u : ℝ → ℝ := fun t => (1 + |t|) * (1 + t ^ 2)⁻¹
  have hcu : Continuous u := (by fun_prop : Continuous fun t : ℝ => 1 + |t|).mul
    ((by fun_prop : Continuous fun t : ℝ => 1 + t ^ 2).inv₀ fun t => by positivity)
  have hle : ∀ t, u t ^ 2 ≤ 2 * (1 + t ^ 2)⁻¹ := fun t => by
    simp only [u]
    have h1 : 0 < 1 + t ^ 2 := by positivity
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_pow, div_le_div_iff₀ (by positivity) h1]
    have : (1 + |t|) ^ 2 ≤ 2 * (1 + t ^ 2) := by nlinarith [sq_nonneg (1 - |t|), sq_abs t]
    nlinarith
  have hi := integrable_inv_one_add_sq.const_mul 2
  have hui : Integrable fun t => u t ^ 2 := hi.mono' (hcu.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun t => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle t)
  have hu2 : MemLp u 2 := (memLp_two_iff_integrable_sq hcu.aestronglyMeasurable).2 hui
  have hu : ∫ t, u t ^ 2 ≤ 2 * Real.pi := by
    refine (integral_mono hui hi hle).trans_eq ?_
    rw [integral_const_mul, integral_univ_inv_one_add_sq]
  set D := Real.exp 1 * (1 + |η|) * Real.exp (C * (1 + |η|) ^ rho δ)
  have hD : 0 ≤ D := by positivity
  have h1 := norm_integral_le_cs (f := fun t => linF Z φ ε η ζ t) (u := fun t => D * u t)
    (v := fun t => ‖φ t‖) (hu2.const_mul _) hφ.norm (fun t => by positivity)
    (fun t => norm_nonneg _) (fun t => by
      refine (linF_le hδ hC hb (by rw [hζ]; exact zero_le_one) hζ.le t).trans_eq ?_
      rw [hζ, show (ε - (ε + 2) * 1) / 2 = -1 by ring, Real.rpow_neg_one])
  refine h1.trans ?_
  simp only [mul_pow]
  rw [integral_const_mul, Real.sqrt_mul (by positivity), Real.sqrt_sq hD]
  calc _ ≤ D * √(2 * Real.pi) * √(∫ t, ‖φ t‖ ^ 2) := by gcongr
    _ = _ := by simp only [D]; ring

/-- The analytic family is bounded in the strip. -/
theorem linF_bdd (hδ : 0 < δ) (hC : 0 ≤ C) (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (hb : ∀ k : ℂ, ‖Z k‖ ≤ (1 + |k.re|) * Real.exp (C * (1 + |k.im|) ^ rho δ))
    (hφ : Measurable φ) {M : ℝ} (hM : ∀ t, ‖φ t‖ ≤ M) (hN : ∀ t, N < |t| → φ t = 0) :
    ∃ B : ℝ, ∀ ζ : ℂ, 0 ≤ ζ.re → ζ.re ≤ 1 → ‖∫ t, linF Z φ ε η ζ t‖ ≤ B := by
  set D := Real.exp 1 * (1 + |η|) * Real.exp (C * (1 + |η|) ^ rho δ)
  have hc : Continuous fun t : ℝ => D * ((1 + |t|) * (1 + t ^ 2)) := by fun_prop
  have hi : Integrable fun t : ℝ => D * ((1 + |t|) * (1 + t ^ 2)) * ‖φ t‖ := by
    refine Integrable.mono' (g := (Icc (-N) N).indicator fun t => D * ((1 + |t|) * (1 + t ^ 2)) * M)
      ((integrable_indicator_iff measurableSet_Icc).2
        ((hc.mul continuous_const).continuousOn.integrableOn_compact isCompact_Icc))
      (hc.measurable.mul hφ.norm).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    by_cases ht : t ∈ Icc (-N) N
    · rw [indicator_of_mem ht]; gcongr; exact hM t
    · rw [indicator_of_notMem ht, hN t (by by_contra h; exact ht (abs_le.1 (not_lt.1 h))), norm_zero,
        mul_zero]
  refine ⟨_, fun ζ h0 h1 => norm_integral_le_of_norm_le hi (Eventually.of_forall fun t => ?_)⟩
  refine (linF_le hδ hC hb h0 h1 t).trans ?_
  have ht : 1 ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg t]
  have h2 : (1 + t ^ 2) ^ ((ε - (ε + 2) * ζ.re) / 2) ≤ 1 + t ^ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le ht (show (ε - (ε + 2) * ζ.re) / 2 ≤ 1 by nlinarith)
  gcongr

/-- The bound for the integral over a segment. -/
theorem segment_sq_le (hδ : 0 < δ) (hC : 0 ≤ C) (dZ : Differentiable ℂ Z) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hb : ∀ k : ℂ, ‖Z k‖ ≤ (1 + |k.re|) * Real.exp (C * (1 + |k.im|) ^ rho δ))
    (hJ : Integrable fun x : ℝ => (1 + x ^ 2) ^ ε * ‖Z x‖ ^ 2) (y : ℝ) {N : ℝ} (hN : 0 ≤ N) :
    ∫ t in (-N)..N, ‖Z (ln y t)‖ ^ 2 ≤
      ((√(2 * ∫ x : ℝ, (1 + x ^ 2) ^ ε * ‖Z x‖ ^ 2) + Real.exp 1 * √(2 * Real.pi)) *
        (1 + |y / (ε / (ε + 2))|) * Real.exp (C * (1 + |y / (ε / (ε + 2))|) ^ rho δ)) ^ 2 := by
  set θ := ε / (ε + 2)
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := by simp only [θ]; rw [div_le_one (by linarith)]; linarith
  set η := y / θ
  set φ : ℝ → ℂ := (Icc (-N) N).indicator fun t => conj (Z (ln y t))
  have cZ : Continuous fun t => conj (Z (ln y t)) :=
    continuous_conj.comp (dZ.continuous.comp (continuous_ln y))
  have hφ : Measurable φ := cZ.measurable.indicator measurableSet_Icc
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -N) (b := N)).exists_bound_of_continuousOn cZ.continuousOn
  have hM' : ∀ t, ‖φ t‖ ≤ |M| := fun t => by
    by_cases ht : t ∈ Icc (-N) N
    · simp only [φ, indicator_of_mem ht]; exact (hM t ht).trans (le_abs_self M)
    · simp only [φ, indicator_of_notMem ht, norm_zero]; exact abs_nonneg M
  have hsupp : ∀ t, N < |t| → φ t = 0 := fun t ht =>
    indicator_of_notMem (fun h => absurd (abs_le.2 h) (not_le.2 ht)) _
  have hφsq : ∀ t, ‖φ t‖ ^ 2 = (Icc (-N) N).indicator (fun t => ‖Z (ln y t)‖ ^ 2) t := fun t => by
    by_cases ht : t ∈ Icc (-N) N
    · simp only [φ, indicator_of_mem ht, RCLike.norm_conj]
    · simp only [φ, indicator_of_notMem ht]; simp
  have hcsq : Continuous fun t => ‖Z (ln y t)‖ ^ 2 := (dZ.continuous.comp (continuous_ln y)).norm.pow 2
  have hφ2 : MemLp φ 2 := by
    refine (memLp_two_iff_integrable_sq_norm hφ.aestronglyMeasurable).2 ?_
    simp only [hφsq]
    exact (integrable_indicator_iff measurableSet_Icc).2
      (hcsq.continuousOn.integrableOn_compact isCompact_Icc)
  have hint : ∫ t, ‖φ t‖ ^ 2 = ∫ t in (-N)..N, ‖Z (ln y t)‖ ^ 2 := by
    simp only [hφsq]
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith)]
  set Φ := ∫ t in (-N)..N, ‖Z (ln y t)‖ ^ 2
  have hΦ : 0 ≤ Φ := by rw [← hint]; exact integral_nonneg fun t => by positivity
  set E := Real.exp (C * (1 + |η|) ^ rho δ)
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  set L := √(2 * ∫ x : ℝ, (1 + x ^ 2) ^ ε * ‖Z x‖ ^ 2)
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  set P := (L + Real.exp 1 * √(2 * Real.pi)) * (1 + |η|) * E
  have hP : 0 ≤ P := by positivity
  -- the three lines theorem
  have h3 : ‖∫ t, linF Z φ ε η θ t‖ ≤ P * √Φ := by
    obtain ⟨B, hB⟩ := linF_bdd (ε := ε) (η := η) hδ hC hε.le hε' hb hφ hM' hsupp
    have := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁'
      (fun ζ => ∫ t, linF Z φ ε η ζ t) (z := (θ : ℂ)) (a := P * √Φ) (b := P * √Φ)
      ⟨by simpa using hθ0.le, by simpa using hθ1⟩
      (differentiable_linF dZ hφ hM' hsupp ε η).diffContOnCl
      ⟨B, by rintro _ ⟨ζ, hζ, rfl⟩; exact hB ζ hζ.1 hζ.2⟩
      (fun ζ hζ => by
        refine (linF_left dZ hε.le hε' hJ hφ2 hζ).trans ?_
        rw [hint]
        gcongr
        calc L * (1 + |η|) ≤ (L + Real.exp 1 * √(2 * Real.pi)) * (1 + |η|) * 1 := by
              rw [mul_one]; gcongr; exact le_add_of_nonneg_right (by positivity)
          _ ≤ _ := by simp only [P]; gcongr)
      (fun ζ hζ => by
        refine (linF_right hδ hC hb hφ2 hζ).trans ?_
        rw [hint]
        simp only [P]
        gcongr
        exact le_add_of_nonneg_left hL)
    rcases (by positivity : 0 ≤ P * √Φ).eq_or_lt with h0 | h0
    · rw [← h0] at this ⊢
      simpa [Real.zero_rpow hθ0.ne'] using this
    · rwa [← Real.rpow_add h0, ofReal_re, sub_add_cancel, Real.rpow_one] at this
  have h4 : ∀ t, linF Z φ ε η θ t = ((Real.exp (θ ^ 2) * ‖φ t‖ ^ 2 : ℝ) : ℂ) := fun t => by
    have e1 : wtz ε θ t = 1 := by
      have : ((ε : ℂ) - (ε + 2) * θ) = 0 := by
        have h2 : ε - (ε + 2) * θ = 0 := by simp only [θ]; field_simp; ring
        exact_mod_cast h2
      rw [wtz, this, zero_div, zero_mul, Complex.exp_zero]
    have e2 : (t : ℂ) + I * η * θ = ln y t := by
      have : η * θ = y := div_mul_cancel₀ y hθ0.ne'
      rw [ln, mul_assoc, ← ofReal_mul, this, mul_comm]
    rw [linF, e1, e2, mul_one]
    by_cases ht : t ∈ Icc (-N) N
    · simp only [φ, indicator_of_mem ht, RCLike.norm_conj]
      rw [mul_assoc, mul_conj, normSq_eq_norm_sq]; push_cast; rfl
    · simp only [φ, indicator_of_notMem ht]; simp
  simp only [h4] at h3
  rw [integral_complex_ofReal, norm_real, integral_const_mul, hint, Real.norm_of_nonneg (by positivity)] at h3
  have h5 : Φ ≤ P * √Φ := (le_mul_of_one_le_left hΦ (Real.one_le_exp (sq_nonneg θ))).trans h3
  have h6 := Real.sq_sqrt hΦ
  have h7 : √Φ ≤ P := by
    rcases (Real.sqrt_nonneg Φ).eq_or_lt with h0 | h0
    · rw [← h0]; exact hP
    · refine le_of_mul_le_mul_right ?_ h0
      rw [← sq, h6]; exact h5
  rw [← h6]
  gcongr

/-- **Lemma 8.3** with the weight one on the lines. -/
theorem lineL2_of_weight (hδ : 0 < δ) (hC : 0 ≤ C) (dZ : Differentiable ℂ Z) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hb : ∀ k : ℂ, ‖Z k‖ ≤ (1 + |k.re|) * Real.exp (C * (1 + |k.im|) ^ rho δ))
    (hJ : Integrable fun x : ℝ => (1 + x ^ 2) ^ ε * ‖Z x‖ ^ 2) : ∃ C' : ℝ, 0 ≤ C' ∧ LineL2 Z δ C' := by
  set θ := ε / (ε + 2)
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := by simp only [θ]; rw [div_le_one (by linarith)]; linarith
  set L := √(2 * ∫ x : ℝ, (1 + x ^ 2) ^ ε * ‖Z x‖ ^ 2) + Real.exp 1 * √(2 * Real.pi)
  have hL : 0 ≤ L := by positivity
  set T := (θ⁻¹) ^ rho δ
  have hT : 0 ≤ T := by positivity
  refine ⟨L ^ 2 + 2 * (1 + C) * T, by positivity, fun y => ?_⟩
  have hX := one_le_rpow_rho hδ y
  have hη := le_rpow_rho hδ (y / θ)
  set P := L * (1 + |y / θ|) * Real.exp (C * (1 + |y / θ|) ^ rho δ)
  have hcsq : Continuous fun t => ‖Z (ln y t)‖ ^ 2 := (dZ.continuous.comp (continuous_ln y)).norm.pow 2
  have h1 := fun n : ℕ => segment_sq_le hδ hC dZ hε hε' hb hJ y (Nat.cast_nonneg (α := ℝ) n)
  have ta : Tendsto (fun n : ℕ => -(n : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have hi : Integrable fun t => ‖Z (ln y t)‖ ^ 2 := by
    refine integrable_of_intervalIntegral_norm_bounded (P ^ 2) (fun n : ℕ =>
      hcsq.integrableOn_Ioc) ta tendsto_natCast_atTop_atTop (Eventually.of_forall fun n => ?_)
    simp only [Real.norm_of_nonneg (sq_nonneg ‖Z (ln y _)‖)]
    exact h1 n
  refine ⟨hi, (le_of_tendsto' (intervalIntegral_tendsto_integral hi ta tendsto_natCast_atTop_atTop)
    h1).trans ?_⟩
  have h2 : (1 + |y / θ|) ^ rho δ ≤ T * (1 + |y|) ^ rho δ := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ (by linarith [one_le_rho hδ])
    rw [abs_div, abs_of_pos hθ0, mul_add, mul_one, div_eq_inv_mul]
    gcongr
    exact (one_le_inv₀ hθ0).2 hθ1
  set X := (1 + |y|) ^ rho δ
  calc P ^ 2 ≤ (L * Real.exp (T * X) * Real.exp (C * (T * X))) ^ 2 := by
        simp only [P]
        gcongr
        exact (hη.trans h2).trans (by linarith [Real.add_one_le_exp (T * X)])
    _ = L ^ 2 * Real.exp (2 * (1 + C) * T * X) := by
        rw [mul_assoc, ← Real.exp_add, mul_pow, ← Real.exp_natCast_mul]; push_cast; ring_nf
    _ ≤ _ := mul_exp_le (by positivity) hX

end RapidDecay
