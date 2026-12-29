module

public import RapidDecay.Split

/-!
# Decay in horizontal strips
-/

@[expose] public section

noncomputable section

open Filter Topology Complex Set

namespace RapidDecay

/-- `f = O((1+|k|)^{-n})` in every horizontal strip. -/
def StripO (n : ℕ) (f : ℂ → ℂ) : Prop :=
  ∀ Y : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℂ, |k.im| ≤ Y → ‖f k‖ ≤ C * ((1 + ‖k‖) ^ n)⁻¹

namespace StripO

variable {n m : ℕ} {f g : ℂ → ℂ}

theorem mono (h : StripO n f) (hm : m ≤ n) : StripO m f := fun Y => by
  obtain ⟨C, h0, hC⟩ := h Y
  refine ⟨C, h0, fun k hk => (hC k hk).trans ?_⟩
  gcongr
  linarith [norm_nonneg k]

theorem add (hf : StripO n f) (hg : StripO n g) : StripO n fun k => f k + g k := fun Y => by
  obtain ⟨C, h0, hC⟩ := hf Y
  obtain ⟨C', h0', hC'⟩ := hg Y
  exact ⟨C + C', by positivity, fun k hk => (norm_add_le _ _).trans
    (by rw [add_mul]; exact add_le_add (hC k hk) (hC' k hk))⟩

theorem neg (hf : StripO n f) : StripO n fun k => -f k := fun Y => by
  simpa using hf Y

theorem sub (hf : StripO n f) (hg : StripO n g) : StripO n fun k => f k - g k := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem mul (hf : StripO n f) (hg : StripO m g) : StripO (n + m) fun k => f k * g k := fun Y => by
  obtain ⟨C, h0, hC⟩ := hf Y
  obtain ⟨C', h0', hC'⟩ := hg Y
  refine ⟨C * C', by positivity, fun k hk => ?_⟩
  rw [norm_mul, pow_add, mul_inv]
  calc _ ≤ C * ((1 + ‖k‖) ^ n)⁻¹ * (C' * ((1 + ‖k‖) ^ m)⁻¹) := by
        gcongr
        · exact hC k hk
        · exact hC' k hk
    _ = _ := by ring

theorem const (c : ℂ) : StripO 0 fun _ => c := fun _ => ⟨‖c‖, norm_nonneg _, by simp⟩

theorem const_mul (c : ℂ) (hf : StripO n f) : StripO n fun k => c * f k := by
  simpa using (const c).mul hf

theorem comp_neg (hf : StripO n f) : StripO n fun k => f (-k) := fun Y => by
  obtain ⟨C, h0, hC⟩ := hf Y
  exact ⟨C, h0, fun k hk => by simpa using hC (-k) (by simpa using hk)⟩

theorem congr (hf : StripO n f) (h : ∀ k, g k = f k) : StripO n g := by
  rwa [funext h]

theorem exp_sub_one (hf : StripO n f) : StripO n fun k => cexp (f k) - 1 := fun Y => by
  obtain ⟨C, h0, hC⟩ := hf Y
  refine ⟨C * Real.exp C, by positivity, fun k hk => ?_⟩
  have h1 : ‖f k‖ ≤ C := (hC k hk).trans (mul_le_of_le_one_right h0
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [norm_nonneg k]))))
  have h3 : ‖cexp (f k) - 1‖ ≤ ‖f k‖ * Real.exp ‖f k‖ := by
    simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp (f k) 1
  calc _ ≤ C * ((1 + ‖k‖) ^ n)⁻¹ * Real.exp C := h3.trans (by gcongr; exact hC k hk)
    _ = _ := by ring

theorem exp_sub_sub (hf : StripO n f) : StripO (n + n) fun k => cexp (f k) - 1 - f k := fun Y => by
  obtain ⟨C, h0, hC⟩ := hf Y
  refine ⟨C ^ 2 * Real.exp C, by positivity, fun k hk => ?_⟩
  have h1 : ‖f k‖ ≤ C := (hC k hk).trans (mul_le_of_le_one_right h0
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [norm_nonneg k]))))
  have h3 : ‖cexp (f k) - 1 - f k‖ ≤ ‖f k‖ ^ 2 * Real.exp ‖f k‖ := by
    have := Complex.norm_exp_sub_sum_le_norm_mul_exp (f k) 2
    simpa [Finset.sum_range_succ, sub_sub] using this
  calc _ ≤ (C * ((1 + ‖k‖) ^ n)⁻¹) ^ 2 * Real.exp C := h3.trans (by gcongr; exact hC k hk)
    _ = _ := by rw [pow_add, mul_pow]; field_simp

/-- It is enough to have the bound for large `|Re k|`. -/
theorem of_large (hf : Continuous f)
    (h : ∀ Y : ℝ, ∃ C R : ℝ, ∀ k : ℂ, |k.im| ≤ Y → R ≤ |k.re| → ‖f k‖ ≤ C * ((1 + ‖k‖) ^ n)⁻¹) :
    StripO n f := fun Y => by
  obtain ⟨C, R, hC⟩ := h Y
  have hcomp : IsCompact (reProdIm (Icc (-R) R) (Icc (-Y) Y)) :=
    isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn (f := fun k => f k * (1 + ‖k‖ : ℝ) ^ n)
    (by have : Continuous fun k : ℂ => ((1 + ‖k‖ : ℝ) : ℂ) := by fun_prop
        fun_prop)
  refine ⟨max |C| M, le_max_of_le_left (abs_nonneg _), fun k hk => ?_⟩
  rcases le_total R |k.re| with h1 | h1
  · exact (hC k hk h1).trans (by gcongr; exact (le_abs_self C).trans (le_max_left _ _))
  · have h2 := hM k (mem_reProdIm.2 ⟨abs_le.1 h1, abs_le.1 hk⟩)
    have hp : 0 < (1 + ‖k‖) ^ n := by positivity
    rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg (by positivity)] at h2
    rw [← div_eq_mul_inv, le_div_iff₀ hp]
    exact h2.trans (le_max_right _ _)

theorem dec3 (hf : StripO 3 f) : Dec3 f := by
  obtain ⟨C, -, hC⟩ := hf 1
  exact ⟨C, hC⟩

end StripO

end RapidDecay
