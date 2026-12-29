module

public import RapidDecay.Divide
public import RapidDecay.Order

/-!
# The number of zeros of an entire function

Jensen's inequality in the form `|f(0)| ∏ (R / |z|) ≤ max_{|k| = R} |f(k)|`, the product over zeros in
the disc of radius `R` (the other factors are at most one). It bounds the counting function of the zeros by the growth of `f`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal ComplexConjugate
open MeasureTheory Filter Topology Complex Set Metric

namespace RapidDecay

variable {f : ℂ → ℂ} {S : ℂ → ℕ}

/-- Jensen's inequality. -/
theorem jensen_prod (hf : Differentiable ℂ f) (h : ∀ z, analyticOrderAt f z ≠ ⊤) (h0 : f 0 ≠ 0)
    {R M : ℝ} (hR : 0 < R) (hM : ∀ z : ℂ, ‖z‖ = R → ‖f z‖ ≤ M) (Z : Finset ℂ) :
    ‖f 0‖ * ∏ z ∈ Z, (R / ‖z‖) ^ (analyticOrderAt f z).toNat ≤ M := by
  obtain ⟨g, hg, -, hfg⟩ := exists_divide hf Z h
  set n : ℂ → ℕ := fun z => (analyticOrderAt f z).toNat
  set G : ℂ → ℂ := fun k => (∏ z ∈ Z, ((R ^ 2 - conj z * k) / R) ^ n z) * g k with hG
  have dG : Differentiable ℂ G := (Differentiable.fun_finsetProd fun z _ => by fun_prop).mul hg
  have hR0 : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have h1 : ∀ k : ℂ, ‖k‖ = R → ‖G k‖ ≤ M := fun k hk => by
    refine le_trans (le_of_eq ?_) (hM k hk)
    rw [hfg k, hG, norm_mul, norm_mul, norm_prod, norm_prod]
    congr 1
    refine Finset.prod_congr rfl fun z _ => ?_
    rw [norm_pow, norm_pow]
    congr 1
    have e : (R : ℂ) ^ 2 - conj z * k = k * conj (k - z) := by
      rw [map_sub, mul_sub, mul_conj, normSq_eq_norm_sq, hk]; push_cast; ring
    rw [e, norm_div, norm_mul, RCLike.norm_conj, hk, norm_real, Real.norm_of_nonneg hR.le]
    field_simp
  have h2 : ‖G 0‖ ≤ M := by
    refine norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) R) isBounded_ball
      dG.diffContOnCl (fun k hk => h1 k ?_) (subset_closure (mem_ball_self hR))
    rw [frontier_ball _ hR.ne'] at hk
    simpa using hk
  refine le_trans (le_of_eq ?_) h2
  rw [hfg 0, hG, norm_mul, norm_mul, norm_prod, norm_prod, mul_right_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun z hz => ?_
  by_cases hn : n z = 0
  · simp only [n] at hn; simp [n, hn]
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact hn (by simp [n, (hf.analyticAt 0).analyticOrderAt_eq_zero.2 h0])
  rw [norm_pow, norm_pow, ← mul_pow]
  congr 1
  have : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz0
  rw [mul_zero, sub_zero, zero_sub, norm_neg, norm_div, norm_pow, norm_real,
    Real.norm_of_nonneg hR.le]
  field_simp

/-- A bound for `countIn` is a bound for finite subsets. -/
theorem countIn_le_iff {A : Set ℂ} {c : ℝ} (hc : 0 ≤ c) : countIn S A ≤ ENNReal.ofReal c ↔
    ∀ F : Finset ℂ, (∀ z ∈ F, z ∈ A) → ∑ z ∈ F, (S z : ℝ) ≤ c := by
  classical
  have cast : ∀ F : Finset ℂ, ∑ z ∈ F, (S z : ℝ≥0∞) = ENNReal.ofReal (∑ z ∈ F, (S z : ℝ)) :=
    fun F => by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
      exact Finset.sum_congr rfl fun z _ => by simp
  rw [countIn, tsum_subtype A fun z => (S z : ℝ≥0∞), tsum_eq_iSup_sum, iSup_le_iff]
  constructor
  · intro h F hF
    have h1 := h F
    rw [Finset.sum_congr rfl fun z hz => indicator_of_mem (hF z hz) _, cast] at h1
    exact (ENNReal.ofReal_le_ofReal_iff hc).1 h1
  · intro h F
    have h1 := h (F.filter (· ∈ A)) fun z hz => (Finset.mem_filter.1 hz).2
    have e : ∑ z ∈ F, A.indicator (fun z => (S z : ℝ≥0∞)) z =
        ∑ z ∈ F.filter (· ∈ A), (S z : ℝ≥0∞) := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun z _ => by simp [indicator]
    rw [e, cast]
    exact ENNReal.ofReal_le_ofReal h1

/-- Removal of the zero at the origin. -/
theorem exists_div_origin (hf : Differentiable ℂ f) (h : ∀ z, analyticOrderAt f z ≠ ⊤) :
    ∃ (m : ℕ) (g : ℂ → ℂ), Differentiable ℂ g ∧ g 0 ≠ 0 ∧ (∀ k, f k = k ^ m * g k) ∧
      ∀ z, z ≠ 0 → analyticOrderAt g z = analyticOrderAt f z := by
  obtain ⟨g, hg, h0, hfg⟩ := exists_divide hf {0} h
  simp only [Finset.mem_singleton, forall_eq, Finset.prod_singleton, sub_zero] at h0 hfg
  refine ⟨_, g, hg, h0, hfg, fun z hz => ?_⟩
  set m := (analyticOrderAt f 0).toNat
  have e : f = (fun k => k ^ m) * g := funext hfg
  have h1 : analyticOrderAt (fun k : ℂ => k ^ m) z = 0 :=
    AnalyticAt.analyticOrderAt_eq_zero (by fun_prop) |>.2 (pow_ne_zero _ hz)
  rw [e, analyticOrderAt_mul (by fun_prop) (hg.analyticAt z), h1, zero_add]

/-- The number of zeros in discs, bounded by the growth. -/
theorem discGrowth_of_expGrowth (hf : Differentiable ℂ f) (h : ∀ z, analyticOrderAt f z ≠ ⊤)
    {a : ℝ} (ha : 0 ≤ a) (hg : ExpGrowth f a) (hS0 : S 0 = 0)
    (hS : ∀ z, z ≠ 0 → S z ≤ (analyticOrderAt f z).toNat) : DiscGrowth S a := by
  obtain ⟨m, g, dg, g0, hfg, hord⟩ := exists_div_origin hf h
  obtain ⟨C, hC, hb⟩ := hg
  have hordg : ∀ z, analyticOrderAt g z ≠ ⊤ := fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · rw [(dg.analyticAt 0).analyticOrderAt_eq_zero.2 g0]; exact ENat.zero_ne_top
    · rw [hord z hz]; exact h z
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set D := (C * 3 ^ a + |Real.log ‖g 0‖|) / Real.log 2 with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨D, fun r hr => (countIn_le_iff (by positivity)).2 fun F hF => ?_⟩
  have hr0 : 0 < 2 * r := by linarith
  have hra : 1 ≤ r ^ a := Real.one_le_rpow hr ha
  have h1 := jensen_prod dg hordg g0 (R := 2 * r) (M := Real.exp (C * (1 + 2 * r) ^ a)) hr0
    (fun z hz => by
      have h2 := hb z
      rw [hfg, norm_mul, norm_pow, hz] at h2
      exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by linarith))).trans h2) F
  have h2 : (2 : ℝ) ^ (∑ z ∈ F, S z) ≤ ∏ z ∈ F, (2 * r / ‖z‖) ^ (analyticOrderAt g z).toNat := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun z hz => ?_
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [hS0, (dg.analyticAt 0).analyticOrderAt_eq_zero.2 g0]; simp
    · have h3 : ‖z‖ ≤ r := hF z hz
      have h4 : 0 < ‖z‖ := norm_pos_iff.2 hz0
      have h5 : 2 ≤ 2 * r / ‖z‖ := by rw [le_div_iff₀ h4]; linarith
      rw [hord z hz0]
      exact (pow_le_pow_right₀ (by norm_num) (hS z hz0)).trans (by gcongr)
  have hg0 : 0 < ‖g 0‖ := norm_pos_iff.2 g0
  have h3 : ‖g 0‖ * 2 ^ (∑ z ∈ F, S z) ≤ Real.exp (C * (1 + 2 * r) ^ a) :=
    (mul_le_mul_of_nonneg_left h2 hg0.le).trans h1
  have h4 := Real.log_le_log (by positivity) h3
  rw [Real.log_mul hg0.ne' (by positivity), Real.log_pow, Real.log_exp] at h4
  push_cast at h4
  have h5 : (1 + 2 * r) ^ a ≤ 3 ^ a * r ^ a := by
    rw [← Real.mul_rpow (by norm_num) (by linarith)]; gcongr; linarith
  have h6 := neg_abs_le (Real.log ‖g 0‖)
  rw [hD, div_mul_eq_mul_div, le_div_iff₀ hl2]
  nlinarith [mul_le_mul_of_nonneg_left h5 hC, mul_le_mul_of_nonneg_left hra
    (abs_nonneg (Real.log ‖g 0‖))]

end RapidDecay
