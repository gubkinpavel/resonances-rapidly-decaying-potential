module

public import RapidDecay.SubsetDepth
public import RapidDecay.HalfPlaneZeros

/-!
# The Poisson sums of the resonances of a compactly supported potential

The zeros of the entire function `w(-k) s(k - x)`, `s(k) = sin k / k`, in the upper half-plane are
estimated by a finite Blaschke product at the point `x + i`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Complex Set Topology Metric
open scoped ComplexConjugate ENNReal

namespace RapidDecay

variable {S : ℂ → ℕ} {V : ℝ → ℝ}

/-- An entire function which decays on the real line. -/
theorem exists_damping : ∃ (g : ℂ → ℂ) (G B : ℝ), Differentiable ℂ g ∧ 0 ≤ G ∧ 0 ≤ B ∧
    (∀ v : ℝ, ‖g v‖ * (1 + |v|) ≤ G) ∧ (∀ k, ‖g k‖ ≤ B * Real.exp ‖k‖) ∧ g I ≠ 0 := by
  have ds : Differentiable ℂ Complex.sin := Complex.differentiable_sin
  have h1 : ((1 : ℕ) : ℕ∞) ≤ analyticOrderAt Complex.sin 0 := by
    rw [Nat.cast_one]
    refine Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 fun h => ?_)
    exact (ds.analyticAt 0).analyticOrderAt_eq_zero.1 h Complex.sin_zero
  obtain ⟨g, dg, hg⟩ := exists_pow_factor ds h1
  have hg' : ∀ k, Complex.sin k = k * g k := fun k => by simpa using hg k
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    dg.continuous.continuousOn
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  have sn : ∀ k, ‖Complex.sin k‖ ≤ Real.exp ‖k‖ := fun k => by
    rw [Complex.sin, norm_div, norm_mul, norm_I, mul_one, norm_ofNat, div_le_iff₀ (by norm_num)]
    refine (norm_sub_le _ _).trans ?_
    have e1 : ‖cexp (-k * I)‖ ≤ Real.exp ‖k‖ := by
      refine (Complex.norm_exp_le_exp_norm _).trans (le_of_eq ?_); simp
    have e2 : ‖cexp (k * I)‖ ≤ Real.exp ‖k‖ := by
      refine (Complex.norm_exp_le_exp_norm _).trans (le_of_eq ?_); simp
    linarith
  refine ⟨g, max (2 * M) 2, max M 1, dg, by positivity, by positivity, fun v => ?_, fun k => ?_,
    fun h => ?_⟩
  · rcases le_total |v| 1 with h | h
    · refine le_trans ?_ (le_max_left _ _)
      have h2 := hM v (by simpa using h)
      nlinarith [abs_nonneg v, norm_nonneg (g v)]
    · refine le_trans ?_ (le_max_right _ _)
      have h2 : |v| * ‖g v‖ ≤ 1 := by
        have h3 : ‖Complex.sin v‖ ≤ 1 := by
          rw [← ofReal_sin, norm_real]; exact Real.abs_sin_le_one v
        rwa [hg', norm_mul, norm_real, Real.norm_eq_abs] at h3
      nlinarith [norm_nonneg (g v)]
  · have e0 := Real.one_le_exp (norm_nonneg k)
    rcases le_total ‖k‖ 1 with h | h
    · calc ‖g k‖ ≤ M * 1 := by rw [mul_one]; exact hM k (by simpa using h)
        _ ≤ _ := mul_le_mul (le_max_left _ _) e0 zero_le_one (by positivity)
    · have h2 := sn k
      rw [hg', norm_mul] at h2
      calc ‖g k‖ ≤ 1 * Real.exp ‖k‖ := by nlinarith [norm_nonneg (g k)]
        _ ≤ _ := by gcongr; exact le_max_right _ _
  · have h2 := hg' I
    rw [h, mul_zero, Complex.sin_eq_zero_iff] at h2
    obtain ⟨n, hn⟩ := h2
    have := congrArg Complex.im hn
    simp at this

theorem order_ne_top {f : ℂ → ℂ} (hf : Differentiable ℂ f) {p : ℂ} (hp : f p ≠ 0) (z : ℂ) :
    analyticOrderAt f z ≠ ⊤ := fun h => by
  have h2 : AnalyticOnNhd ℂ f univ := hf.differentiableOn.analyticOnNhd isOpen_univ
  have h3 := h2.eq_of_eventuallyEq (g := 0) (fun _ _ => analyticAt_const) (z₀ := z)
    (analyticOrderAt_eq_top.1 h)
  exact hp (by rw [h3]; rfl)

/-- The sum over the zeros from the Blaschke product at height one. -/
theorem sum_of_blaschke {f : ℂ → ℂ} (df : Differentiable ℂ f) {x Q A B M c : ℝ} (hc : 0 < c)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hg : ∀ k, 0 ≤ k.im → ‖f k‖ ≤ B * Real.exp (A * ‖k‖))
    (hr : ∀ u : ℝ, ‖f u‖ ≤ M) (hp : f (x + I) ≠ 0) (hQ : M * Real.exp A ≤ Q * ‖f (x + I)‖)
    (F : Finset ℂ) (hF : ∀ z ∈ F, c ≤ z.im) (hz : ∀ z ∈ F, S z ≤ (analyticOrderAt f z).toNat)
    (hz0 : ∀ z ∈ F, f z = 0) :
    ∑ z ∈ F, (S z : ℝ) * poisK z x ≤ (2 + 2 / c ^ 2) * Q ^ 2 := by
  set k : ℂ := x + I with hk
  have kim : k.im = 1 := by simp [hk]
  have kre : k.re = x := by simp [hk]
  have f0 : 0 < ‖f k‖ := norm_pos_iff.2 hp
  set n : ℂ → ℕ := fun z => (analyticOrderAt f z).toNat with hn
  have h1 := blaschke_div df (order_ne_top df hp) hA hB hg hr F (k := k) (by rw [kim]; norm_num)
  rw [kim, mul_one] at h1
  have kz : ∀ z ∈ F, 0 < ‖k - z‖ := fun z h => by
    rw [norm_pos_iff, sub_ne_zero]; rintro rfl; exact hp (hz0 _ h)
  set P := ∏ z ∈ F, ‖k - z‖ ^ n z with hP
  have P0 : 0 < P := Finset.prod_pos fun z h => pow_pos (kz z h) _
  set P' := ∏ z ∈ F, ‖k - conj z‖ ^ n z with hP'
  have P'0 : 0 ≤ P' := Finset.prod_nonneg fun z _ => by positivity
  have h2 : P' ≤ Q * P := by
    have : ‖f k‖ * P' ≤ ‖f k‖ * (Q * P) := by
      refine h1.trans ((mul_le_mul_of_nonneg_right hQ P0.le).trans (le_of_eq (by ring)))
    exact le_of_mul_le_mul_left this f0
  have h3 : P' ^ 2 ≤ Q ^ 2 * P ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ P'0 h2 2
  set t : ℂ → ℝ := fun z => 4 * z.im / ‖k - z‖ ^ 2 with ht
  have t0 : ∀ z ∈ F, 0 ≤ t z := fun z h => by
    have := hc.trans_le (hF z h); positivity
  have h4 : P' ^ 2 = P ^ 2 * ∏ z ∈ F, (1 + t z) ^ n z := by
    rw [hP', hP, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun z h => ?_
    rw [← pow_mul, ← pow_mul, mul_comm (n z) 2, pow_mul, pow_mul, ← mul_pow]
    congr 1
    have := kz z h
    rw [ht]
    field_simp
    rw [norm_sub_sq_sep, norm_sub_sq_sep, conj_re, conj_im, kim]
    ring
  have h5 : ∏ z ∈ F, (1 + t z) ^ n z ≤ Q ^ 2 := by
    rw [h4, mul_comm (Q ^ 2)] at h3
    exact le_of_mul_le_mul_left h3 (by positivity)
  have h6 : ∑ z ∈ F, (S z : ℝ) * t z ≤ Q ^ 2 := by
    calc ∑ z ∈ F, (S z : ℝ) * t z ≤ ∑ z ∈ F, (n z : ℝ) * t z :=
          Finset.sum_le_sum fun z h => mul_le_mul_of_nonneg_right (by exact_mod_cast hz z h) (t0 z h)
      _ ≤ 1 + ∑ z ∈ F, (n z : ℝ) * t z := by linarith
      _ ≤ ∏ z ∈ F, (1 + (n z : ℝ) * t z) := one_add_sum_le_prod' F fun z h =>
          mul_nonneg (Nat.cast_nonneg _) (t0 z h)
      _ ≤ ∏ z ∈ F, (1 + t z) ^ n z := Finset.prod_le_prod₀
          (fun z h => add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (t0 z h)))
          fun z h => one_add_mul_le_pow (by linarith [t0 z h]) _
      _ ≤ _ := h5
  have h7 : ∀ z ∈ F, poisK z x ≤ (2 + 2 / c ^ 2) * t z := fun z h => by
    have zc := hF z h
    have z0 := hc.trans_le zc
    have h8 : ‖k - z‖ ^ 2 ≤ (2 + 2 / c ^ 2) * ((x - z.re) ^ 2 + z.im ^ 2) := by
      rw [norm_sub_sq_sep, kre, kim]
      have h9 : 2 ≤ 2 / c ^ 2 * z.im ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        nlinarith [pow_le_pow_left₀ hc.le zc 2]
      have h10 : 0 ≤ 2 / c ^ 2 * (x - z.re) ^ 2 := by positivity
      nlinarith [sq_nonneg (1 + z.im), sq_nonneg (x - z.re)]
    have := kz z h
    rw [poisK, abs_of_pos z0, ht, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    calc z.im * ‖k - z‖ ^ 2 ≤ z.im * ((2 + 2 / c ^ 2) * ((x - z.re) ^ 2 + z.im ^ 2)) :=
          mul_le_mul_of_nonneg_left h8 z0.le
      _ ≤ 4 * (z.im * ((2 + 2 / c ^ 2) * ((x - z.re) ^ 2 + z.im ^ 2))) := by
          have : 0 ≤ z.im * ((2 + 2 / c ^ 2) * ((x - z.re) ^ 2 + z.im ^ 2)) := by positivity
          linarith
      _ = _ := by ring
  calc _ ≤ ∑ z ∈ F, (S z : ℝ) * ((2 + 2 / c ^ 2) * t z) :=
        Finset.sum_le_sum fun z h => mul_le_mul_of_nonneg_left (h7 z h) (Nat.cast_nonneg _)
    _ = (2 + 2 / c ^ 2) * ∑ z ∈ F, (S z : ℝ) * t z := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity)

end RapidDecay
