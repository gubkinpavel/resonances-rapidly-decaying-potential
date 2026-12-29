module

public import RapidDecay.Signs
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Signed sums of smooth functions

For balanced signs the signed sum of the values of a function supported in a disc is bounded by its
third derivatives.
-/

@[expose] public section

noncomputable section

open Finset

namespace RapidDecay

/-- Approximation by quadratic polynomials with a cubic error. -/
def Quad3 (f : ℂ → ℝ) (M : ℝ) : Prop :=
  ∀ c, ∃ T, IsQuad T ∧ ∀ w, |f w - T w| ≤ M * ‖w - c‖ ^ 3

theorem taylor_isQuad (f0 a1 a2 b1 b2 b3 b4 : ℝ) (c : ℂ) :
    IsQuad fun w => f0 + ((w - c).re * a1 + (w - c).im * a2) + 1 / 2 * ((w - c).re *
      ((w - c).re * b1 + (w - c).im * b2) + (w - c).im * ((w - c).re * b3 + (w - c).im * b4)) := by
  refine ⟨![f0 - c.re * a1 - c.im * a2 + 1 / 2 * (c.re ^ 2 * b1 +
      c.re * c.im * (b2 + b3) + c.im ^ 2 * b4),
    a1 - 1 / 2 * (2 * c.re * b1 + c.im * (b2 + b3)),
    a2 - 1 / 2 * (c.re * (b2 + b3) + 2 * c.im * b4),
    b1 / 2, (b2 + b3) / 2, b4 / 2], fun w => ?_⟩
  beta_reduce
  simp only [Fin.sum_univ_six, mono, Complex.sub_re, Complex.sub_im]
  simp
  ring

theorem cubic_remainder {g0 g1 g2 g3 : ℝ → ℝ} {L : ℝ} (L0 : 0 ≤ L)
    (d0 : ∀ t, HasDerivAt g0 (g1 t) t) (d1 : ∀ t, HasDerivAt g1 (g2 t) t)
    (d2 : ∀ t, HasDerivAt g2 (g3 t) t) (hL : ∀ t, |g3 t| ≤ L) :
    |g0 1 - (g0 0 + g1 0 + 1 / 2 * g2 0)| ≤ L := by
  have key : ∀ g g' : ℝ → ℝ, (∀ t, HasDerivAt g (g' t) t) → g 0 = 0 →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |g' t| ≤ L) → ∀ t ∈ Set.Icc (0 : ℝ) 1, |g t| ≤ L := by
    intro g g' hg g0 hb t ht
    have := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := g')
      (fun x _ => (hg x).hasDerivWithinAt) hb (Set.left_mem_Icc.2 zero_le_one) ht
    rw [g0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1] at this
    exact this.trans (mul_le_of_le_one_right L0 ht.2)
  have s2 := key (fun t => g2 t - g2 0) _ (fun t => (d2 t).sub_const _) (by simp) fun t _ => hL t
  have s1 := key (fun t => g1 t - g1 0 - t * g2 0) _
    (fun t => ((d1 t).sub_const _).sub ((hasDerivAt_id t).mul_const _)) (by simp)
    fun t ht => by simpa using s2 t ht
  have s0 := key (fun t => g0 t - g0 0 - t * g1 0 - t ^ 2 / 2 * g2 0) _
    (fun t => (((d0 t).sub_const _).sub ((hasDerivAt_id t).mul_const _)).sub
      ((((hasDerivAt_id t).pow 2).div_const 2).mul_const _)) (by simp)
    fun t ht => by simpa using s1 t ht
  have := s0 1 (Set.right_mem_Icc.2 zero_le_one)
  refine le_trans (le_of_eq ?_) this
  congr 1; ring

/-- The partial derivatives of a compactly supported function. -/
theorem exists_partials {f : ℂ → ℝ} {n : ℕ} (hf : ContDiff ℝ (n + 1 : ℕ) f)
    (hc : HasCompactSupport f) : ∃ f1 f2 : ℂ → ℝ, ContDiff ℝ n f1 ∧ ContDiff ℝ n f2 ∧
      HasCompactSupport f1 ∧ HasCompactSupport f2 ∧ ∀ (c v : ℂ) (t : ℝ),
        HasDerivAt (fun t : ℝ => f (c + t • v)) (v.re * f1 (c + t • v) + v.im * f2 (c + t • v)) t := by
  have h1 : ContDiff ℝ n (fderiv ℝ f) := hf.fderiv_right (by push_cast; exact le_rfl)
  refine ⟨fun x => fderiv ℝ f x 1, fun x => fderiv ℝ f x Complex.I, h1.clm_apply contDiff_const,
    h1.clm_apply contDiff_const, (hc.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℝ => L 1) rfl,
    (hc.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℝ => L Complex.I) rfl, fun c v t => ?_⟩
  have hγ : HasDerivAt (fun t : ℝ => c + t • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add c
  have h2 := ((hf.differentiable (by simp) (c + t • v)).hasFDerivAt).comp_hasDerivAt t hγ
  refine h2.congr_deriv ?_
  have e : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
  conv_lhs => rw [e]
  rw [map_add, map_smul, map_smul, ← e, smul_eq_mul, smul_eq_mul]

theorem lin_comb_le {a b x y M : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |a * x + b * y| ≤ (|a| + |b|) * M := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, add_mul]
  gcongr

theorem quad3_of_contDiff {f : ℂ → ℝ} (hf : ContDiff ℝ (3 : ℕ) f) (hc : HasCompactSupport f) :
    ∃ M, 0 ≤ M ∧ Quad3 f M := by
  obtain ⟨f1, f2, h1, h2, c1, c2, d⟩ := exists_partials hf hc
  obtain ⟨f11, f12, h11, h12, c11, c12, d1⟩ := exists_partials h1 c1
  obtain ⟨f21, f22, h21, h22, c21, c22, d2⟩ := exists_partials h2 c2
  have third : ∀ g : ℂ → ℝ, ContDiff ℝ (0 + 1 : ℕ) g → HasCompactSupport g →
      ∃ g' : ℂ → ℂ → ℝ, ∃ M : ℝ, 0 ≤ M ∧ (∀ v x, |g' v x| ≤ (|v.re| + |v.im|) * M) ∧
        ∀ (c v : ℂ) (t : ℝ), HasDerivAt (fun t : ℝ => g (c + t • v)) (g' v (c + t • v)) t := by
    intro g hg hgc
    obtain ⟨g1, g2, hg1, hg2, cg1, cg2, dg⟩ := exists_partials hg hgc
    obtain ⟨M1, hM1⟩ := cg1.exists_bound_of_continuous hg1.continuous
    obtain ⟨M2, hM2⟩ := cg2.exists_bound_of_continuous hg2.continuous
    refine ⟨fun v x => v.re * g1 x + v.im * g2 x, max M1 M2,
      ((norm_nonneg _).trans (hM1 0)).trans (le_max_left _ _), fun v x =>
      lin_comb_le ((hM1 x).trans (le_max_left _ _)) ((hM2 x).trans (le_max_right _ _)), dg⟩
  obtain ⟨k1, M1, M10, b1, e1⟩ := third f11 h11 c11
  obtain ⟨k2, M2, M20, b2, e2⟩ := third f12 h12 c12
  obtain ⟨k3, M3, M30, b3, e3⟩ := third f21 h21 c21
  obtain ⟨k4, M4, M40, b4, e4⟩ := third f22 h22 c22
  set M := M1 + M2 + M3 + M4
  have M0 : 0 ≤ M := by positivity
  refine ⟨8 * M, by positivity, fun c => ⟨_, taylor_isQuad (f c) (f1 c) (f2 c) (f11 c) (f12 c)
    (f21 c) (f22 c) c, fun w => ?_⟩⟩
  set v := w - c with hv
  set S := |v.re| + |v.im|
  have S0 : 0 ≤ S := by positivity
  have hS : S ≤ 2 * ‖v‖ := by linarith [Complex.abs_re_le_norm v, Complex.abs_im_le_norm v]
  have := cubic_remainder (L := 8 * M * ‖v‖ ^ 3) (by positivity) (fun t => d c v t)
    (fun t => ((d1 c v t).const_mul v.re).add ((d2 c v t).const_mul v.im))
    (fun t => ((((e1 c v t).const_mul v.re).add ((e2 c v t).const_mul v.im)).const_mul v.re).add
      ((((e3 c v t).const_mul v.re).add ((e4 c v t).const_mul v.im)).const_mul v.im)) fun t => by
      have le : ∀ {x N : ℝ}, |x| ≤ S * N → N ≤ M → |x| ≤ S * M := fun h h' =>
        h.trans (mul_le_mul_of_nonneg_left h' S0)
      have l1 := lin_comb_le (a := v.re) (b := v.im)
        (le (b1 v (c + t • v)) (by simp only [M]; linarith))
        (le (b2 v (c + t • v)) (by simp only [M]; linarith))
      have l2 := lin_comb_le (a := v.re) (b := v.im)
        (le (b3 v (c + t • v)) (by simp only [M]; linarith))
        (le (b4 v (c + t • v)) (by simp only [M]; linarith))
      refine (lin_comb_le (a := v.re) (b := v.im) l1 l2).trans ?_
      calc S * (S * (S * M)) = S ^ 3 * M := by ring
        _ ≤ (2 * ‖v‖) ^ 3 * M := by gcongr
        _ = _ := by ring
  simp only [one_smul, zero_smul, add_zero] at this
  rwa [show c + v = w by simp [hv]] at this

theorem IsQuad.comp {T : ℂ → ℝ} (hT : IsQuad T) (z : ℂ) (ρ : ℝ) :
    IsQuad fun w => T (ρ • (z - w)) := by
  obtain ⟨c, hc⟩ := hT
  refine ⟨![c 0 + c 1 * z.re * ρ + c 2 * z.im * ρ + c 3 * z.re ^ 2 * ρ ^ 2 +
      c 4 * z.re * z.im * ρ ^ 2 + c 5 * z.im ^ 2 * ρ ^ 2,
    -c 1 * ρ - 2 * c 3 * z.re * ρ ^ 2 - c 4 * z.im * ρ ^ 2,
    -c 2 * ρ - c 4 * z.re * ρ ^ 2 - 2 * c 5 * z.im * ρ ^ 2, c 3 * ρ ^ 2, c 4 * ρ ^ 2, c 5 * ρ ^ 2],
    fun w => ?_⟩
  beta_reduce
  rw [hc]
  simp only [Fin.sum_univ_six, mono]
  simp
  ring

theorem Quad3.comp {f : ℂ → ℝ} {M : ℝ} (hf : Quad3 f M) (z : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    Quad3 (fun w => f (ρ • (z - w))) (M * ρ ^ 3) := fun c => by
  obtain ⟨T, h1, h2⟩ := hf (ρ • (z - c))
  refine ⟨_, h1.comp z ρ, fun w => (h2 _).trans (le_of_eq ?_)⟩
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hρ.le, sub_sub_sub_cancel_left, norm_sub_rev c w]
  ring

end RapidDecay
