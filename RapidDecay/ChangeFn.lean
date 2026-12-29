module

public import RapidDecay.Rigid
public import RapidDecay.Realize

/-!
# Finite changes: the new product and its bounds

Let `w = w_V`. If `A ⊂ Res(V)`, then `w` is divisible by the polynomial with the roots `A`. We
replace this polynomial by the one with the roots `B` and obtain an entire function `w'`. The points
of `A` and `B` together with the zeros at the origin are counted in two multisets with the same number
of elements, so that `w'(k) w'(-k) / (w(k) w(-k))` is a quotient of two polynomials in `k^{-2}`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Complex Set Topology
open scoped ComplexConjugate

namespace RapidDecay

variable {A B : Multiset ℂ} {F g H H' : ℂ → ℂ} {δ C : ℝ}

/-- Division of an entire function by a polynomial. -/
theorem exists_div_msProd (A : Multiset ℂ) (dF : Differentiable ℂ F)
    (h : ∀ z, (A.count z : ℕ∞) ≤ analyticOrderAt F z) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ k, F k = msProd A k * g k := by
  induction A using Multiset.induction_on generalizing F with
  | empty => exact ⟨F, dF, fun k => by simp [msProd]⟩
  | cons a A ih =>
    have h1 : F a = 0 := by
      have h2 := h a
      by_contra h3
      rw [(dF.analyticAt a).analyticOrderAt_eq_zero.2 h3, Multiset.count_cons_self] at h2
      simp at h2
    have dG : Differentiable ℂ (dslope F a) := by
      rw [← differentiableOn_univ] at dF ⊢
      exact (Complex.differentiableOn_dslope Filter.univ_mem).2 dF
    have e : ∀ k, F k = (k - a) * dslope F a k := fun k => by
      have := sub_smul_dslope F a k
      rw [h1, sub_zero, smul_eq_mul] at this
      exact this.symm
    obtain ⟨g, dg, hg⟩ := ih dG fun z => by
      have h2 := h z
      have h3 : analyticOrderAt F z =
          (({a} : Multiset ℂ).count z : ℕ∞) + analyticOrderAt (dslope F a) z := by
        rw [← msProd_order]
        have : F = msProd {a} * dslope F a := by
          funext k
          rw [e k]
          simp [msProd]
        conv_lhs => rw [this]
        exact analyticOrderAt_mul ((differentiable_msProd _).analyticAt z) (dG.analyticAt z)
      rw [h3, ← Multiset.singleton_add, Multiset.count_add, Nat.cast_add] at h2
      exact (ENat.add_le_add_iff_left (ENat.natCast_ne_top _)).1 h2
    exact ⟨g, dg, fun k => by rw [e k, hg k, msProd_cons, mul_assoc]⟩

/-- The product `w(k) w(-k)` for `w = P_A g`. -/
def prodU (A : Multiset ℂ) (g : ℂ → ℂ) (k : ℂ) : ℂ :=
  msProd A k * g k * (msProd A (-k) * g (-k))

theorem prodU_neg (A : Multiset ℂ) (g : ℂ → ℂ) (k : ℂ) : prodU A g (-k) = prodU A g k := by
  rw [prodU, prodU, neg_neg, mul_comm]

theorem differentiable_prodU (A : Multiset ℂ) (dg : Differentiable ℂ g) :
    Differentiable ℂ (prodU A g) := by
  have h1 : Differentiable ℂ fun k => msProd A k * g k := (differentiable_msProd A).mul dg
  exact h1.mul (h1.comp differentiable_neg)

theorem msProd_mul_neg (A : Multiset ℂ) {k : ℂ} (hk : k ≠ 0) : msProd A k * msProd A (-k) =
    k ^ A.card * (-k) ^ A.card * (sqPoly A).eval ((k ^ 2)⁻¹) := by
  rw [msProd_eq_mul hk, msProd_eq_mul (neg_ne_zero.2 hk), ← prod_mul_prod_neg]; ring

/-- The quotient of the two products. -/
theorem prodU_mul (hc : A.card = B.card) (g : ℂ → ℂ) {k : ℂ} (hk : k ≠ 0) :
    prodU B g k * (sqPoly A).eval ((k ^ 2)⁻¹) = prodU A g k * (sqPoly B).eval ((k ^ 2)⁻¹) := by
  have h1 := msProd_mul_neg A hk
  have h2 := msProd_mul_neg B hk
  rw [← hc] at h2
  rw [prodU, prodU]
  linear_combination (g k * g (-k)) * ((sqPoly A).eval ((k ^ 2)⁻¹) * h2 -
    (sqPoly B).eval ((k ^ 2)⁻¹) * h1)

theorem sqPoly_real (sA : SymmFin A) (x : ℝ) : ((sqPoly A).eval (x : ℂ)).im = 0 := by
  rw [← conj_eq_iff_im, sqPoly_eval, map_multiset_prod, Multiset.map_map]
  conv_rhs => rw [← sA, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun a _ => ?_
  simp

theorem sqPoly_ne_zero {x : ℝ} (hx : x ≠ 0) (hA : ∀ a ∈ A, a.im ≠ 0 ∨ a = 0) :
    (sqPoly A).eval (((x : ℂ) ^ 2)⁻¹) ≠ 0 := by
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  rw [sqPoly_eval]
  refine Multiset.prod_ne_zero fun h => ?_
  obtain ⟨a, ha, h1⟩ := Multiset.mem_map.1 h
  have h2 : a ^ 2 = (x : ℂ) ^ 2 := by
    field_simp at h1
    linear_combination -h1
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h3 | h3 <;> rcases hA a ha with h4 | h4
  · exact h4 (by simp [h3])
  · exact hx' (by rw [← h3, h4])
  · exact h4 (by simp [h3])
  · exact hx' (by rw [← neg_eq_zero, ← h3, h4])

/-- A polynomial divisible by `X^n` is `O(s^n)` near the origin. -/
theorem poly_small {P : Polynomial ℂ} {n : ℕ} (h : Polynomial.X ^ n ∣ P) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℂ, ‖s‖ ≤ 1 → ‖P.eval s‖ ≤ M * ‖s‖ ^ n := by
  obtain ⟨Q, rfl⟩ := h
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    Q.continuous.continuousOn
  refine ⟨M, (norm_nonneg _).trans (hM 0 (by simp)), fun s hs => ?_⟩
  rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, norm_mul, norm_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (hM s (by simpa using hs)) (by positivity)

/-- `∏(1 - a² s)` is between `1/2` and `2` for small `s`. -/
theorem sqPoly_near (A : Multiset ℂ) : ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ k : ℂ, X₀ ≤ ‖k‖ →
    1 / 2 ≤ ‖(sqPoly A).eval ((k ^ 2)⁻¹)‖ ∧ ‖(sqPoly A).eval ((k ^ 2)⁻¹)‖ ≤ 2 := by
  have h : Tendsto (fun s : ℂ => ‖(sqPoly A).eval s‖) (𝓝 0) (𝓝 1) := by
    have := ((sqPoly A).continuous.tendsto 0).norm
    rwa [← Polynomial.coeff_zero_eq_eval_zero, sqPoly_coeff_zero, norm_one] at this
  have h1 := (h.eventually (Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) one_lt_two))
  obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨max 1 (2 / r), le_max_left _ _, fun k hk => h2 ?_⟩
  have h3 : 1 ≤ ‖k‖ := (le_max_left _ _).trans hk
  have h4 : 2 / r ≤ ‖k‖ := (le_max_right _ _).trans hk
  rw [dist_zero_right, norm_inv, norm_pow]
  rw [div_le_iff₀ hr] at h4
  rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
  nlinarith

/-- The estimate `‖H'‖ ≤ 4 ‖H‖ + O(k^{-2n+2})` far from the origin. -/
theorem far_bound {n : ℕ} (hd : Polynomial.X ^ n ∣ sqPoly B - sqPoly A)
    (h : ∀ k : ℂ, k ≠ 0 → (H' k + 4 * k ^ 2) * (sqPoly A).eval ((k ^ 2)⁻¹) =
      (H k + 4 * k ^ 2) * (sqPoly B).eval ((k ^ 2)⁻¹)) :
    ∃ X₀ M : ℝ, 1 ≤ X₀ ∧ 0 ≤ M ∧ ∀ k : ℂ, X₀ ≤ ‖k‖ →
      ‖H' k‖ ≤ 4 * ‖H k‖ + M * ‖k‖ ^ 2 * ((‖k‖ ^ 2)⁻¹) ^ n := by
  obtain ⟨X, hX, hA⟩ := sqPoly_near A
  obtain ⟨Y, hY, hB⟩ := sqPoly_near B
  obtain ⟨M, hM, hD⟩ := poly_small hd
  refine ⟨max X Y, 8 * M, hX.trans (le_max_left _ _), by positivity, fun k hk => ?_⟩
  have h1 := (hA k ((le_max_left _ _).trans hk)).1
  have h2 := (hB k ((le_max_right _ _).trans hk)).2
  have hk1 : 1 ≤ ‖k‖ := hX.trans ((le_max_left _ _).trans hk)
  have hk0 : k ≠ 0 := norm_pos_iff.1 (by linarith)
  have h3 := hD ((k ^ 2)⁻¹) (by
    rw [norm_inv, norm_pow]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hk1))
  rw [norm_inv, norm_pow, Polynomial.eval_sub] at h3
  have h4 : H' k * (sqPoly A).eval ((k ^ 2)⁻¹) = H k * (sqPoly B).eval ((k ^ 2)⁻¹) +
      4 * k ^ 2 * ((sqPoly B).eval ((k ^ 2)⁻¹) - (sqPoly A).eval ((k ^ 2)⁻¹)) := by
    linear_combination h k hk0
  have h5 : ‖H' k‖ * (1 / 2) ≤ ‖H k‖ * 2 + 4 * ‖k‖ ^ 2 * (M * ((‖k‖ ^ 2)⁻¹) ^ n) := by
    calc ‖H' k‖ * (1 / 2) ≤ ‖H' k‖ * ‖(sqPoly A).eval ((k ^ 2)⁻¹)‖ :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = _ := by rw [← norm_mul, h4]
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat]
        exact add_le_add (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
          (mul_le_mul_of_nonneg_left h3 (by positivity))
  linarith

/-- The property `LineL1` is preserved. -/
theorem lineL1_change (dH' : Differentiable ℂ H') (hC : 0 ≤ C) (hδ : 0 < δ)
    (hd : Polynomial.X ^ 2 ∣ sqPoly B - sqPoly A)
    (h : ∀ k : ℂ, k ≠ 0 → (H' k + 4 * k ^ 2) * (sqPoly A).eval ((k ^ 2)⁻¹) =
      (H k + 4 * k ^ 2) * (sqPoly B).eval ((k ^ 2)⁻¹)) (hL : LineL1 H δ C) :
    ∃ C' : ℝ, 0 ≤ C' ∧ LineL1 H' δ C' := by
  obtain ⟨X, M, hX, hM, h1⟩ := far_bound hd h
  obtain ⟨N, hN⟩ := (isCompact_closedBall (0 : ℂ) X).exists_bound_of_continuousOn
    dH'.continuous.continuousOn
  have N0 : 0 ≤ N := (norm_nonneg _).trans (hN 0 (by simp; linarith))
  set D : ℝ := 2 * M + N * (1 + X ^ 2) with hDef
  have hD : 0 ≤ D := by positivity
  have key : ∀ y u : ℝ, ‖H' (ln y u)‖ ≤ 4 * ‖H (ln y u)‖ + D * (1 + u ^ 2)⁻¹ := fun y u => by
    have hu : u ^ 2 ≤ ‖ln y u‖ ^ 2 := by
      have : |(ln y u).re| ≤ ‖ln y u‖ := abs_re_le_norm _
      rw [← sq_abs u]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      simpa [ln] using this
    have h0 : 0 < 1 + u ^ 2 := by positivity
    rcases le_total X ‖ln y u‖ with h2 | h2
    · refine (h1 _ h2).trans (add_le_add le_rfl ?_)
      have h3 : 1 ≤ ‖ln y u‖ ^ 2 := one_le_pow₀ (hX.trans h2)
      rw [mul_assoc, sq ((‖ln y u‖ ^ 2)⁻¹), ← mul_assoc (‖ln y u‖ ^ 2),
        mul_inv_cancel₀ (by positivity), one_mul]
      calc M * (‖ln y u‖ ^ 2)⁻¹ ≤ M * (2 * (1 + u ^ 2)⁻¹) := by
            refine mul_le_mul_of_nonneg_left ?_ hM
            rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) h0]
            linarith
        _ = 2 * M * (1 + u ^ 2)⁻¹ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [hDef]; nlinarith [sq_nonneg X])
            (by positivity)
    · have h3 : ‖ln y u‖ ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      have h4 : N ≤ D * (1 + u ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ h0, hDef]
        nlinarith
      linarith [hN _ (by simpa using h2 : ln y u ∈ Metric.closedBall 0 X),
        norm_nonneg (H (ln y u))]
  refine ⟨C + (4 + D * Real.pi), by positivity, fun y => ?_⟩
  obtain ⟨i1, i2⟩ := hL y
  have i3 : Integrable fun u : ℝ => 4 * ‖H (ln y u)‖ + D * (1 + u ^ 2)⁻¹ :=
    (i1.norm.const_mul 4).add (integrable_inv_one_add_sq.const_mul D)
  have hc : Continuous fun u : ℝ => H' (ln y u) := dH'.continuous.comp (by unfold ln; fun_prop)
  refine ⟨i3.mono' hc.aestronglyMeasurable (.of_forall (key y)), ?_⟩
  have h2 := integral_mono_of_nonneg (.of_forall fun u => norm_nonneg _) i3 (.of_forall (key y))
  rw [integral_add (i1.norm.const_mul 4) (integrable_inv_one_add_sq.const_mul D),
    integral_const_mul, integral_const_mul, integral_univ_inv_one_add_sq] at h2
  refine h2.trans ?_
  set t := (1 + |y|) ^ rho δ
  have ht : 1 ≤ t := Real.one_le_rpow (by linarith [abs_nonneg y]) (by unfold rho; positivity)
  have h3 : 1 ≤ Real.exp (C * t) := Real.one_le_exp (by positivity)
  have hE : 0 ≤ 4 + D * Real.pi := by positivity
  calc 4 * (∫ u, ‖H (ln y u)‖) + D * Real.pi
      ≤ 4 * Real.exp (C * t) + D * Real.pi * Real.exp (C * t) := by
        have := le_mul_of_one_le_right (by positivity : 0 ≤ D * Real.pi) h3
        linarith
    _ = Real.exp (C * t) * (4 + D * Real.pi) := by ring
    _ ≤ Real.exp (C * t) * Real.exp ((4 + D * Real.pi) * t) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have := Real.add_one_le_exp ((4 + D * Real.pi) * t)
        nlinarith
    _ = _ := by rw [← Real.exp_add, ← add_mul]

end RapidDecay
