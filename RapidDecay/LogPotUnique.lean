module

public import RapidDecay.Defs

/-!
# Uniqueness of the parameters of the logarithmic potential

If `x² g(x)` is integrable at infinity for the function `g` of (1.14), then the number `m` and the
polynomial `Q` are determined by the multiset. Indeed, the difference of two such functions is
`P(x²) + c log x` with a polynomial `P`, and it is bounded away from zero at infinity unless `P = 0`
and `c = 0`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Asymptotics

namespace RapidDecay

/-- If `x² f(x)` is integrable at infinity, then `f` is not bounded away from zero there. -/
theorem not_eventually_le_abs {f : ℝ → ℝ} (h : IntegrableOn (fun x => x ^ 2 * f x) (Ioi 1)) {ε : ℝ}
    (hε : 0 < ε) : ¬ ∀ᶠ x in atTop, ε ≤ |f x| := by
  intro h1
  obtain ⟨X, hX⟩ := eventually_atTop.1 h1
  have h2 : IntegrableOn (fun _ : ℝ => ε) (Ioi (max X 1)) := by
    refine Integrable.mono' (h.mono_set (Ioi_subset_Ioi (le_max_right X 1))).norm
      aestronglyMeasurable_const ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => ?_)
    have hx1 : X < x := (le_max_left _ _).trans_lt hx
    have hx2 : 1 < x := (le_max_right _ _).trans_lt hx
    have h3 := hX x hx1.le
    rw [Real.norm_of_nonneg hε.le, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg x)]
    have h4 : 1 ≤ x ^ 2 := one_le_pow₀ hx2.le
    nlinarith [mul_le_mul_of_nonneg_right h4 (abs_nonneg (f x))]
  rw [integrableOn_const_iff] at h2
  simp [hε.ne'] at h2

/-- A polynomial plus a multiple of the logarithm is bounded away from zero at infinity, unless it
vanishes. -/
theorem poly_add_log_eq_zero {R : Polynomial ℝ} {c : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ¬ ∀ᶠ x in atTop, ε ≤ |R.eval x + c * Real.log x|) : R = 0 ∧ c = 0 := by
  rcases lt_or_ge 0 R.degree with hd | hd
  · exfalso
    have h1 := Polynomial.abs_tendsto_atTop (P := R) hd
    have h2 : (fun x : ℝ => x) =O[atTop] fun x => R.eval x := by
      have := Polynomial.isBigO_atTop_of_degree_le (P := (Polynomial.X : Polynomial ℝ)) (Q := R) (by
        have h5 := Polynomial.natDegree_pos_iff_degree_pos.2 hd
        rw [Polynomial.degree_X,
          Polynomial.degree_eq_natDegree (Polynomial.ne_zero_of_degree_gt hd)]
        exact_mod_cast h5)
      simpa using this
    have h3 : (fun x : ℝ => c * Real.log x) =o[atTop] fun x => R.eval x :=
      (Real.isLittleO_log_id_atTop.const_mul_left c).trans_isBigO h2
    refine h 1 one_pos ?_
    filter_upwards [h3.def (show (0 : ℝ) < 1 / 2 by norm_num), h1.eventually_ge_atTop 2]
      with x hx1 hx2
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hx1
    have := abs_sub_abs_le_abs_sub (R.eval x) (-(c * Real.log x))
    rw [abs_neg, sub_neg_eq_add] at this
    linarith
  · obtain ⟨a, rfl⟩ : ∃ a, R = Polynomial.C a := ⟨_, Polynomial.eq_C_of_degree_le_zero hd⟩
    simp only [Polynomial.eval_C] at h
    have hc : c = 0 := by
      by_contra hc
      have h1 : Tendsto (fun x => |c| * Real.log x) atTop atTop :=
        Real.tendsto_log_atTop.const_mul_atTop (abs_pos.2 hc)
      refine h 1 one_pos ?_
      filter_upwards [h1.eventually_ge_atTop (|a| + 1), eventually_ge_atTop 1] with x hx1 hx2
      have h2 := abs_sub_abs_le_abs_sub (c * Real.log x) (-a)
      rw [abs_neg, sub_neg_eq_add, abs_mul, abs_of_nonneg (Real.log_nonneg hx2), add_comm _ a] at h2
      linarith
    refine ⟨?_, hc⟩
    by_contra ha
    have ha' : a ≠ 0 := fun h0 => ha (by simp [h0])
    exact h |a| (abs_pos.2 ha') (Eventually.of_forall fun x => by simp [hc])

/-- For a given multiset there is at most one pair `(m,Q)` for which `x² g(x)` is integrable at
infinity. -/
theorem logPot_unique' {S : ℂ → ℕ} {q m m' : ℕ} {Q Q' : Polynomial ℝ}
    (h : IntegrableOn (fun x => x ^ 2 * logPot S q m Q x) (Ioi 1))
    (h' : IntegrableOn (fun x => x ^ 2 * logPot S q m' Q' x) (Ioi 1)) : m = m' ∧ Q = Q' := by
  set R := (Q - Q').comp (Polynomial.X ^ 2) with hR
  have h1 : IntegrableOn (fun x => x ^ 2 * (R.eval x + 2 * ((m : ℝ) - m') * Real.log x))
      (Ioi 1) := by
    refine (h.sub h').congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply, logPot, hR, Polynomial.eval_comp, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X]
    ring
  obtain ⟨h2, h3⟩ := poly_add_log_eq_zero fun ε hε => not_eventually_le_abs h1 hε
  constructor
  · have : (m : ℝ) = m' := by linarith
    exact_mod_cast this
  · have h4 : ∀ y : ℝ, 0 ≤ y → (Q - Q').eval y = 0 := fun y hy => by
      have := congrArg (Polynomial.eval √y) h2
      simpa [hR, Polynomial.eval_comp, Real.sq_sqrt hy] using this
    have h5 : Q - Q' = 0 := Polynomial.eq_zero_of_infinite_isRoot _
      ((Ici_infinite (0 : ℝ)).mono fun y hy => h4 y hy)
    exact sub_eq_zero.1 h5

end RapidDecay
