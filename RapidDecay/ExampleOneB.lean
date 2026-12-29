module

public import RapidDecay.ExampleOne

/-!
# A potential whose Jost function has order one and infinite type: conclusion
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Complex Set Topology
open scoped ComplexConjugate ENNReal

namespace RapidDecay

variable {V : ℝ → ℝ} {C c : ℝ}

/-- The optimal line in the estimate of the potential. -/
theorem double_of_lines (hc : Continuous V) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ Y S : ℝ, 1 ≤ Y → 0 ≤ S → S = D * Real.exp (ylog Y) →
      ∀ x, S * Real.exp (-2 * Y * x) ≤ 1 / 4 →
          |V x| ≤ 16 * Real.pi * (S * Real.exp (-2 * Y * x)) ∧
          |V (-x)| ≤ 16 * Real.pi * (S * Real.exp (-2 * Y * x))) :
    ∃ C c : ℝ, 0 < c ∧ ∀ x : ℝ, |V x| ≤ C * Real.exp (-c * Real.exp (2 * |x|)) := by
  set c := 1 / (4 * Real.exp 1) with hcd
  have e0 := Real.exp_pos 1
  have e3 : Real.exp 1 < 3 := Real.exp_one_lt_three
  have c0 : 0 < c := by positivity
  set K := D * Real.exp 150 with hK
  have K0 : 0 ≤ K := by positivity
  have t1 : Tendsto (fun x : ℝ => Real.exp (2 * x)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop two_pos)
  have t2 : Tendsto (fun x : ℝ => K * Real.exp (-c * Real.exp (2 * x))) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_atBot.comp (t1.const_mul_atTop_of_neg (neg_neg_of_pos c0))).const_mul K
    simpa using this
  obtain ⟨X, hX⟩ := eventually_atTop.1 ((t2.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4)).and
    ((t1.eventually_ge_atTop (12 * Real.exp 1)).and (eventually_ge_atTop 0)))
  have far : ∀ x, X ≤ x → |V x| ≤ 16 * Real.pi * K * Real.exp (-c * Real.exp (2 * x)) ∧
      |V (-x)| ≤ 16 * Real.pi * K * Real.exp (-c * Real.exp (2 * x)) := fun x hx => by
    obtain ⟨h1, h2, x0⟩ := hX x hx
    set Z := Real.exp (2 * x) / (2 * Real.exp 1) with hZ
    have Z6 : 6 ≤ Z := by rw [hZ, le_div_iff₀ (by positivity)]; linarith
    have hl : Real.log (2 * Z) = 2 * x - 1 := by
      rw [hZ, show 2 * (Real.exp (2 * x) / (2 * Real.exp 1)) = Real.exp (2 * x) / Real.exp 1 by
        field_simp, Real.log_div (Real.exp_pos _).ne' e0.ne', Real.log_exp, Real.log_exp]
    have hy : ylog (Z - 5) = Z * (2 * x - 1) := by
      rw [ylog, abs_of_nonneg (by linarith), sub_add_cancel, hl]
    have hcZ : c * Real.exp (2 * x) = Z / 2 := by rw [hcd, hZ]; field_simp; ring
    have h10 : 10 * x ≤ Z / 2 + 150 := by
      have q := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 2 * x by positivity)
      have : x ^ 2 / 6 ≤ Z / 2 := by
        rw [hZ, div_div, div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith [sq_nonneg x]
      nlinarith [sq_nonneg (x - 30)]
    have key : D * Real.exp (ylog (Z - 5)) * Real.exp (-2 * (Z - 5) * x) ≤
        K * Real.exp (-c * Real.exp (2 * x)) := by
      have m : ∀ a b : ℝ, D * Real.exp a * Real.exp b = D * Real.exp (a + b) := fun a b => by
        rw [Real.exp_add]; ring
      rw [hK, m, m, hy]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hD
      rw [show -c * Real.exp (2 * x) = -(Z / 2) by rw [neg_mul, hcZ]]; nlinarith
    have h3 := h (Z - 5) _ (by linarith) (by positivity) rfl x (key.trans h1)
    have p : 0 ≤ 16 * Real.pi := by positivity
    rw [mul_assoc (16 * Real.pi)]
    exact ⟨h3.1.trans (mul_le_mul_of_nonneg_left key p), h3.2.trans (mul_le_mul_of_nonneg_left key p)⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -|X|) (b := |X|)).exists_bound_of_continuousOn hc.continuousOn
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  refine ⟨16 * Real.pi * K + M * Real.exp (c * Real.exp (2 * |X|)), c, c0, fun x => ?_⟩
  rw [add_mul]
  rcases le_total X |x| with hx | hx
  · have : |V x| ≤ 16 * Real.pi * K * Real.exp (-c * Real.exp (2 * |x|)) := by
      rcases abs_choice x with e | e
      · have := (far |x| hx).1; rwa [congrArg V e] at this
      · have := (far |x| hx).2; rwa [show -|x| = x by rw [e, neg_neg]] at this
    exact this.trans (le_add_of_nonneg_right (by positivity))
  · have h1 := hM x (abs_le.1 (hx.trans (le_abs_self X)))
    refine h1.trans (le_trans ?_ (le_add_of_nonneg_left (by positivity)))
    rw [mul_assoc, ← Real.exp_add]
    refine le_mul_of_one_le_right M0 (Real.one_le_exp ?_)
    have : Real.exp (2 * |x|) ≤ Real.exp (2 * |X|) :=
      Real.exp_le_exp.2 (by linarith [hx.trans (le_abs_self X)])
    nlinarith

/-- The Jost function is not of exponential type. -/
theorem not_expType_of_cosh (hU : ∀ k, wU V k = Ub coshB k) : ¬ ExpType (wJ (cpx V)) := by
  rintro ⟨C, A, h⟩
  set B := |A| + C ^ 2 + Real.exp 1 + 9 with hB
  set y := Real.exp B with hy
  have e0 := Real.exp_pos 1
  have B0 : 0 ≤ B := by positivity
  have y1 : 1 ≤ y := Real.one_le_exp B0
  have y0 : 0 < y := by linarith
  set J := ∫ t : ℝ, Real.exp (y * t) * ech t with hJ
  have h1 := coshB_im_ge y1
  rw [show Real.log y = B from Real.log_exp B, ← hJ] at h1
  have h2 : wU V (y * I) = ((J ^ 2 - 4 * y ^ 2 : ℝ) : ℂ) := by
    rw [hU, Ub, coshB_neg, coshB_im, ← hJ]
    push_cast
    linear_combination (4 * (y : ℂ) ^ 2) * I_sq
  have nI : ‖(y * I : ℂ)‖ = y := by rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg y0.le]
  have h3 : ‖wU V (y * I)‖ ≤ C ^ 2 * Real.exp (2 * |A| * y) := by
    have a1 := h (y * I)
    have a2 := h (-(y * I))
    rw [norm_neg] at a2
    rw [nI] at a1 a2
    have C0 : 0 ≤ C := by
      by_contra! h'
      have := (norm_nonneg _).trans a1
      nlinarith [Real.exp_pos (A * y)]
    calc ‖wU V (y * I)‖ = ‖wJ (cpx V) (y * I)‖ * ‖wJ (cpx V) (-(y * I))‖ := by rw [wU, norm_mul]
      _ ≤ C * Real.exp (A * y) * (C * Real.exp (A * y)) :=
          mul_le_mul a1 a2 (norm_nonneg _) (by positivity)
      _ = C ^ 2 * Real.exp (2 * A * y) := by
          rw [show 2 * A * y = A * y + A * y by ring, Real.exp_add]; ring
      _ ≤ _ := by gcongr; exact le_abs_self A
  rw [h2, norm_real, Real.norm_eq_abs] at h3
  have h4 := (le_abs_self _).trans h3
  set E := Real.exp (2 * |A| * y) with hE
  have E1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have h5 : Real.exp (2 * (y * B - Real.exp 1 * y)) ≤ J ^ 2 := by
    rw [show 2 * (y * B - Real.exp 1 * y) = ((2 : ℕ) : ℝ) * (y * B - Real.exp 1 * y) by push_cast; ring,
      Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le h1 2
  have h6 : 2 * (y * B - Real.exp 1 * y) = 2 * |A| * y + 2 * (C ^ 2 + 9) * y := by rw [hB]; ring
  rw [h6, Real.exp_add, ← hE] at h5
  have h7 : 4 * y ^ 2 + C ^ 2 < Real.exp (2 * (C ^ 2 + 9) * y) := by
    have q := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 2 * (C ^ 2 + 9) * y by positivity)
    have : 18 * y ≤ 2 * (C ^ 2 + 9) * y := by nlinarith [sq_nonneg C, mul_nonneg (sq_nonneg C) y0.le]
    have h8 : (18 * y) ^ 2 ≤ (2 * (C ^ 2 + 9) * y) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
    have h9 : C ^ 2 ≤ 2 * (C ^ 2 + 9) * y := by nlinarith [sq_nonneg C, mul_nonneg (sq_nonneg C) y0.le]
    nlinarith [sq_nonneg y]
  have h8 : E * (4 * y ^ 2 + C ^ 2) < E * Real.exp (2 * (C ^ 2 + 9) * y) :=
    mul_lt_mul_of_pos_left h7 (by linarith)
  nlinarith [sq_nonneg y]

/-- Superlinear counting functions. -/
theorem limsup_top_of_not_growth {S : ℂ → ℕ} (hf : ∀ r : ℝ, countIn S {z | ‖z‖ ≤ r} ≠ ⊤)
    (h : ¬ DiscGrowth S 1) :
    limsup (fun r : ℝ => countIn S {z | ‖z‖ ≤ r} / ENNReal.ofReal r) atTop = ⊤ := by
  by_contra h1
  obtain ⟨M, hM1, hM2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (lt_top_iff_ne_top.2 h1)
  obtain ⟨R, hR⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt hM1)
  set R1 := max R 1
  set N := (countIn S {z | ‖z‖ ≤ R1}).toReal
  have N0 : 0 ≤ N := ENNReal.toReal_nonneg
  refine h ⟨M + N, fun r hr => ?_⟩
  have r0 : 0 < r := by linarith
  rw [Real.rpow_one]
  rcases le_total R1 r with h2 | h2
  · have h3 := (hR r ((le_max_left _ _).trans h2)).le
    rw [ENNReal.div_le_iff (by simpa using r0) ENNReal.ofReal_ne_top] at h3
    refine h3.trans ?_
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg M)]
   
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  · refine (countIn_mono S (B := {z | ‖z‖ ≤ R1}) (fun z hz => le_trans (α := ℝ) hz h2)).trans ?_
    rw [← ENNReal.ofReal_toReal (hf R1)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg M.2 r0.le, NNReal.coe_nonneg M])

/-- **Section 6.1**, order one. -/
theorem exists_order_one' :
    ∃ V : ℝ → ℝ, Continuous V ∧ NoEigenvalues V ∧ ¬ EssCompactSupport V ∧
      (∃ C c : ℝ, 0 < c ∧ ∀ x : ℝ, |V x| ≤ C * Real.exp (-c * Real.exp (2 * |x|))) ∧
      entireOrder (jostFunction V) = 1 ∧ ¬ ExpType (jostFunction V) ∧ convExponent (res V) = 1 ∧
      limsup (fun r : ℝ => countIn (res V) {z | ‖z‖ ≤ r} / ENNReal.ofReal r) atTop = ⊤ := by
  obtain ⟨D, D0, hD⟩ := coshB_bound
  have strip : StripDecay coshB := .of_four fun Y => ⟨D * Real.exp (ylog Y), fun k hk => (hD k).trans (by
    gcongr; exact ylog_mono (hk.trans (le_abs_self Y)))⟩
  obtain ⟨V, cV, eV, nV, hU, -, -, hl⟩ := exists_line_potential coshB_differentiable coshB_conj
    strip coshB_zero
  have dV := double_of_lines cV D0 fun Y T hY hT e x hx => by
    have l1 : ∀ u, ‖coshB (ln Y u)‖ ≤ T * ((1 + ‖ln Y u‖) ^ 3)⁻¹ := fun u => by
      have := hD (ln Y u); rw [show (ln Y u).im = Y by simp [ln], ← e] at this
      exact this.trans (mul_le_mul_of_nonneg_left (inv_pow_four_le _) hT)
    exact hl Y T hY hT l1 (fun u => by rw [coshB_neg]; exact l1 u) x hx
  obtain ⟨C, c, hc, hb⟩ := dV
  have dec : ∀ δ : ℝ, 0 < δ → DecayClass δ V := fun δ hδ =>
    (pointwise_of_double hc hb).decayClass hδ cV
  have hord : entireOrder (jostFunction V) ≤ 1 := by
    refine EReal.le_of_forall_lt_iff_le.1 fun z hz => ?_
    have hz1 : 1 < z := by exact_mod_cast hz
    have h1 := (order_bounds' (by positivity) (dec (1 / (z - 1)) (by
      have : 0 < z - 1 := by linarith
      positivity))).1
    have : 0 < z - 1 := by linarith
    rwa [rho, one_div_one_div, add_sub_cancel] at h1
  have nT : ¬ ExpType (jostFunction V) := by
    rw [jostFunction_eq eV]; exact not_expType_of_cosh hU
  have t := compactSupport_tfae' one_pos (dec 1 one_pos)
  have nC : ¬ EssCompactSupport V := fun h => nT ((t.out 2 3).2 h)
  have nD : ¬ DiscGrowth (resLow V) 1 := fun h => nT ((t.out 2 4).2 h)
  have hr : resLow V = res V := funext fun z => by
    unfold resLow
    split_ifs with h
    · rfl
    · by_contra h1; exact h ((noEigenvalues_iff_res eV).1 nV z (Ne.symm h1))
  have h0 : ¬ ∀ᵐ x : ℝ, V x = 0 := fun h => nC ⟨0, h.mono fun x hx _ => hx⟩
  obtain ⟨c1, c2, -⟩ := convExponent_eq_order' eV h0 (hord.trans_lt (EReal.coe_lt_top 1))
  have o1 := le_antisymm hord c2
  rw [hr] at c1 nD
  refine ⟨V, cV, nV, nC, ⟨C, c, hc, hb⟩, o1, nT, by rw [c1, o1], limsup_top_of_not_growth ?_ nD⟩
  intro r
  obtain ⟨C, hC⟩ := discGrowth_of_decay one_pos (dec 1 one_pos)
  refine ((countIn_mono _ (B := {z | ‖z‖ ≤ max r 1}) fun z hz => ?_).trans_lt ((hC (max r 1) (le_max_right _ _)).trans_lt
    ENNReal.ofReal_lt_top)).ne
  exact le_trans (α := ℝ) hz (le_max_left _ _)

end RapidDecay
