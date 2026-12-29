module

public import RapidDecay.MarchenkoFormula
public import RapidDecay.Plancherel

/-!
# A uniform weighted estimate of the tail of the potential

If `‖k b/w‖ ≤ M` in `L²` of the line `Im k = Y` and `M e^{-2YX} ≤ 1/8`, then
`∫_X^∞ V² e^{4Yx} dx ≤ 5 M²`. The estimate depends on the data only through `M`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

theorem integral_exp_neg_Ioi {a : ℝ} (ha : 0 < a) (x : ℝ) :
    IntegrableOn (fun y : ℝ => Real.exp (-a * y)) (Ioi x) ∧
      ∫ y in Ioi x, Real.exp (-a * y) = Real.exp (-a * x) / a :=
  ⟨integrableOn_exp_mul_Ioi (by linarith) x, by
    rw [integral_exp_mul_Ioi (by linarith), neg_div_neg_eq]⟩

section core

variable {V G : ℝ → ℝ} {Y M : ℝ}

theorem tail_core_step (hY : 1 ≤ Y) (hM : 0 < M) (hV : Integrable V)
    (hG : Integrable fun x => G x ^ 2) (hGM : ∫ x, G x ^ 2 ≤ 2 * M ^ 2)
    (h : ∀ x, |V x| ≤ Real.exp (-(2 * Y) * x) * G x + M * Real.exp (-(2 * Y) * x) *
      ((∫ y in Ioi x, |V y|) * (1 + (∫ y in Ioi x, |V y|) * Real.exp (∫ y in Ioi x, |V y|))))
    {x : ℝ} (hx : M * Real.exp (-(2 * Y) * x) ≤ 1 / 8) (hT : ∫ y in Ioi x, |V y| ≤ 1) :
    ∫ y in Ioi x, |V y| ≤ 2 * (M * Real.exp (-(2 * Y) * x)) := by
  set T : ℝ → ℝ := fun x => ∫ y in Ioi x, |V y| with hTd
  have T0 : ∀ x, 0 ≤ T x := fun x => integral_nonneg fun y => abs_nonneg _
  have Tm : ∀ y, x ≤ y → T y ≤ T x := fun y hy =>
    tail_anti (fun _ => abs_nonneg _) hV.abs hy
  set e := Real.exp (-(2 * Y) * x) with he
  have e0 : 0 < e := Real.exp_pos _
  obtain ⟨i1, v1⟩ := integral_exp_neg_Ioi (a := 2 * Y) (by linarith) x
  obtain ⟨i2, v2⟩ := integral_exp_neg_Ioi (a := 4 * Y) (by linarith) x
  have ee : Real.exp (-(4 * Y) * x) = e * e := by rw [he, ← Real.exp_add]; ring_nf
  have hb : ∀ y ∈ Ioi x, |V y| ≤ (e / M * G y ^ 2 + M / e * Real.exp (-(4 * Y) * y)) / 2 +
      4 * T x * M * Real.exp (-(2 * Y) * y) := fun y hy => by
    refine (h y).trans (add_le_add ?_ ?_)
    · have e4 : Real.exp (-(4 * Y) * y) = Real.exp (-(2 * Y) * y) ^ 2 := by
        rw [← Real.exp_natCast_mul]; ring_nf
      rw [e4]
      set p := Real.exp (-(2 * Y) * y)
      have : 0 ≤ (e * G y - M * p) ^ 2 / (e * M) := by positivity
      have h2 : (e * G y - M * p) ^ 2 / (e * M) =
          e / M * G y ^ 2 + M / e * p ^ 2 - 2 * (p * G y) := by field_simp; ring
      linarith
    · have h1 := Tm y (le_of_lt hy)
      have h2 : Real.exp (T y) ≤ 3 := (Real.exp_le_exp.2 (h1.trans hT)).trans
        (by have := Real.exp_one_lt_d9; linarith)
      have h3 : T y * (1 + T y * Real.exp (T y)) ≤ T x * (1 + 1 * 3) := by
        have := T0 y; have := T0 x
        gcongr
        exact h1.trans hT
      calc _ ≤ M * Real.exp (-(2 * Y) * y) * (T x * (1 + 1 * 3)) := by gcongr
        _ = _ := by ring
  have j1 : IntegrableOn (fun y => (e / M * G y ^ 2 + M / e * Real.exp (-(4 * Y) * y)) / 2)
      (Ioi x) := ((hG.integrableOn.const_mul _).add (i2.const_mul _)).div_const 2
  have key : T x ≤ (e / M * (2 * M ^ 2) + M / e * (e * e / (4 * Y))) / 2 +
      4 * T x * M * (e / (2 * Y)) := by
    refine (setIntegral_mono_on hV.abs.integrableOn (j1.add (i1.const_mul (4 * T x * M)))
      measurableSet_Ioi hb).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add j1 (i1.const_mul _), integral_const_mul, v1, integral_div,
      integral_add (hG.integrableOn.const_mul _) (i2.const_mul _), integral_const_mul,
      integral_const_mul, v2, ee]
    gcongr
    exact (setIntegral_le_integral hG (Eventually.of_forall fun y => sq_nonneg _)).trans hGM
  have k1 : e / M * (2 * M ^ 2) = 2 * (M * e) := by field_simp
  have k2 : M / e * (e * e / (4 * Y)) ≤ M * e / 4 := by
    rw [show M / e * (e * e / (4 * Y)) = M * e / (4 * Y) by field_simp]
    gcongr; linarith
  have k3 : 4 * T x * M * (e / (2 * Y)) ≤ 2 * T x * (M * e) := by
    rw [show 4 * T x * M * (e / (2 * Y)) = 2 * T x * (M * e) / Y by field_simp; ring]
    exact div_le_self (by have := T0 x; positivity) hY
  rw [k1] at key
  have := T0 x
  show T x ≤ _
  nlinarith

theorem tail_core (hY : 1 ≤ Y) (hM : 0 < M) (hV : Integrable V) (hc : Continuous V)
    (hG : Integrable fun x => G x ^ 2) (hGM : ∫ x, G x ^ 2 ≤ 2 * M ^ 2)
    (h : ∀ x, |V x| ≤ Real.exp (-(2 * Y) * x) * G x + M * Real.exp (-(2 * Y) * x) *
      ((∫ y in Ioi x, |V y|) * (1 + (∫ y in Ioi x, |V y|) * Real.exp (∫ y in Ioi x, |V y|))))
    {X : ℝ} (hX : M * Real.exp (-(2 * Y) * X) ≤ 1 / 8) :
    IntegrableOn (fun x => V x ^ 2 * Real.exp (4 * Y * x)) (Ioi X) ∧
      ∫ x in Ioi X, V x ^ 2 * Real.exp (4 * Y * x) ≤ 5 * M ^ 2 := by
  set T : ℝ → ℝ := fun x => ∫ y in Ioi x, |V y| with hTd
  have T0 : ∀ x, 0 ≤ T x := fun x => integral_nonneg fun y => abs_nonneg _
  have Tm : ∀ x y, x ≤ y → T y ≤ T x := fun x y hy =>
    tail_anti (fun _ => abs_nonneg _) hV.abs hy
  have sm : ∀ x, X ≤ x → M * Real.exp (-(2 * Y) * x) ≤ 1 / 8 := fun x hx => by
    refine le_trans ?_ hX
    gcongr M * Real.exp ?_
    nlinarith
  have step : ∀ x, X ≤ x → T x ≤ 1 → T x ≤ 2 * (M * Real.exp (-(2 * Y) * x)) := fun x hx hT =>
    tail_core_step hY hM hV hG hGM h (sm x hx) hT
  have Tc : Continuous T := (isPrim_tail (𝕜 := ℝ) hV.abs).continuous
  have Tl : Tendsto T atTop (𝓝 0) := tendsto_tail (𝕜 := ℝ) hV.abs
  have T1 : ∀ x, X ≤ x → T x ≤ 1 := fun x hx => by
    refine (Tm X x hx).trans ?_
    by_contra hcon
    push Not at hcon
    obtain ⟨y, hy, hyX⟩ := ((Tl.eventually_lt_const one_pos).and (eventually_ge_atTop X)).exists
    obtain ⟨z, hz, ez⟩ := intermediate_value_Icc' hyX Tc.continuousOn ⟨hy.le, hcon.le⟩
    have := step z hz.1 ez.le
    have := sm z hz.1
    linarith
  obtain ⟨i2, v2⟩ := integral_exp_neg_Ioi (a := 4 * Y) (by linarith) X
  have hb : ∀ x ∈ Ioi X, V x ^ 2 * Real.exp (4 * Y * x) ≤
      2 * G x ^ 2 + 128 * M ^ 4 * Real.exp (-(4 * Y) * x) := fun x hx => by
    have hx' : X ≤ x := le_of_lt hx
    set p := Real.exp (-(2 * Y) * x)
    have p0 : 0 < p := Real.exp_pos _
    have e4 : Real.exp (-(4 * Y) * x) = p ^ 2 := by
      simp only [p]; rw [← Real.exp_natCast_mul]; ring_nf
    have e5 : p ^ 2 * Real.exp (4 * Y * x) = 1 := by
      rw [← e4, ← Real.exp_add]; ring_nf; simp
    have h1 := T1 x hx'
    have h2 := step x hx' h1
    have h3 : Real.exp (T x) ≤ 3 := (Real.exp_le_exp.2 h1).trans
      (by have := Real.exp_one_lt_d9; linarith)
    have h4 : |V x| ≤ p * (G x + 8 * M ^ 2 * p) := by
      refine (h x).trans ?_
      have : T x * (1 + T x * Real.exp (T x)) ≤ 2 * (M * p) * (1 + 1 * 3) := by
        have := T0 x; gcongr
      calc _ ≤ p * G x + M * p * (2 * (M * p) * (1 + 1 * 3)) := by gcongr
        _ = _ := by ring
    have h5 : V x ^ 2 ≤ (p * (G x + 8 * M ^ 2 * p)) ^ 2 := by
      rw [← sq_abs]; gcongr
    calc _ ≤ (p * (G x + 8 * M ^ 2 * p)) ^ 2 * Real.exp (4 * Y * x) := by gcongr
      _ = (G x + 8 * M ^ 2 * p) ^ 2 * (p ^ 2 * Real.exp (4 * Y * x)) := by ring
      _ ≤ _ := by rw [e5, e4]; nlinarith [sq_nonneg (G x - 8 * M ^ 2 * p)]
  have i3 : IntegrableOn (fun x => 2 * G x ^ 2 + 128 * M ^ 4 * Real.exp (-(4 * Y) * x)) (Ioi X) :=
    (hG.integrableOn.const_mul 2).add (i2.const_mul _)
  have i4 : IntegrableOn (fun x => V x ^ 2 * Real.exp (4 * Y * x)) (Ioi X) := by
    refine i3.mono' (by fun_prop) ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun x hx => ?_))
    rw [Real.norm_of_nonneg (by positivity)]
    exact hb x hx
  refine ⟨i4, (setIntegral_mono_on i4 i3 measurableSet_Ioi hb).trans ?_⟩
  rw [integral_add (hG.integrableOn.const_mul 2) (i2.const_mul _), integral_const_mul,
    integral_const_mul, v2]
  have h1 : ∫ x in Ioi X, G x ^ 2 ≤ 2 * M ^ 2 :=
    (setIntegral_le_integral hG (Eventually.of_forall fun y => sq_nonneg _)).trans hGM
  set p := Real.exp (-(2 * Y) * X)
  have p0 : 0 < p := Real.exp_pos _
  have e4 : Real.exp (-(4 * Y) * X) = p ^ 2 := by
    simp only [p]; rw [← Real.exp_natCast_mul]; ring_nf
  have h2 : 128 * M ^ 4 * (Real.exp (-(4 * Y) * X) / (4 * Y)) ≤ M ^ 2 := by
    rw [e4]
    calc 128 * M ^ 4 * (p ^ 2 / (4 * Y)) = 32 * M ^ 2 * (M * p) ^ 2 / Y := by field_simp; ring
      _ ≤ 32 * M ^ 2 * (M * p) ^ 2 := div_le_self (by positivity) hY
      _ ≤ 32 * M ^ 2 * (1 / 8) ^ 2 := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg M]
  linarith

end core

variable {V : ℝ → ℝ} {K : Finset ℝ}

/-- `J(k, x) = ∫_x^∞ V a₊` in the upper half-plane. -/
theorem norm_jostJ_upper (hV : EM V) {k : ℂ} (hk : 1 ≤ ‖k‖) (hk' : 0 ≤ k.im) (x : ℝ) :
    ‖jostJ (cpx V) k x‖ ≤ (∫ y in Ioi x, |V y|) *
      (1 + (∫ y in Ioi x, |V y|) * Real.exp (∫ y in Ioi x, |V y|)) := by
  have eT : ∀ x, wtail (cpx V) 0 x = ∫ y in Ioi x, |V y| := fun x => by
    simp [wtail, tail, cpx]
  have hk0 : k ≠ 0 := fun h => by rw [h, norm_zero] at hk; linarith
  have h1 : ‖k‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk
  have T0 : ∀ x, 0 ≤ ∫ y in Ioi x, |V y| := fun x => integral_nonneg fun y => abs_nonneg _
  refine (norm_jostJ_le hV.ofReal (A := (∫ y in Ioi x, |V y|) *
    Real.exp (∫ y in Ioi x, |V y|)) fun y hy => ?_).trans (by rw [eT])
  refine (norm_jostA_sub_one_le hV.ofReal (K := ‖k‖⁻¹) (c := 0) (fun s hs =>
    norm_kap_le_inv hk0 le_rfl (by linarith) hs) y).trans ?_
  have h2 : ∫ y in Ioi y, |V y| ≤ ∫ y in Ioi x, |V y| :=
    tail_anti (fun _ => abs_nonneg _) hV.integrable.abs hy.le
  have := T0 x; have := T0 y
  rw [eT]
  calc _ ≤ 1 * 1 * (∫ y in Ioi x, |V y|) * Real.exp (1 * ∫ y in Ioi x, |V y|) := by
        gcongr
        simp
    _ = _ := by ring_nf

/-- The estimate of the tail for scattering data. -/
theorem tail_estimate (hV : EM V) (hc : Continuous V)
    (h : ScatData (wJ (cpx V)) (bJ (cpx V)) K) (hb : StripDecay (bJ (cpx V))) {Y M : ℝ}
    (hY1 : 1 ≤ Y) (hK : ∀ κ ∈ K, κ < Y) (hM : 0 < M)
    (hS : ∫ u, ‖ln Y u * (bJ (cpx V) (ln Y u) / wJ (cpx V) (ln Y u))‖ ^ 2 ≤ M ^ 2) {X : ℝ}
    (hX : M * Real.exp (-(2 * Y) * X) ≤ 1 / 8) :
    IntegrableOn (fun x => V x ^ 2 * Real.exp (4 * Y * x)) (Ioi X) ∧
      ∫ x in Ioi X, V x ^ 2 * Real.exp (4 * Y * x) ≤ 5 * M ^ 2 := by
  have hY : 0 < Y := by linarith
  have hpi := Real.pi_pos
  set r : ℝ → ℂ := fun u => bJ (cpx V) (ln Y u) / wJ (cpx V) (ln Y u) with hr
  obtain ⟨S, hS'⟩ := h.exists_lineBound hb hY hK
  have rc : Continuous r := by
    have h1 := (h.psiB hb hY hK hS').cont
    have e : r = fun u => (2 * Real.pi / I : ℂ) * mrc (wJ (cpx V)) (bJ (cpx V)) 0 (ln Y u) := by
      ext u
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
      simp only [r, mrc, ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
      field_simp [I_ne_zero]
    rw [e]; exact continuous_const.mul h1
  have S0 : 0 ≤ S := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hS' 0)) (by positivity)
  have n1 : ∀ u, 1 ≤ ‖ln Y u‖ := fun u => by
    have := abs_im_le_norm (ln Y u); rw [ln_im, abs_of_pos hY] at this; linarith
  have rb : ∀ u, ‖r u‖ * (1 + ‖ln Y u‖) ^ 2 ≤ S * (1 + u ^ 2)⁻¹ := fun u => by
    have h1 : 1 + u ^ 2 ≤ (1 + ‖ln Y u‖) ^ 2 := by
      have := abs_le_norm_ln Y u; nlinarith [sq_abs u, abs_nonneg u]
    calc _ ≤ S * ((1 + ‖ln Y u‖) ^ 4)⁻¹ * (1 + ‖ln Y u‖) ^ 2 := by gcongr; exact hS' u
      _ = S * ((1 + ‖ln Y u‖) ^ 2)⁻¹ := by field_simp
      _ ≤ _ := by gcongr
  have ri : Integrable r := (integrable_inv_one_add_sq.const_mul S).mono'
    rc.aestronglyMeasurable (Eventually.of_forall fun u => le_trans
      (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (by linarith [n1 u]))) (rb u))
  set g : ℝ → ℂ := fun u => -(2 * I / Real.pi) * (ln Y u * r u) with hg
  have gc : Continuous g := continuous_const.mul ((continuous_ln Y).mul rc)
  have gb : ∀ u, ‖ln Y u * r u‖ ≤ S * (1 + u ^ 2)⁻¹ := fun u => by
    refine le_trans ?_ (rb u)
    rw [norm_mul, mul_comm]
    gcongr
    calc ‖ln Y u‖ ≤ (1 + ‖ln Y u‖) ^ 1 := by linarith
      _ ≤ _ := pow_le_pow_right₀ (by linarith [n1 u]) (by norm_num)
  have ki : Integrable fun u => ln Y u * r u := (integrable_inv_one_add_sq.const_mul S).mono'
    ((continuous_ln Y).mul rc).aestronglyMeasurable (Eventually.of_forall gb)
  have k2 : MemLp (fun u => ln Y u * r u) 2 :=
    (memLp_two_iff_integrable_sq_norm ki.1).2 <|
      (integrable_inv_one_add_sq.const_mul (S ^ 2)).mono' (ki.1.norm.pow 2)
        (Eventually.of_forall fun u => by
          have h1 : (1 + u ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg u])
          have h2 : 0 ≤ (1 + u ^ 2)⁻¹ := by positivity
          rw [Real.norm_of_nonneg (by positivity)]
          calc _ ≤ (S * (1 + u ^ 2)⁻¹) ^ 2 := by gcongr; exact gb u
            _ = S ^ 2 * ((1 + u ^ 2)⁻¹ * (1 + u ^ 2)⁻¹) := by ring
            _ ≤ S ^ 2 * ((1 + u ^ 2)⁻¹ * 1) := by gcongr
            _ = _ := by ring)
  have g1 : Integrable g := ki.const_mul _
  have g2 : MemLp g 2 := k2.const_mul _
  have nc : ‖-(2 * I / Real.pi : ℂ)‖ = 2 / Real.pi := by
    rw [norm_neg, norm_div, norm_mul, norm_I, norm_real, Real.norm_of_nonneg hpi.le]; simp
  have hGM : ∫ x, ‖ft2 g x‖ ^ 2 ≤ 2 * M ^ 2 := by
    rw [integral_ft2_sq g1 g2]
    simp only [hg, norm_mul (-(2 * I / Real.pi : ℂ)), nc, mul_pow]
    rw [integral_const_mul]
    calc _ ≤ Real.pi * ((2 / Real.pi) ^ 2 * M ^ 2) := by gcongr
      _ = 4 / Real.pi * M ^ 2 := by field_simp; norm_num
      _ ≤ 2 * M ^ 2 := by
        gcongr; rw [div_le_iff₀ hpi]; linarith [Real.pi_gt_three]
  have hr1 : ∫ u, ‖r u‖ ≤ Real.pi * M := by
    have h1 : ∀ u, ‖r u‖ ≤ (M⁻¹ * ‖ln Y u * r u‖ ^ 2 + M * (1 + u ^ 2)⁻¹) / 2 := fun u => by
      have h2 : 1 + u ^ 2 ≤ ‖ln Y u‖ ^ 2 := by
        rw [← normSq_eq_norm_sq, normSq_apply, ln_re, ln_im]; nlinarith
      have h3 : (‖ln Y u‖ ^ 2)⁻¹ ≤ (1 + u ^ 2)⁻¹ := by gcongr
      have h4 : 0 < ‖ln Y u‖ := by linarith [n1 u]
      have h5 : 0 ≤ (‖ln Y u * r u‖ - M * ‖ln Y u‖⁻¹) ^ 2 / M := by positivity
      have h6 : (‖ln Y u * r u‖ - M * ‖ln Y u‖⁻¹) ^ 2 / M =
          M⁻¹ * ‖ln Y u * r u‖ ^ 2 + M * (‖ln Y u‖ ^ 2)⁻¹ - 2 * ‖r u‖ := by
        rw [norm_mul]; field_simp; ring
      have h7 : M * (‖ln Y u‖ ^ 2)⁻¹ ≤ M * (1 + u ^ 2)⁻¹ := by gcongr
      linarith
    have i1 : Integrable fun u => M⁻¹ * ‖ln Y u * r u‖ ^ 2 :=
      (k2.integrable_norm_pow (by norm_num)).const_mul _
    have i2 : Integrable fun u : ℝ => M * (1 + u ^ 2)⁻¹ := integrable_inv_one_add_sq.const_mul _
    refine (integral_mono ri.norm ((i1.add i2).div_const 2) h1).trans ?_
    simp only [Pi.add_apply]
    rw [integral_div, integral_add i1 i2, integral_const_mul, integral_const_mul,
      integral_univ_inv_one_add_sq]
    have h2 : M⁻¹ * ∫ u, ‖ln Y u * r u‖ ^ 2 ≤ M⁻¹ * M ^ 2 := by gcongr
    have h3 : M⁻¹ * M ^ 2 = M := by field_simp
    nlinarith [Real.pi_gt_three]
  refine tail_core hY1 hM hV.integrable hc (G := fun x => ‖ft2 g x‖) (integrable_ft2_sq g1 g2)
    hGM (fun x => ?_) hX
  set e := Real.exp (-(2 * Y) * x)
  have e0 : 0 < e := Real.exp_pos _
  have ex : ∀ u : ℝ, cexp (2 * I * ln Y u * x) = e * cexp (2 * I * u * x) := fun u => by
    simp only [e]
    rw [ofReal_exp, ← Complex.exp_add]
    congr 1; simp only [ln]; push_cast; linear_combination (2 * Y * x : ℂ) * I_sq
  set J : ℝ → ℂ := fun u => jostJ (cpx V) (ln Y u) x with hJ
  set T := (∫ y in Ioi x, |V y|) *
    (1 + (∫ y in Ioi x, |V y|) * Real.exp (∫ y in Ioi x, |V y|))
  have Jb : ∀ u, ‖J u‖ ≤ T := fun u => norm_jostJ_upper hV (n1 u) (by rw [ln_im]; exact hY.le) x
  have T0 : 0 ≤ T := (norm_nonneg _).trans (Jb 0)
  have Jc : Continuous J :=
    (differentiable_jostJ hV.ofReal x).continuous.comp (continuous_ln Y)
  set p : ℝ → ℂ := fun u => -(e / Real.pi : ℂ) * (r u * cexp (2 * I * u * x) * J u) with hp
  have pb : ∀ u, ‖p u‖ ≤ e / Real.pi * T * ‖r u‖ := fun u => by
    have h1 : ‖cexp (2 * I * u * x)‖ = 1 := by
      rw [show 2 * I * (u : ℂ) * x = ((2 * u * x : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I]
    have h2 : ‖-(e / Real.pi : ℂ)‖ = e / Real.pi := by
      rw [norm_neg, ← ofReal_div, norm_real, Real.norm_of_nonneg (by positivity)]
    simp only [p]
    rw [norm_mul, norm_mul, norm_mul, h1, h2]
    calc _ ≤ e / Real.pi * (‖r u‖ * 1 * T) := by gcongr; exact Jb u
      _ = _ := by ring
  have pi1 : Integrable p := (ri.norm.const_mul _).mono' (by fun_prop) (Eventually.of_forall pb)
  have gi : Integrable fun u => g u * cexp (2 * I * u * x) := by
    refine g1.norm.mono' (by fun_prop) (Eventually.of_forall fun u => ?_)
    rw [show 2 * I * (u : ℂ) * x = ((2 * u * x : ℝ) : ℂ) * I by push_cast; ring, norm_mul,
      norm_exp_ofReal_mul_I, mul_one]
  have key : (V x : ℂ) = e * ft2 g x - ∫ u, p u := by
    rw [marchenko_formula hV hc h hb hY1 hK x, ft2, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (gi.const_mul _) pi1]
    congr 1; ext u
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    rw [mrc, ex]
    simp only [g, p, r, J]
    field_simp
    linear_combination (bJ (cpx V) (ln Y u) / wJ (cpx V) (ln Y u) *
      (2 * I * ln Y u - jostJ (cpx V) (ln Y u) x)) * I_sq
  have h1 : ‖(V x : ℂ)‖ ≤ e * ‖ft2 g x‖ + ∫ u, ‖p u‖ := by
    rw [key]
    refine (norm_sub_le _ _).trans (add_le_add ?_ (norm_integral_le_integral_norm _))
    rw [norm_mul, norm_real, Real.norm_of_nonneg e0.le]
  rw [norm_real, Real.norm_eq_abs] at h1
  refine h1.trans (add_le_add le_rfl ?_)
  calc ∫ u, ‖p u‖ ≤ e / Real.pi * T * ∫ u, ‖r u‖ := by
        rw [← integral_const_mul]
        exact integral_mono pi1.norm (ri.norm.const_mul _) pb
    _ ≤ e / Real.pi * T * (Real.pi * M) := by gcongr
    _ = _ := by field_simp


end RapidDecay
