module

public import RapidDecay.TailL2
public import RapidDecay.TraceData
public import RapidDecay.WeightSum
public import RapidDecay.Support

/-!
# Uniform decay of potentials with square integrable data

If `∫ |b(u+iy)|² du ≤ exp(C (1+|y|)^{ρ_δ})` for all `y`, the potential satisfies
`∫ V² e^{c|x|^{1+δ}} ≤ A` with `c`, `A` depending only on `C`, `δ` and the eigenvalues.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

variable {K : Finset ℝ} {g : ℂ → ℂ} {V : ℝ → ℝ}

theorem wJ_refl (q : ℝ → ℂ) (k : ℂ) : wJ (refl q) k = wJ q k := by
  have : refl (refl q) = q := by ext; simp [refl]
  simp only [wJ, wr, fM, fM', this, neg_zero]
  ring

/-- The Blaschke factor is bounded below on high lines. -/
theorem blaschke_lower (hK : ∀ κ ∈ K, 0 < κ) {k : ℂ} (hY : ∀ κ ∈ K, 2 * κ ≤ k.im) :
    (1 / 3 : ℝ) ^ K.card ≤ ‖numK K k / denK K k‖ := by
  rw [numK, denK, ← Finset.prod_div_distrib, norm_prod, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun κ hκ => ?_
  have h0 := hK κ hκ
  have h1 := hY κ hκ
  have h2 := norm_pos_iff.2 (add_ne_of_im (k := k) (s := κ) (by linarith))
  rw [norm_div, le_div_iff₀ h2]
  have : ‖k + κ * I‖ ≤ 3 * ‖k - κ * I‖ := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [mul_pow, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    simp; nlinarith [sq_nonneg k.re]
  linarith

theorem ratio_l2 {w b : ℂ → ℂ} (h : ScatData w b K) (hR : OuterRep w K g) {Y : ℝ} (hY : 0 < Y)
    (hK : ∀ κ ∈ K, 2 * κ ≤ Y) (u : ℝ) :
    ‖ln Y u * (b (ln Y u) / w (ln Y u))‖ ≤ 3 ^ K.card * ‖b (ln Y u)‖ := by
  have hk : 0 ≤ (ln Y u).im := by rw [ln_im]; exact hY.le
  have h1 := outer_lower h hR hk
  have h2 := blaschke_lower (k := ln Y u) h.pos (by rwa [ln_im])
  obtain ⟨δ, C, hδ, -, -, -, hw⟩ := hR
  have h3 : ‖w (ln Y u)‖ = ‖numK K (ln Y u) / denK K (ln Y u)‖ *
      ‖W1 (ln Y u) * cexp (g (ln Y u))‖ := by rw [hw _ (by linarith), norm_mul]
  have h0 : 0 < ‖ln Y u‖ := norm_pos_iff.2 fun h => by
    have := congrArg im h; rw [ln_im, zero_im] at this; linarith
  have h4 : (1 / 3 : ℝ) ^ K.card * (2 * ‖ln Y u‖) ≤ ‖w (ln Y u)‖ := by rw [h3]; gcongr
  have h5 : 0 < ‖w (ln Y u)‖ := lt_of_lt_of_le (by positivity) h4
  rw [norm_mul, norm_div, mul_div_assoc', div_le_iff₀ h5]
  have h6 : (3 : ℝ) ^ K.card * (1 / 3 : ℝ) ^ K.card = 1 := by rw [← mul_pow]; norm_num
  calc ‖ln Y u‖ * ‖b (ln Y u)‖ = 3 ^ K.card * ‖b (ln Y u)‖ * ((1 / 3 : ℝ) ^ K.card * ‖ln Y u‖) := by
        linear_combination (-(‖ln Y u‖ * ‖b (ln Y u)‖)) * h6
    _ ≤ _ := by gcongr; nlinarith [mul_pos (pow_pos (by norm_num : (0 : ℝ) < 1 / 3) K.card) h0]

/-- The estimate of the right tail with the constant in exponential form. -/
theorem right_tail {ρ C : ℝ} (hρ : 0 < ρ) (hC : 1 ≤ C) (K : Finset ℝ) :
    ∃ C' Y₀ : ℝ, 1 ≤ C' ∧ ∀ (V : ℝ → ℝ) (g : ℂ → ℂ), EM V → Continuous V →
      ScatData (wJ (cpx V)) (bJ (cpx V)) K → OuterRep (wJ (cpx V)) K g → StripDecay (bJ (cpx V)) →
      (∀ y : ℝ, Integrable (fun u => ‖bJ (cpx V) (ln y u)‖ ^ 2) ∧
        ∫ u, ‖bJ (cpx V) (ln y u)‖ ^ 2 ≤ Real.exp (C * (1 + |y|) ^ ρ)) →
      ∀ Y X : ℝ, Y₀ ≤ Y → 1 ≤ Y → Real.exp (C' * Y ^ ρ) * Real.exp (-(2 * Y) * X) ≤ 1 / 8 →
        IntegrableOn (fun x => V x ^ 2 * Real.exp (4 * Y * x)) (Ioi X) ∧
          ∫ x in Ioi X, V x ^ 2 * Real.exp (4 * Y * x) ≤ 5 * Real.exp (C' * Y ^ ρ) ^ 2 := by
  refine ⟨2 * K.card + C * 2 ^ ρ, 2 * topY K, ?_, fun V g hV hc h hR hb hL Y X hY hY1 hX => ?_⟩
  · have : (1 : ℝ) ≤ 2 ^ ρ := Real.one_le_rpow (by norm_num) hρ.le
    have h2 : (0 : ℝ) ≤ K.card := Nat.cast_nonneg _
    nlinarith
  have hY0 : 0 < Y := by linarith
  have hKY : ∀ κ ∈ K, 2 * κ ≤ Y := fun κ hκ => by linarith [lt_topY hκ]
  obtain ⟨i, v⟩ := hL Y
  refine tail_estimate hV hc h hb hY1 (fun κ hκ => by linarith [hKY κ hκ, h.pos κ hκ])
    (Real.exp_pos _) ?_ hX
  have hYr : 1 ≤ Y ^ ρ := Real.one_le_rpow hY1 hρ.le
  calc _ ≤ ∫ u, (3 ^ K.card) ^ 2 * ‖bJ (cpx V) (ln Y u)‖ ^ 2 := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun u => by positivity)
          (i.const_mul _) (Eventually.of_forall fun u => ?_)
        simp only
        rw [← mul_pow]
        gcongr
        exact ratio_l2 h hR hY0 hKY u
    _ = (3 ^ K.card) ^ 2 * ∫ u, ‖bJ (cpx V) (ln Y u)‖ ^ 2 := integral_const_mul _ _
    _ ≤ Real.exp (2 * K.card) ^ 2 * Real.exp (C * (2 ^ ρ * Y ^ ρ)) := by
        gcongr
        · rw [Real.exp_mul, ← Real.rpow_natCast]
          refine Real.rpow_le_rpow (by norm_num) ?_ (Nat.cast_nonneg _)
          have := Real.exp_one_gt_d9
          have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          rw [h2]; nlinarith
        · refine v.trans (Real.exp_le_exp.2 ?_)
          rw [← Real.mul_rpow (by norm_num) hY0.le]
          gcongr
          rw [abs_of_pos hY0]; linarith
    _ ≤ _ := by
        rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h2 : (0 : ℝ) ≤ K.card := Nat.cast_nonneg _
        have h3 : 0 ≤ C * (2 ^ ρ * Y ^ ρ) := by positivity
        push_cast
        nlinarith

/-- The uniform weighted bound. -/
theorem uniform_decay {δ C : ℝ} (hδ : 0 < δ) (hC : 1 ≤ C) (K : Finset ℝ) :
    ∃ c A : ℝ, 0 < c ∧ ∀ (V : ℝ → ℝ) (g : ℂ → ℂ) (B : ℝ), EM V → Continuous V →
      Tendsto V atBot (𝓝 0) → (∀ x, |V x| ≤ B) →
      ScatData (wJ (cpx V)) (bJ (cpx V)) K → OuterRep (wJ (cpx V)) K g → StripDecay (bJ (cpx V)) →
      (∀ y : ℝ, Integrable (fun u => ‖bJ (cpx V) (ln y u)‖ ^ 2) ∧
        ∫ u, ‖bJ (cpx V) (ln y u)‖ ^ 2 ≤ Real.exp (C * (1 + |y|) ^ rho δ)) →
      Integrable (fun x => V x ^ 2 * Real.exp (c * |x| ^ (1 + δ))) ∧
        ∫ x, V x ^ 2 * Real.exp (c * |x| ^ (1 + δ)) ≤ A := by
  have hρ : 0 < rho δ := by unfold rho; positivity
  obtain ⟨C', Y₀, hC', hT⟩ := right_tail hρ hC K
  obtain ⟨c, A, N, hc, hW⟩ := weight_of_tails hδ hC' Y₀
  set T := Real.exp (C * (1 + |(0 : ℝ)|) ^ rho δ) / Real.pi + 8 * ∑ κ ∈ K, κ ^ 3
  refine ⟨c, Real.exp (c * (N : ℝ) ^ (1 + δ)) * T + A + A, hc,
    fun V g B hV hVc h0 hB h hR hb hL => ?_⟩
  obtain ⟨i1, v1⟩ := hW V hVc (hT V g hV hVc h hR hb hL)
  have hV' : EM fun x => V (-x) := hV.neg_arg
  have er : cpx (fun x => V (-x)) = refl (cpx V) := rfl
  have ew : wJ (cpx fun x => V (-x)) = wJ (cpx V) := by rw [er]; exact funext (wJ_refl _)
  have eb : bJ (cpx fun x => V (-x)) = fun k => bJ (cpx V) (-k) := by
    rw [er]; exact funext (bJ_refl _)
  obtain ⟨i2, v2⟩ := hW (fun x => V (-x)) (hVc.comp continuous_neg)
    (hT (fun x => V (-x)) g hV' (hVc.comp continuous_neg) (by rw [ew, eb]; exact h.refl)
      (by rw [ew]; exact hR) (by rw [eb]; exact hb.refl) (by
        intro y
        rw [eb]
        obtain ⟨i, v⟩ := hL (-y)
        have e : ∀ u, ‖bJ (cpx V) (-ln y u)‖ ^ 2 = ‖bJ (cpx V) (ln (-y) (-u))‖ ^ 2 := fun u => by
          rw [ln_neg, neg_neg]
        simp only [e]
        exact ⟨i.comp_neg, by
          rw [integral_neg_eq_self (fun u => ‖bJ (cpx V) (ln (-y) u)‖ ^ 2)]
          rwa [abs_neg] at v⟩))
  obtain ⟨j, t⟩ := trace_data hV hVc h0 hB h hR (by simpa only [ln_zero] using (hL 0).1)
  have hT0 := (hL 0).2
  simp only [ln_zero] at hT0
  have tT : ∫ x, V x ^ 2 ≤ T := t.trans
    (add_le_add (div_le_div_of_nonneg_right hT0 Real.pi_pos.le) le_rfl)
  set F : ℝ → ℝ := fun x => V x ^ 2 * Real.exp (c * |x| ^ (1 + δ))
  have F0 : ∀ x, 0 ≤ F x := fun x => by positivity
  have i2' : IntegrableOn F (Iio (-(N : ℝ))) ∧ ∫ x in Iio (-(N : ℝ)), F x ≤ A := by
    have e : (fun x => V (-x) ^ 2 * Real.exp (c * |x| ^ (1 + δ))) = fun x => F (-x) := by
      ext x; simp only [F, abs_neg]
    rw [e] at i2 v2
    constructor
    · have := i2.comp_neg
      simpa using this
    · rw [integral_comp_neg_Ioi, integral_Iic_eq_integral_Iio] at v2; exact v2
  have i3 : IntegrableOn F (Icc (-(N : ℝ)) N) ∧ ∫ x in Icc (-(N : ℝ)) N, F x ≤
      Real.exp (c * (N : ℝ) ^ (1 + δ)) * T := by
    have hFc : Continuous F := by
      simp only [F]
      exact (hVc.pow 2).mul (Real.continuous_exp.comp (continuous_const.mul
        (continuous_abs.rpow_const fun _ => Or.inr (by linarith))))
    refine ⟨hFc.integrableOn_Icc, ?_⟩
    calc _ ≤ ∫ x in Icc (-(N : ℝ)) N, Real.exp (c * (N : ℝ) ^ (1 + δ)) * V x ^ 2 := by
          refine setIntegral_mono_on hFc.integrableOn_Icc (j.integrableOn.const_mul _)
            measurableSet_Icc fun x hx => ?_
          simp only [F]; rw [mul_comm]
          gcongr
          exact abs_le.2 hx
      _ = Real.exp (c * (N : ℝ) ^ (1 + δ)) * ∫ x in Icc (-(N : ℝ)) N, V x ^ 2 :=
          integral_const_mul _ _
      _ ≤ _ := by
          gcongr
          exact (setIntegral_le_integral j (Eventually.of_forall fun x => sq_nonneg _)).trans tT
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have u1 : Icc (-(N : ℝ)) N ∪ Ioi (N : ℝ) = Ici (-(N : ℝ)) := Icc_union_Ioi_eq_Ici (by linarith)
  have d1 : Disjoint (Icc (-(N : ℝ)) N) (Ioi (N : ℝ)) :=
    disjoint_left.2 fun x hx hx' => absurd hx.2 (not_le.2 hx')
  have i4 : IntegrableOn F (Ici (-(N : ℝ))) := by rw [← u1]; exact i3.1.union i1
  have v4 : ∫ x in Ici (-(N : ℝ)), F x ≤ Real.exp (c * (N : ℝ) ^ (1 + δ)) * T + A := by
    rw [← u1, setIntegral_union d1 measurableSet_Ioi i3.1 i1]
    exact add_le_add i3.2 v1
  have hF : Integrable F := by
    rw [← integrableOn_univ, ← Iio_union_Ici (a := -(N : ℝ))]; exact i2'.1.union i4
  refine ⟨hF, ?_⟩
  rw [← integral_add_compl (s := Ici (-(N : ℝ))) measurableSet_Ici hF, compl_Ici]
  exact add_le_add v4 i2'.2

end RapidDecay
