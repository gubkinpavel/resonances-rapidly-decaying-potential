module

public import RapidDecay.Translate
public import RapidDecay.TypeSplit
public import RapidDecay.AxisAsymp
public import RapidDecay.FullCompact

/-!
# The support of the potential and the type of `w(k) w(-k)`

If `V = 0` outside an interval of length `L`, then `|w(k) w(-k)| ≤ C (1 + |k|)² e^{2L |Im k|}`.
Conversely, let `∑ log (1 + y² / |λ|²) = 2 κ y + o(y)`; then `V` vanishes outside an interval of
length `κ + ε` for every `ε > 0`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set
open scoped ComplexConjugate

namespace RapidDecay

variable {V : ℝ → ℝ} {L : ℝ}

theorem CompactClass.shift (hV : CompactClass V) (a : ℝ) : CompactClass fun x => V (x + a) := by
  have hp := measurePreserving_add_right (volume : Measure ℝ) a
  refine ⟨hV.1.comp_measurePreserving hp, ?_⟩
  obtain ⟨R, hR⟩ := hV.2
  refine ⟨R + |a|, ?_⟩
  filter_upwards [hp.quasiMeasurePreserving.ae hR] with x hx h1
  refine hx ?_
  have := abs_sub_abs_le_abs_sub x (-a)
  rw [abs_neg, sub_neg_eq_add] at this
  linarith

/-- The bound for a potential supported in `[0, L]`. -/
theorem bJ_mul_bound (hV : CompactClass V) (hL : 0 ≤ L)
    (hs : ∀ᵐ x : ℝ, x ∉ Icc 0 L → V x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℂ, 1 ≤ ‖k‖ → 0 ≤ k.im →
      ‖bJ (cpx V) k * bJ (cpx V) (-k)‖ ≤ C * Real.exp (2 * L * k.im) := by
  have hE := hV.em
  have hq := hE.ofReal
  set J := ∫ y, ‖cpx V y‖
  have hJ : 0 ≤ J := integral_nonneg fun _ => norm_nonneg _
  have hc := (cst_bounds (cpx V)).1
  have hi : Integrable fun y => ‖cpx V y‖ := hq.integrable.norm
  have w1 : ∀ s : ℝ, 0 ≤ s → wtail (cpx V) s 0 ≤ J * Real.exp (s * L) := fun s hs0 => by
    calc _ ≤ ∫ y, ‖cpx V y‖ * Real.exp (s * L) := by
          refine (setIntegral_mono_on_ae (hq.mul_exp s).integrableOn (hi.mul_const _).integrableOn
            measurableSet_Ioi ?_).trans (setIntegral_le_integral (hi.mul_const _)
              (Eventually.of_forall fun y => by positivity))
          filter_upwards [hs] with y hy _
          by_cases h : y ∈ Icc 0 L
          · gcongr; exact h.2
          · simp [cpx, hy h]
      _ = _ := by rw [integral_mul_const]
  have hrefl : Integrable fun y => ‖refl (cpx V) y‖ := (em_refl hq).integrable.norm
  have w2 : ∀ s : ℝ, wtail (refl (cpx V)) s 0 = 0 := fun s => by
    have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae hs
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [h1] with y hy hy0
    have hy0' : 0 < y := hy0
    have : V (-y) = 0 := hy fun h => by linarith [h.1]
    simp [refl, cpx, this]
  set D := 12 * cst (cpx V) ^ 3
  have hD : 0 ≤ D := by positivity
  refine ⟨D * (1 + J) * (D * (1 + J)), by positivity, fun k hk hk0 => ?_⟩
  have s1 : sig (-k) = 2 * k.im := by
    rw [sig, neg_im, max_eq_right (by linarith)]; ring
  have s2 : sig k = 0 := sig_eq_zero hk0
  have e1 : 1 ≤ Real.exp (2 * L * k.im) := Real.one_le_exp (by positivity)
  have b1 := norm_bJ_le hq hk (m := J * Real.exp (2 * L * k.im)) (m' := 0)
    ((w1 _ (sig_nonneg _)).trans (le_of_eq (by rw [s1]; ring_nf))) (w2 _).le
  have b2 := norm_bJ_le hq (k := -k) (by rwa [norm_neg]) (m := J) (m' := 0)
    (by rw [neg_neg, s2]; simpa using w1 0 le_rfl) (w2 _).le
  rw [norm_mul]
  calc _ ≤ D * ((1 + J * Real.exp (2 * L * k.im)) * (1 + 0)) * (D * ((1 + J) * (1 + 0))) := by
        gcongr
    _ ≤ D * ((1 + J) * Real.exp (2 * L * k.im)) * (D * (1 + J)) := by
        rw [add_zero, mul_one, mul_one]; gcongr; nlinarith
    _ = _ := by ring

/-- **The type of `w(k) w(-k)` is at most twice the length of the support.** -/
theorem wU_bound_of_support (hV : CompactClass V) (hL : 0 ≤ L) {a : ℝ}
    (hs : ∀ᵐ x : ℝ, x ∉ Icc a (a + L) → V x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℂ, 1 ≤ ‖k‖ →
      ‖wU V k‖ ≤ C * ‖k‖ ^ 2 * Real.exp (2 * L * |k.im|) := by
  set W : ℝ → ℝ := fun x => V (x + a)
  have hW : CompactClass W := hV.shift a
  have hsW : ∀ᵐ x : ℝ, x ∉ Icc 0 L → W x = 0 := by
    filter_upwards [(measurePreserving_add_right (volume : Measure ℝ) a).quasiMeasurePreserving.ae
      hs] with x hx h1
    exact hx fun h2 => h1 ⟨by linarith [h2.1], by linarith [h2.2]⟩
  obtain ⟨C, hC, hb⟩ := bJ_mul_bound hW hL hsW
  have e : ∀ k, wU V k = 4 * k ^ 2 + bJ (cpx W) k * bJ (cpx W) (-k) := fun k => by
    have h1 : ∀ k, wJ (cpx W) k = wJ (cpx V) k := wJ_shf hV.em.ofReal a
    rw [wU, ← h1, ← h1]
    linear_combination wJ_unit hW.em.ofReal k
  have key : ∀ k : ℂ, 1 ≤ ‖k‖ → 0 ≤ k.im →
      ‖wU V k‖ ≤ (4 + C) * ‖k‖ ^ 2 * Real.exp (2 * L * |k.im|) := fun k hk hk0 => by
    rw [e, abs_of_nonneg hk0]
    refine (norm_add_le _ _).trans ((add_le_add_right (hb k hk hk0) _).trans ?_)
    rw [norm_mul, norm_pow, norm_ofNat]
    have e1 : 1 ≤ Real.exp (2 * L * k.im) := Real.one_le_exp (by positivity)
    have h2 : 1 ≤ ‖k‖ ^ 2 := one_le_pow₀ hk
    calc _ ≤ 4 * ‖k‖ ^ 2 * Real.exp (2 * L * k.im) + C * ‖k‖ ^ 2 * Real.exp (2 * L * k.im) := by
          exact add_le_add (le_mul_of_one_le_right (by positivity) e1)
            (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC h2) (Real.exp_pos _).le)
      _ = _ := by ring
  refine ⟨4 + C, by positivity, fun k hk => ?_⟩
  rcases le_total 0 k.im with h | h
  · exact key k hk h
  · have := key (-k) (by rwa [norm_neg]) (by simpa using h)
    simpa [wU_neg] using this

theorem norm_calU_zero {S : ℂ → ℕ} {m : ℕ} {Q : Polynomial ℝ} (hQ : Q.natDegree ≤ 0) (k : ℂ) :
    ‖calU S 0 m Q k‖ = 4 * Real.exp (Q.eval 0) * ‖k‖ ^ (2 * m) * ‖genProd 2 0 S k‖ := by
  have h1 : Polynomial.aeval (k ^ 2) Q = ((Q.eval 0 : ℝ) : ℂ) := by
    rw [Polynomial.eq_C_of_natDegree_le_zero hQ, Polynomial.aeval_C]
    simp [Polynomial.coeff_zero_eq_eval_zero]
  rw [calU_eq, h1, norm_mul, norm_mul, norm_mul, Complex.norm_exp, norm_pow, ofReal_re, norm_ofNat]
  ring

theorem norm_prod_le_logSum {S : ℂ → ℕ} (hD : DiscGrowth S 1) (h0 : S 0 = 0) {k : ℂ} (hk : k ≠ 0) :
    ‖genProd 2 0 S k‖ ≤ Real.exp (logSum S ‖k‖) := by
  obtain ⟨c, hc, hcount⟩ := hD.linear h0
  have hG : GenSum 2 0 S := hD.genSum zero_le_one (by norm_num)
  refine norm_tprod_le_exp (hG.multipliable k) (fun z => ?_)
    (summable_logSum hc hcount (norm_pos_iff.2 hk))
  rw [genFac_two_zero, norm_pow, Real.exp_natCast_mul, Real.exp_log (by positivity)]
  gcongr
  refine (norm_sub_le _ _).trans (le_of_eq ?_)
  rw [norm_one, norm_pow, norm_div]

theorem sq_le_exp {ε : ℝ} (hε : 0 < ε) : ∃ D : ℝ, 0 ≤ D ∧ ∀ r : ℝ, 0 ≤ r →
    (1 + r) ^ 2 ≤ D * Real.exp (ε * r) := by
  set δ := min 1 (ε / 2)
  have hδ : 0 < δ := by positivity
  refine ⟨(δ ^ 2)⁻¹, by positivity, fun r hr => ?_⟩
  have h1 : δ * (1 + r) ≤ Real.exp (ε / 2 * r) := by
    have h2 : δ ≤ 1 := min_le_left _ _
    have h3 : δ * r ≤ ε / 2 * r := by gcongr; exact min_le_right _ _
    linarith [Real.add_one_le_exp (ε / 2 * r)]
  have h2 : (δ * (1 + r)) ^ 2 ≤ Real.exp (ε * r) := by
    calc _ ≤ Real.exp (ε / 2 * r) ^ 2 := by gcongr
      _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith [h2, mul_pow δ (1 + r) 2]

/-- The growth of `b(k) b(-k)`. -/
theorem CompactClass.bJ_growth (hV : CompactClass V) {κ : ℝ}
    (hκ : ∀ ε : ℝ, 0 < ε → ∀ᶠ y : ℝ in atTop, |logSum (res V) y - 2 * κ * y| ≤ ε * y)
    (hκ0 : 0 ≤ κ) {ε : ℝ} (hε : 0 < ε) : ∃ B : ℝ, 0 ≤ B ∧ ∀ k,
      ‖bJ (cpx V) k * bJ (cpx V) (-k)‖ ≤ B * Real.exp ((2 * κ + 2 * ε) * ‖k‖) := by
  have hE := hV.em
  obtain ⟨Q, hQ, hU, hD, -, -⟩ := hV.direct
  obtain ⟨D, hD0, hD1⟩ := sq_le_exp hε
  obtain ⟨Y, hY⟩ := eventually_atTop.1 (hκ ε hε)
  set Y' := max Y 1
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) Y').exists_bound_of_continuousOn
    ((differentiable_bJ hE.ofReal).mul ((differentiable_bJ hE.ofReal).comp
      differentiable_neg)).continuous.continuousOn
  set c := 4 * Real.exp (Q.eval 0) + 4
  refine ⟨|M| + c * D, by positivity, fun k => ?_⟩
  have hA : 0 ≤ (2 * κ + 2 * ε) * ‖k‖ := by positivity
  rcases le_or_gt ‖k‖ Y' with hk | hk
  · calc _ ≤ |M| * 1 := by rw [mul_one]; exact (hM k (by simpa using hk)).trans (le_abs_self M)
      _ ≤ |M| * Real.exp ((2 * κ + 2 * ε) * ‖k‖) := by gcongr; exact Real.one_le_exp hA
      _ ≤ _ := by gcongr; linarith [show 0 ≤ c * D by positivity]
  · have hk1 : 1 < ‖k‖ := (le_max_right _ _).trans_lt hk
    have hk0 : k ≠ 0 := norm_pos_iff.1 (by linarith)
    have e : bJ (cpx V) k * bJ (cpx V) (-k) = wU V k - 4 * k ^ 2 := by
      rw [← wJ_unit hE.ofReal k, wU]; ring
    have h1 : logSum (res V) ‖k‖ ≤ (2 * κ + ε) * ‖k‖ := by
      have := (abs_le.1 (hY ‖k‖ ((le_max_left _ _).trans hk.le))).2
      linarith
    have h2 : ‖wU V k‖ ≤ 4 * Real.exp (Q.eval 0) * (1 + ‖k‖) ^ 2 *
        Real.exp ((2 * κ + ε) * ‖k‖) := by
      rw [hU, norm_calU_zero hQ]
      gcongr
      · calc ‖k‖ ^ (2 * ordZero V) ≤ (1 + ‖k‖) ^ (2 * ordZero V) := by gcongr; linarith
          _ ≤ _ := pow_le_pow_right₀ (by linarith) (by have := ordZero_le_one hE; omega)
      · exact (norm_prod_le_logSum hD (res_zero V) hk0).trans (Real.exp_le_exp.2 h1)
    have h3 : 1 ≤ Real.exp ((2 * κ + ε) * ‖k‖) := Real.one_le_exp (by positivity)
    rw [e]
    calc _ ≤ ‖wU V k‖ + ‖4 * k ^ 2‖ := norm_sub_le _ _
      _ ≤ 4 * Real.exp (Q.eval 0) * (1 + ‖k‖) ^ 2 * Real.exp ((2 * κ + ε) * ‖k‖) +
          4 * (1 + ‖k‖) ^ 2 * Real.exp ((2 * κ + ε) * ‖k‖) := by
          refine add_le_add h2 ?_
          rw [norm_mul, norm_pow, norm_ofNat]
          calc _ ≤ 4 * (1 + ‖k‖) ^ 2 * 1 := by rw [mul_one]; gcongr; linarith
            _ ≤ _ := by gcongr
      _ = c * (1 + ‖k‖) ^ 2 * Real.exp ((2 * κ + ε) * ‖k‖) := by ring
      _ ≤ c * (D * Real.exp (ε * ‖k‖)) * Real.exp ((2 * κ + ε) * ‖k‖) := by
          gcongr; exact hD1 _ (norm_nonneg _)
      _ = c * D * Real.exp ((2 * κ + 2 * ε) * ‖k‖) := by
          rw [mul_assoc, mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ _ := by gcongr; linarith [abs_nonneg M]

theorem hullLength_le {a : ℝ} (hL : 0 ≤ L) (h : ∀ᵐ x : ℝ, x ∉ Icc a (a + L) → V x = 0) :
    hullLength V ≤ L := csInf_le ⟨0, fun _ hx => hx.1⟩ ⟨hL, a, h⟩

/-- **The length of the support is at most the type of the canonical product.** -/
theorem CompactClass.hull_le (hV : CompactClass V) {κ : ℝ}
    (hκ : ∀ ε : ℝ, 0 < ε → ∀ᶠ y : ℝ in atTop, |logSum (res V) y - 2 * κ * y| ≤ ε * y)
    (hκ0 : 0 ≤ κ) : hullLength V ≤ κ := by
  have hE := hV.em
  have hq := hE.ofReal
  have db := differentiable_bJ hq
  have hW : EM fun x => V (-x) := EM.neg_arg hE
  have hr : refl (cpx V) = cpx fun x => V (-x) := by ext; simp [refl, cpx]
  -- the support from the bounds of `b`
  have fin : ∀ X X' C : ℝ, 0 ≤ X + X' → (∀ k : ℂ, 0 ≤ k.im →
      ‖bJ (cpx V) k‖ ≤ C * Real.exp (2 * X * k.im) ∧
      ‖bJ (cpx V) (-k)‖ ≤ C * Real.exp (2 * X' * k.im)) → hullLength V ≤ X + X' :=
    fun X X' C hX hb => by
      have a1 := ae_zero_right hE (X := X) (C := C) fun k hk => (hb k hk).1
      have a2 := ae_zero_right hW (X := X') (C := C) fun k hk => by
        rw [← hr, bJ_refl]; exact (hb k hk).2
      have a3 : ∀ᵐ x : ℝ, X' < -x → V x = 0 := by
        have := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae a2
        simpa using this
      refine hullLength_le (a := -X') hX ?_
      filter_upwards [a1, a3] with x x1 x2 hx
      rcases lt_or_ge X x with h | h
      · exact x1 h
      · refine x2 ?_
        by_contra h3
        exact hx ⟨by linarith, by linarith⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  by_cases h0 : ∀ z, analyticOrderAt (bJ (cpx V)) z ≠ ⊤
  · obtain ⟨B, hB, hb⟩ := hV.bJ_growth hκ hκ0 hε
    obtain ⟨M, hM⟩ := bJ_bounded hE
    have hs : SqType (bJ (cpx V)) :=
      { dF := db
        ord := h0
        symm := bJ_conj V
        type := expType_iff_expGrowth.1 ⟨B, _, hb⟩
        bdd := ⟨M * M, fun u => by
          rw [norm_mul]
          have := hM (-u)
          push_cast at this
          exact mul_le_mul (hM u) this (norm_nonneg _) ((norm_nonneg _).trans (hM u))⟩ }
    obtain ⟨B', A', -, -, hb'⟩ := expType_of_compact hE hV.2
    obtain ⟨κ', C, h1⟩ := hs.split (expType_iff_expGrowth.1 ⟨B', A', hb'⟩) (by positivity) hB hb
    have h2 := fin ((κ + ε - κ') / 2) ((κ + ε + κ') / 2) C (by linarith) fun k hk => by
      obtain ⟨h3, h4⟩ := h1 k hk
      exact ⟨h3.trans (le_of_eq (by ring_nf)), h4.trans (le_of_eq (by ring_nf))⟩
    linarith
  · push Not at h0
    obtain ⟨z, hz⟩ := h0
    have h1 : AnalyticOnNhd ℂ (bJ (cpx V)) univ := db.differentiableOn.analyticOnNhd isOpen_univ
    have h2 := h1.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ z)
      (analyticOrderAt_eq_top.1 hz)
    have := fin 0 0 0 (by simp) fun k _ => by rw [h2 (mem_univ k), h2 (mem_univ (-k))]; simp
    linarith

end RapidDecay
