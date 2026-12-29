module

public import RapidDecay.ChangePair
public import RapidDecay.SobolevCrit

/-!
# Theorem 11.1: finite changes and Sobolev smoothness

Put `H(x) = |w(x)|² - 4x² = |2xB(x)|²`. For two potentials whose resonance sets differ by finitely
many points, `H' = ϱ H + 4x²(ϱ - 1)` and `4x²(ϱ - 1) = -2 τ₄ x⁻² + O(x⁻⁴)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Complex Set Topology
open scoped ComplexConjugate

namespace RapidDecay

variable {V W : ℝ → ℝ} {A B : Multiset ℂ} {𝒞 : (ℝ → ℝ) → Prop} {ε : ℝ}

theorem IsClass.memLp (h𝒞 : IsClass 𝒞) (h : 𝒞 V) : MemLp V 2 := by
  obtain ⟨δ, -, h1⟩ := h𝒞.decay
  exact (h1 V h).1

theorem IsChange.symm (h : IsChange V W A B) : IsChange W V B A := fun z => (h z).symm

theorem powerDiff_symm (A B : Multiset ℂ) (n : ℕ) : powerDiff B A n = -powerDiff A B n := by
  rw [powerDiff, powerDiff]; ring

/-- `A` and `B` are symmetric. -/
theorem IsChange.symmFin (h : IsChange V W A B) (hV : EM V) (hW : EM W) (hAB : Disjoint A B) :
    SymmFin A := by
  have key : ∀ z, A.count (-conj z) = A.count z := fun z => by
    have h1 := h z
    have h2 := h (-conj z)
    have d : ∀ z, A.count z = 0 ∨ B.count z = 0 := fun z => by
      by_contra! h3
      exact Multiset.disjoint_left.1 hAB (Multiset.count_ne_zero.1 h3.1)
        (Multiset.count_ne_zero.1 h3.2)
    rw [res_symm hV z, res_symm hW z] at h2
    rcases d z with h3 | h3 <;> rcases d (-conj z) with h4 | h4 <;> omega
  have hinj : Function.Injective fun z : ℂ => -conj z := fun a b h =>
    (starRingEnd ℂ).injective (neg_injective h)
  rw [SymmFin]
  ext z
  have h1 := Multiset.count_map_eq_count' (fun z : ℂ => -conj z) A hinj (-conj z)
  simp only [map_neg, conj_conj, neg_neg] at h1
  rw [h1, key]

theorem symm_power_im (sA : SymmFin A) (n : ℕ) : ((A.map (· ^ (2 * n))).sum).im = 0 := by
  rw [← conj_eq_iff_im, map_multiset_sum, Multiset.map_map]
  conv_rhs => rw [← sA, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun a _ => ?_
  simp [pow_mul]

theorem powerDiff_im (sA : SymmFin A) (sB : SymmFin B) (n : ℕ) :
    (powerDiff A B (2 * n)).im = 0 := by
  rw [powerDiff, sub_im, symm_power_im sA, symm_power_im sB, sub_zero]

/-- The function `H` of a potential on the real line. -/
theorem wU_sub_real (hV : EM V) (x : ℝ) :
    wU V x - 4 * (x : ℂ) ^ 2 = (‖bJ (cpx V) x‖ ^ 2 : ℝ) := by
  have h1 := norm_wU_sub hV x
  have h2 := four_sq_le_norm_wU hV x
  rw [show wU V x - 4 * (x : ℂ) ^ 2 = ((‖wJ (cpx V) x‖ ^ 2 - 4 * x ^ 2 : ℝ) : ℂ) by
    rw [wU_real]; push_cast; ring] at h1 ⊢
  rw [norm_real, Real.norm_of_nonneg (by linarith [four_sq_le_norm_wJ hV x])] at h1
  rw [h1]

/-- The formula for the change of `H`. -/
theorem H_change (h𝒞 : IsClass 𝒞) (hV : 𝒞 V) (hW : 𝒞 W) (hA : 0 ∉ A) (hB : 0 ∉ B)
    (h : IsChange V W A B) (k : ℂ) (hk : k ≠ 0) :
    ((wU W k - 4 * k ^ 2) + 4 * k ^ 2) * (sqPoly A).eval ((k ^ 2)⁻¹) =
      ((wU V k - 4 * k ^ 2) + 4 * k ^ 2) * (sqPoly B).eval ((k ^ 2)⁻¹) := by
  rw [sub_add_cancel, sub_add_cancel]
  exact quotient_even (quotient_formula (h𝒞.em hV) (h𝒞.em hW) (h𝒞.order hV) (h𝒞.order hW)
    hA hB h).2 hk

/-- Transfer of the Sobolev norm. -/
theorem sobolev_transfer (h𝒞 : IsClass 𝒞) (hV : 𝒞 V) (hW : 𝒞 W) (hA : 0 ∉ A) (hB : 0 ∉ B)
    (h : IsChange V W A B) {n : ℕ} (hd : Polynomial.X ^ (n + 1) ∣ sqPoly B - sqPoly A) (h0 : 0 ≤ ε)
    (h1 : ε ≤ 1) (hn : ε < n - 1 / 2) (s : InSobolev ε V) : InSobolev ε W := by
  have eV := h𝒞.em hV
  have eW := h𝒞.em hW
  rw [inSobolev_iff eV (h𝒞.memLp hV) h0 h1] at s
  rw [inSobolev_iff eW (h𝒞.memLp hW) h0 h1]
  obtain ⟨X, M, hX, hM, hfar⟩ := far_bound (H := fun k => wU V k - 4 * k ^ 2)
    (H' := fun k => wU W k - 4 * k ^ 2) hd (H_change h𝒞 hV hW hA hB h)
  have cW : Continuous fun x : ℝ => ‖bJ (cpx W) x‖ ^ 2 := by
    obtain ⟨K, -, s⟩ := exists_scatData eW
    have := s.db.continuous
    fun_prop
  obtain ⟨N, hN⟩ := (isCompact_Icc (a := -X) (b := X)).exists_bound_of_continuousOn cW.continuousOn
  have N0 : 0 ≤ N := (norm_nonneg _).trans (hN 0 ⟨by linarith, by linarith⟩)
  set D : ℝ := 2 ^ n * M + N * (1 + X ^ 2) ^ n with hDef
  have hD : 0 ≤ D := by positivity
  have key : ∀ x : ℝ, ‖bJ (cpx W) x‖ ^ 2 ≤ 4 * ‖bJ (cpx V) x‖ ^ 2 + D * ((1 + x ^ 2) ^ n)⁻¹ := by
    intro x
    have p0 : 0 < 1 + x ^ 2 := by positivity
    rcases le_total X |x| with hx | hx
    · have h2 := hfar x (by rwa [norm_real, Real.norm_eq_abs])
      simp only [norm_wU_sub eV, norm_wU_sub eW, norm_real, Real.norm_eq_abs, sq_abs] at h2
      refine h2.trans (add_le_add le_rfl ?_)
      have x1 : 1 ≤ x ^ 2 := by
        rw [← sq_abs]; exact one_le_pow₀ (hX.trans hx)
      have e : M * x ^ 2 * ((x ^ 2)⁻¹) ^ (n + 1) = M * ((x ^ 2) ^ n)⁻¹ := by
        rw [pow_succ, inv_pow]
        field_simp
        ring
      rw [e]
      calc M * ((x ^ 2) ^ n)⁻¹ ≤ M * (2 ^ n * ((1 + x ^ 2) ^ n)⁻¹) := by
            refine mul_le_mul_of_nonneg_left ?_ hM
            rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity),
              one_mul, ← mul_pow]
            exact pow_le_pow_left₀ p0.le (by linarith) n
        _ = 2 ^ n * M * ((1 + x ^ 2) ^ n)⁻¹ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_right (by positivity : 0 ≤ N * (1 + X ^ 2) ^ n)) (by positivity)
    · have h2 := hN x (abs_le.1 hx)
      rw [Real.norm_of_nonneg (by positivity)] at h2
      have h3 : N ≤ D * ((1 + x ^ 2) ^ n)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), hDef]
        have : (1 + x ^ 2) ^ n ≤ (1 + X ^ 2) ^ n := by
          refine pow_le_pow_left₀ p0.le ?_ n
          have := pow_le_pow_left₀ (abs_nonneg x) hx 2
          rw [sq_abs] at this
          linarith
        have h4 := mul_le_mul_of_nonneg_left this N0
        have : 0 ≤ 2 ^ n * M := by positivity
        linarith
      have : 0 ≤ ‖bJ (cpx V) x‖ ^ 2 := by positivity
      linarith
  have i2 : Integrable fun x : ℝ => D * (1 + x ^ 2) ^ (ε - n) := by
    have := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 2 * (n - ε))
      (by rw [Module.finrank_self]; push_cast; linarith)
    refine (this.const_mul D).congr (.of_forall fun x => ?_)
    simp only [Real.norm_eq_abs, sq_abs]
    congr 2; ring
  refine ((s.const_mul 4).add i2).mono' (((Continuous.rpow_const (by fun_prop) fun x =>
    .inl (by positivity : (1 : ℝ) + x ^ 2 ≠ 0)).mul cW).aestronglyMeasurable) (.of_forall fun x => ?_)
  have p0 : 0 < 1 + x ^ 2 := by positivity
  rw [Real.norm_of_nonneg (by positivity), Pi.add_apply, Real.rpow_sub p0, Real.rpow_natCast]
  have := mul_le_mul_of_nonneg_left (key x) (by positivity : 0 ≤ (1 + x ^ 2) ^ ε)
  refine this.trans_eq ?_
  rw [div_eq_mul_inv]; ring

/-- `(1 + x²)^{1/2} x⁻²` is not integrable at infinity. -/
theorem not_integrable_half {f : ℝ → ℝ} {c R : ℝ} (hc : 0 < c) (hf : ∀ x, R ≤ x → c / x ^ 2 ≤ f x) :
    ¬ Integrable fun x : ℝ => (1 + x ^ 2) ^ (1 / 2 : ℝ) * f x := fun h => by
  have h1 : IntegrableOn (fun x : ℝ => c * x⁻¹) (Ioi (max R 1)) := by
    refine Integrable.mono' (h.integrableOn (s := Ioi (max R 1)))
      (measurable_inv.const_mul c).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun x hx => ?_)
    have x1 : 1 < x := (le_max_right _ _).trans_lt hx
    have x0 : 0 < x := by linarith
    have hR : R ≤ x := (le_max_left _ _).trans (le_of_lt hx)
    rw [Real.norm_of_nonneg (by positivity)]
    have h2 : x ≤ (1 + x ^ 2) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le (by linarith)
    calc c * x⁻¹ = x * (c / x ^ 2) := by field_simp
      _ ≤ _ := mul_le_mul h2 (hf x hR) (by positivity) (by positivity)
  have h2 := h1.const_mul c⁻¹
  refine not_integrableOn_Ioi_inv (a := max R 1) (h2.congr (.of_forall fun x => ?_))
  simp only
  rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

theorem coeff_two_sub (h : powerDiff A B 2 = 0) :
    2 * (sqPoly B - sqPoly A).coeff 2 = -powerDiff A B 4 := by
  rw [Polynomial.coeff_sub, mul_sub, sqPoly_coeff_two, sqPoly_coeff_two]
  rw [powerDiff] at h ⊢
  linear_combination ((B.map (· ^ 2)).sum + (A.map (· ^ 2)).sum) * h

/-- **Theorem 11.1 (1)**, the first assertion. -/
theorem not_sobolev (h𝒞 : IsClass 𝒞) (hV : 𝒞 V) (hW : 𝒞 W) (hA : 0 ∉ A) (hB : 0 ∉ B)
    (h : IsChange V W A B) (h4 : (powerDiff A B 4).re < 0) : ¬ InSobolev (1 / 2) W := by
  have eV := h𝒞.em hV
  have eW := h𝒞.em hW
  have h2 := (rigid' eV eW (h𝒞.order hV) (h𝒞.order hW) hA hB h).2.1
  rw [inSobolev_iff eW (h𝒞.memLp hW) (by norm_num) (by norm_num)]
  obtain ⟨P, hP⟩ := sq_dvd h2
  have hP0 : 0 < (P.eval 0).re := by
    have h5 := coeff_two_sub h2
    rw [hP, show (2 : ℕ) = 0 + 2 by rfl, Polynomial.coeff_X_pow_mul,
      Polynomial.coeff_zero_eq_eval_zero] at h5
    have h6 := congrArg Complex.re h5
    rw [neg_re] at h6
    simp only [mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero] at h6
    linarith
  have hs : Tendsto (fun x : ℝ => (((x : ℂ) ^ 2)⁻¹)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have : Tendsto (fun u : ℝ => (u ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
    exact this.congr fun u => by simp
  have t1 : Tendsto (fun x : ℝ => (P.eval (((x : ℂ) ^ 2)⁻¹)).re) atTop (𝓝 (P.eval 0).re) :=
    (continuous_re.tendsto _).comp ((P.continuous.tendsto 0).comp hs)
  have t2 : Tendsto (fun x : ℝ => ((sqPoly B).eval (((x : ℂ) ^ 2)⁻¹)).re) atTop (𝓝 1) := by
    have := (continuous_re.tendsto _).comp (((sqPoly B).continuous.tendsto 0).comp hs)
    rwa [← Polynomial.coeff_zero_eq_eval_zero, sqPoly_coeff_zero, one_re] at this
  obtain ⟨X, hX, hnear⟩ := sqPoly_near A
  have ev : ∀ᶠ x : ℝ in atTop, (P.eval 0).re / x ^ 2 ≤ ‖bJ (cpx W) x‖ ^ 2 := by
    filter_upwards [t1.eventually (lt_mem_nhds (half_lt_self hP0)),
      t2.eventually (lt_mem_nhds one_pos), eventually_ge_atTop X] with x h5 h6 h7
    have x1 : 1 ≤ x := hX.trans h7
    have x0 : (x : ℂ) ≠ 0 := by exact_mod_cast (by linarith : x ≠ 0)
    have h8 := H_change h𝒞 hV hW hA hB h x x0
    have h9 := (hnear x (by rwa [norm_real, Real.norm_of_nonneg (by linarith)])).2
    rw [wU_sub_real eV, wU_sub_real eW] at h8
    have h10 := congrArg (Polynomial.eval (((x : ℂ) ^ 2)⁻¹)) hP
    rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at h10
    have h11 : ((‖bJ (cpx W) x‖ ^ 2 : ℝ) : ℂ) * (sqPoly A).eval (((x : ℂ) ^ 2)⁻¹) =
        ((‖bJ (cpx V) x‖ ^ 2 : ℝ) : ℂ) * (sqPoly B).eval (((x : ℂ) ^ 2)⁻¹) +
          ((4 / x ^ 2 : ℝ) : ℂ) * P.eval (((x : ℂ) ^ 2)⁻¹) := by
      have e : (4 * (x : ℂ) ^ 2) * ((((x : ℂ) ^ 2)⁻¹) ^ 2) = ((4 / x ^ 2 : ℝ) : ℂ) := by
        push_cast; field_simp
      rw [← e]
      linear_combination h8 + 4 * (x : ℂ) ^ 2 * h10
    have h12 := congrArg Complex.re h11
    rw [add_re, re_ofReal_mul, re_ofReal_mul, re_ofReal_mul] at h12
    have h13 : ((sqPoly A).eval (((x : ℂ) ^ 2)⁻¹)).re ≤ 2 := (re_le_norm _).trans h9
    have h14 := mul_le_mul_of_nonneg_left h13 (by positivity : 0 ≤ ‖bJ (cpx W) x‖ ^ 2)
    have h15 : 0 ≤ ‖bJ (cpx V) x‖ ^ 2 * ((sqPoly B).eval (((x : ℂ) ^ 2)⁻¹)).re :=
      mul_nonneg (by positivity) h6.le
    have h16 := mul_le_mul_of_nonneg_left h5.le (by positivity : 0 ≤ 4 / x ^ 2)
    have h17 : 4 / x ^ 2 * ((P.eval 0).re / 2) = 2 * ((P.eval 0).re / x ^ 2) := by ring
    linarith
  obtain ⟨R, hR⟩ := eventually_atTop.1 ev
  exact not_integrable_half hP0 hR

theorem InSobolev.mono {ε' : ℝ} (h : InSobolev ε V) (hV : EM V) (h0 : 0 ≤ ε') (hε : ε' ≤ ε)
    (h1 : ε ≤ 1) : InSobolev ε' V := by
  have h2 := h.1
  rw [inSobolev_iff hV h2 (h0.trans hε) h1] at h
  rw [inSobolev_iff hV h2 h0 (hε.trans h1)]
  obtain ⟨K, -, s⟩ := exists_scatData hV
  have c := s.db.continuous
  refine h.mono' (((Continuous.rpow_const (by fun_prop) fun x =>
    .inl (by positivity : (1 : ℝ) + x ^ 2 ≠ 0)).mul (by fun_prop)).aestronglyMeasurable)
    (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg x]) hε) (by positivity)

/-- **Theorem 11.1 (1), (2).** -/
theorem sobolev_change' (h𝒞 : IsClass 𝒞) (hV : 𝒞 V) (hW : 𝒞 W) (hAB : Disjoint A B) (hB : 0 ∉ B)
    (h : IsChange V W A B) :
    (powerDiff A B 4).im = 0 ∧
    ((powerDiff A B 4).re < 0 → ¬ InSobolev (1 / 2) W) ∧
    (0 < (powerDiff A B 4).re → ¬ InSobolev (1 / 2) V) ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → InSobolev ε V → InSobolev ε W := by
  have hA := h.zero_notMem hB
  have h2 := (rigid' (h𝒞.em hV) (h𝒞.em hW) (h𝒞.order hV) (h𝒞.order hW) hA hB h).2.1
  refine ⟨powerDiff_im (h.symmFin (h𝒞.em hV) (h𝒞.em hW) hAB)
    (h.symm.symmFin (h𝒞.em hW) (h𝒞.em hV) hAB.symm) 2, not_sobolev h𝒞 hV hW hA hB h, fun h4 => ?_,
    fun ε h0 h1 s => sobolev_transfer h𝒞 hV hW hA hB h (n := 1) (sq_dvd h2) h0.le (by linarith)
      (by norm_num; linarith) s⟩
  exact not_sobolev h𝒞 hW hV hB hA h.symm (by rw [powerDiff_symm, neg_re]; linarith)

/-- Inside `H^{1/2}(ℝ)` the sums of the fourth powers coincide. -/
theorem powerDiff_four (h𝒞 : IsClass 𝒞) (hV : 𝒞 V) (hW : 𝒞 W) (hAB : Disjoint A B) (hB : 0 ∉ B)
    (h : IsChange V W A B) (sV : InSobolev (1 / 2) V) (sW : InSobolev (1 / 2) W) :
    powerDiff A B 4 = 0 := by
  obtain ⟨h1, h2, h3, -⟩ := sobolev_change' h𝒞 hV hW hAB hB h
  refine Complex.ext ?_ h1
  rcases lt_trichotomy (powerDiff A B 4).re 0 with h4 | h4 | h4
  · exact absurd sW (h2 h4)
  · exact h4
  · exact absurd sV (h3 h4)

/-- **Theorem 11.1 (1)**, the conclusion. -/
theorem no_pair_change' (h𝒞 : IsClass 𝒞) (hV : 𝒞 V) (hW : 𝒞 W) (sV : InSobolev (1 / 2) V)
    (sW : InSobolev (1 / 2) W) (cA : A.card = 2) (cB : B.card = 2) (hA : ∀ a ∈ A, a.im < 0)
    (hB : ∀ b ∈ B, b.im < 0) (hAB : Disjoint A B) : ¬ IsChange V W A B := fun h => by
  have hB0 : 0 ∉ B := fun h => lt_irrefl _ (hB 0 h)
  have h4 := powerDiff_four h𝒞 hV hW hAB hB0 h sV sW
  have h2 := (rigid' (h𝒞.em hV) (h𝒞.em hW) (h𝒞.order hV) (h𝒞.order hW)
    (h.zero_notMem hB0) hB0 h).2.1
  obtain ⟨p, q, rfl⟩ := Multiset.card_eq_two.1 cA
  obtain ⟨r, s, rfl⟩ := Multiset.card_eq_two.1 cB
  have ne : ∀ t ∈ ({r, s} : Multiset ℂ), p ^ 2 ≠ t ^ 2 := fun t hr e => by
    have hp := hA p (by simp)
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 e with h5 | h5
    · exact Multiset.disjoint_left.1 hAB (by simp : p ∈ _) (h5 ▸ hr)
    · have := hB t hr
      rw [h5, neg_im] at hp
      linarith
  simp only [powerDiff, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton] at h2 h4
  have h5 : (p ^ 2 - r ^ 2) * (p ^ 2 - s ^ 2) = 0 := by
    linear_combination (-p ^ 2 + (r ^ 2 + s ^ 2 + p ^ 2 + q ^ 2) / 2) * h2 - h4 / 2
  rcases mul_eq_zero.1 h5 with h6 | h6
  · exact ne r (by simp) (sub_eq_zero.1 h6)
  · exact ne s (by simp) (sub_eq_zero.1 h6)

/-- **Theorem 11.1 (3)**, with eigenvalues. -/
theorem sobolev_change_gap (h𝒞 : IsClass 𝒞) (hε : 1 / 2 ≤ ε) (hε' : ε ≤ 1) (hV : 𝒞 V)
    (sV : InSobolev ε V) (hA : ∀ z, A.count z ≤ res V z) (hB : ∀ b ∈ B, b.im ≠ 0) (sA : SymmFin A)
    (sB : SymmFin B) (hAB : Disjoint A B) :
    (∃ W : ℝ → ℝ, 𝒞 W ∧ InSobolev ε W ∧ IsChange V W A B) ↔
      ChangeCondition V A B ∧ ChangeGap V A B ∧ powerDiff A B 4 = 0 := by
  have hB0 : 0 ∉ B := fun h => hB 0 h rfl
  have h1 := change_iff_gap h𝒞 hV hA hB sA sB
  constructor
  · rintro ⟨W, hW, sW, h⟩
    obtain ⟨h2, h3⟩ := h1.1 ⟨W, hW, h⟩
    exact ⟨h2, h3, powerDiff_four h𝒞 hV hW hAB hB0 h (sV.mono (h𝒞.em hV) (by norm_num) hε hε')
      (sW.mono (h𝒞.em hW) (by norm_num) hε hε')⟩
  · rintro ⟨h2, h3, h4⟩
    obtain ⟨W, hW, h⟩ := h1.2 ⟨h2, h3⟩
    refine ⟨W, hW, sobolev_transfer h𝒞 hV hW (h.zero_notMem hB0) hB0 h (n := 2) ?_ (by linarith)
      hε' (by norm_num; linarith) sV, h⟩
    refine Polynomial.X_pow_dvd_iff.2 fun j hj => ?_
    have h5 := Polynomial.X_pow_dvd_iff.1 (sq_dvd h2.2.1)
    interval_cases j
    · exact h5 0 (by norm_num)
    · exact h5 1 (by norm_num)
    · have := coeff_two_sub h2.2.1
      rw [h4, neg_zero] at this
      exact (mul_eq_zero.1 this).resolve_left two_ne_zero

/-- **Theorem 11.1 (3).** -/
theorem sobolev_change_iff' (h𝒞 : IsClass 𝒞) (hε : 1 / 2 ≤ ε) (hε' : ε ≤ 1) (hV : 𝒞 V)
    (sV : InSobolev ε V) (eV : NoEigenvalues V) (hA : ∀ z, A.count z ≤ res V z)
    (hB : ∀ b ∈ B, b.im < 0) (sA : SymmFin A) (sB : SymmFin B) (hAB : Disjoint A B) :
    (∃ W : ℝ → ℝ, 𝒞 W ∧ InSobolev ε W ∧ IsChange V W A B) ↔
      ChangeCondition V A B ∧ powerDiff A B 4 = 0 := by
  rw [sobolev_change_gap h𝒞 hε hε' hV sV hA (fun b hb => (hB b hb).ne) sA sB hAB]
  have := changeGap_of_noEigen (h𝒞.em hV) eV hA hB
  tauto

end RapidDecay
