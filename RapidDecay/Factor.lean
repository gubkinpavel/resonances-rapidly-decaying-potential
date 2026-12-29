module

public import RapidDecay.Split

/-!
# Factorization

Let `G`, `M` be entire and even, `G > 0` and `G > M` on `ℝ`, with `G → 1` and
`(G - M)(1+k²)⁶ → c > 0` in the strip `|Im k| ≤ 1`. We construct entire `D`, `B` with
`D(k)D(-k) = G(k)` and `B(k)B(-k) = G(k) - M(k)` such that `D` and `B(-·)` have no zeros in the closed
upper half-plane.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open Filter Topology Complex Set

namespace RapidDecay

/-- The rational weight `p(k) = (1 - ik)^{-6}`. -/
def pw (k : ℂ) : ℂ := ((1 - I * k) ^ 6)⁻¹

theorem one_sub_ne {k : ℂ} (hk : -1 < k.im) : 1 - I * k ≠ 0 := fun h => by
  have := congrArg re h; simp at this; linarith

theorem pw_ne {k : ℂ} (hk : -1 < k.im) : pw k ≠ 0 := inv_ne_zero (pow_ne_zero _ (one_sub_ne hk))

theorem pw_conj (k : ℂ) : pw (-conj k) = conj (pw k) := by simp [pw]

theorem norm_one_sub_ge {k : ℂ} (hk : 0 ≤ k.im) : (1 + ‖k‖) / 2 ≤ ‖1 - I * k‖ := by
  have h1 : 1 + ‖k‖ ^ 2 ≤ ‖1 - I * k‖ ^ 2 := by
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    simp; nlinarith
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  nlinarith [sq_nonneg (‖k‖ - 1)]

theorem norm_pw_le {k : ℂ} (hk : 0 ≤ k.im) : ‖pw k‖ ≤ 64 * ((1 + ‖k‖) ^ 6)⁻¹ := by
  have h1 := norm_one_sub_ge hk
  rw [pw, norm_inv, norm_pow]
  calc (‖1 - I * k‖ ^ 6)⁻¹ ≤ (((1 + ‖k‖) / 2) ^ 6)⁻¹ := by gcongr
    _ = _ := by rw [div_pow, inv_div]; norm_num; ring

theorem norm_pw_inv_le (k : ℂ) : ‖(1 - I * k) ^ 6‖ ≤ (1 + ‖k‖) ^ 6 := by
  rw [norm_pow]
  gcongr
  refine (norm_sub_le _ _).trans ?_
  simp

/-- The result of the factorization. -/
structure DB (G M D B : ℂ → ℂ) : Prop where
  dD : Differentiable ℂ D
  dB : Differentiable ℂ B
  hD : ∀ k, D k * D (-k) = G k
  hB : ∀ k, B k * B (-k) = G k - M k
  sD : ∀ k, D (-conj k) = conj (D k)
  sB : ∀ k, B (-conj k) = conj (B k)
  h0 : M 0 = 0 → D 0 = B 0
  posD : ∀ y : ℝ, 0 ≤ y → 0 < (D (y * I)).re
  posB : ∀ y : ℝ, 0 ≤ y → 0 < (B (-(y * I))).re
  asymD : ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℂ, 0 ≤ k.im → D k ≠ 0 ∧ ‖(D k)⁻¹‖ ≤ C ∧ ‖k‖ * ‖D k - 1‖ ≤ C
  boundB : ∃ C : ℝ, 0 ≤ C ∧ (∀ k : ℂ, 0 ≤ k.im → ‖B (-k)‖ ≤ C * ((1 + ‖k‖) ^ 6)⁻¹) ∧
    ∀ k : ℂ, 0 ≤ k.im → ‖B k‖ ≤ C * (1 + ‖k‖) ^ 6 * ‖G k - M k‖

theorem real_of_sym {g : ℂ → ℂ} (hs : ∀ k, g (-conj k) = conj (g k)) (y : ℝ) :
    ((g (y * I)).re : ℂ) = g (y * I) := by
  have := hs (y * I)
  rw [show -conj (y * I : ℂ) = y * I by simp] at this
  exact conj_eq_iff_re.1 this.symm

theorem exp_re_pos {g : ℂ → ℂ} (hs : ∀ k, g (-conj k) = conj (g k)) (y : ℝ) :
    ∃ t : ℝ, 0 < t ∧ cexp (g (y * I)) = t := by
  refine ⟨Real.exp (g (y * I)).re, Real.exp_pos _, ?_⟩
  rw [ofReal_exp, real_of_sym hs]

theorem differentiableOn_comp_neg {δ : ℝ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {k | -δ < k.im}) :
    DifferentiableOn ℂ (fun k => f (-k)) {k | k.im < δ} :=
  hf.comp differentiable_neg.differentiableOn fun k hk => by
    have : k.im < δ := hk
    show -δ < (-k).im
    rw [neg_im]; linarith

theorem exp_mul_exp_neg (z : ℂ) : cexp z * cexp (-z) = 1 := by
  rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

/-- An even identity needs to be checked only in the upper half-plane. -/
theorem eq_of_upper {P F : ℂ → ℂ} (eF : ∀ k, F (-k) = F k)
    (h : ∀ k : ℂ, 0 ≤ k.im → P k * P (-k) = F k) (k : ℂ) : P k * P (-k) = F k := by
  rcases le_total 0 k.im with hk | hk
  · exact h k hk
  · have := h (-k) (by rw [neg_im]; linarith)
    rw [neg_neg, eF] at this; rw [mul_comm]; exact this

/-- The factor `D`. -/
theorem exists_factorD {G : ℂ → ℂ} (dG : Differentiable ℂ G) (eG : ∀ k, G (-k) = G k)
    (sG : ∀ k, G (-conj k) = conj (G k)) (pG : ∀ u : ℝ, 0 < (G u).re)
    (decG : Dec3 fun k => G k - 1) :
    ∃ (D g : ℂ → ℂ) (Cg : ℝ), Differentiable ℂ D ∧ (∀ k, D k * D (-k) = G k) ∧
      (∀ k, D (-conj k) = conj (D k)) ∧ (∀ k, g (-conj k) = conj (g k)) ∧
      (∀ k : ℂ, 0 ≤ k.im → D k = cexp (g k)) ∧
      ∀ k : ℂ, 0 ≤ k.im → ‖g k‖ ≤ Cg ∧ ‖k‖ * ‖g k‖ ≤ Cg := by
  obtain ⟨δ, g, hδ, hδ1, dg, eg, sg, Cg, hCg⟩ := exists_split dG.differentiableOn eG sG pG decG
  obtain ⟨D, dD, D1, D2⟩ := differentiable_glue hδ (f₁ := fun k => cexp (g k))
    (f₂ := fun k => G k * cexp (-g (-k))) dg.cexp
    (dG.differentiableOn.mul (differentiableOn_comp_neg dg).neg.cexp) fun k hk => by
      rw [← eg k hk, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  have D1' : ∀ k : ℂ, 0 ≤ k.im → D k = cexp (g k) := fun k hk => D1 k (by linarith)
  have hDup : ∀ k : ℂ, 0 ≤ k.im → D k * D (-k) = G k := fun k hk => by
    rw [D1' k hk, D2 (-k) (by rw [neg_im]; linarith), neg_neg, eG]
    linear_combination G k * exp_mul_exp_neg (g k)
  have him : ∀ k : ℂ, (-conj k).im = k.im := fun k => by simp
  have sDall : ∀ k, D (-conj k) = conj (D k) := fun k => by
    rcases lt_or_ge (-δ) k.im with hk | hk
    · rw [D1 _ (by rwa [him]), D1 k hk, sg, exp_conj]
    · rw [D2 _ (by rw [him]; linarith), D2 k (by linarith), sG]
      have := sg (-k); rw [map_neg, neg_neg] at this
      rw [neg_neg, map_mul, ← exp_conj, map_neg, ← this]
  exact ⟨D, g, Cg, dD, eq_of_upper eG hDup, sDall, sg, D1', hCg⟩

/-- Agreement of the two formulas for `B` in the strip. -/
theorem factorB_agree {E s p c e e' X : ℂ} (hX : X ≠ 0) (hs : s ≠ 0) (hss : s * s = c)
    (h8 : e * e' = 1) {q : ℂ} (h4 : E = c * (e * q) * (X ^ 6)⁻¹ * p) :
    E * X ^ 6 / s * e' = s * p * q := by
  rw [h4, ← hss]
  field_simp
  linear_combination p * q * h8

/-- The factor `B` of `F = G - M`. -/
theorem exists_factorB {F : ℂ → ℂ} (dF : Differentiable ℂ F) (eF : ∀ k, F (-k) = F k)
    (sF : ∀ k, F (-conj k) = conj (F k)) {c : ℝ} (hc : 0 < c) (pF : ∀ u : ℝ, 0 < (F u).re)
    (decF : Dec3 fun k => F k * (1 + k ^ 2) ^ 6 / c - 1) :
    ∃ (B v : ℂ → ℂ) (Cv : ℝ), Differentiable ℂ B ∧ (∀ k, B k * B (-k) = F k) ∧
      (∀ k, B (-conj k) = conj (B k)) ∧ (∀ k, v (-conj k) = conj (v k)) ∧
      (∀ k : ℂ, 0 ≤ k.im → B (-k) = (Real.sqrt c : ℂ) * pw k * cexp (v k)) ∧
      (∀ k : ℂ, 0 ≤ k.im → B k = F k * (1 - I * k) ^ 6 / (Real.sqrt c : ℂ) * cexp (-v k)) ∧
      ∀ k : ℂ, 0 ≤ k.im → ‖v k‖ ≤ Cv ∧ ‖k‖ * ‖v k‖ ≤ Cv := by
  obtain ⟨δ', v, hδ', hδ1', dv, ev, sv, Cv, hCv⟩ := exists_split
    (G := fun k => F k * (1 + k ^ 2) ^ 6 / c)
    (by fun_prop : Differentiable ℂ fun k => F k * (1 + k ^ 2) ^ 6 / c).differentiableOn (fun k => by rw [eF, neg_sq]) (fun k => by simp [sF]) (fun u => by
      have e : F u * (1 + (u : ℂ) ^ 2) ^ 6 / c =
          (((1 + u ^ 2) ^ 6 / c : ℝ) : ℂ) * F u := by push_cast; ring
      rw [e, re_ofReal_mul]
      have := pF u; positivity) decF
  set s : ℂ := (Real.sqrt c : ℂ)
  have hs0 : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have hs : s ≠ 0 := by simp only [s]; exact_mod_cast hs0.ne'
  have hss : s * s = c := by simp only [s]; exact_mod_cast Real.mul_self_sqrt hc.le
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  obtain ⟨B, dB, B1, B2⟩ := differentiable_glue hδ'
    (f₁ := fun k => F k * (1 - I * k) ^ 6 / s * cexp (-v k))
    (f₂ := fun k => s * pw (-k) * cexp (v (-k)))
    ((by fun_prop : Differentiable ℂ fun k => F k * (1 - I * k) ^ 6 / s).differentiableOn.mul
      dv.neg.cexp)
    ((DifferentiableOn.const_mul (fun k hk => by
      have h1 : -1 < (-k).im := by
        have : k.im < δ' := hk
        rw [neg_im]; linarith
      exact ((by fun_prop : DifferentiableAt ℂ (fun k : ℂ => (1 - I * -k) ^ 6) k).inv
        (pow_ne_zero _ (one_sub_ne h1))).differentiableWithinAt) s).mul (differentiableOn_comp_neg dv).cexp) fun k hk => by
      have h1 := ev k hk
      have h2 : -1 < (-k).im := by rw [neg_im]; linarith [(abs_lt.1 hk).2]
      have h3 := one_sub_ne h2
      have h4 : F k = c * (cexp (v k) * cexp (v (-k))) * ((1 - I * k) ^ 6)⁻¹ * pw (-k) := by
        have h5 : -1 < k.im := by linarith [(abs_lt.1 hk).1]
        have h6 := one_sub_ne h5
        have h7 : (1 - I * k) * (1 - I * -k) = 1 + k ^ 2 := by linear_combination -k ^ 2 * I_sq
        rw [h1, pw, ← h7]
        generalize 1 - I * k = X at *
        generalize 1 - I * -k = Z at *
        field_simp
      exact factorB_agree (one_sub_ne (by linarith [(abs_lt.1 hk).1])) hs hss
        (exp_mul_exp_neg (v k)) h4
  have B2' : ∀ k : ℂ, 0 ≤ k.im → B (-k) = s * pw k * cexp (v k) := fun k hk => by
    have := B2 (-k) (by rw [neg_im]; linarith); simpa using this
  have B1' : ∀ k : ℂ, 0 ≤ k.im → B k = F k * (1 - I * k) ^ 6 / s * cexp (-v k) :=
    fun k hk => B1 k (by linarith)
  have hBup : ∀ k : ℂ, 0 ≤ k.im → B k * B (-k) = F k := fun k hk => by
    have := one_sub_ne (k := k) (by linarith)
    rw [B1' k hk, B2' k hk, pw]
    field_simp
    linear_combination F k * exp_mul_exp_neg (v k)
  have him : ∀ k : ℂ, (-conj k).im = k.im := fun k => by simp
  have sBall : ∀ k, B (-conj k) = conj (B k) := fun k => by
    rcases lt_or_ge (-δ') k.im with hk | hk
    · rw [B1 _ (by rwa [him]), B1 k hk, sv, sF]
      simp [← exp_conj, s]
    · rw [B2 _ (by rw [him]; linarith), B2 k (by linarith)]
      have h1 := sv (-k); have h2 := pw_conj (-k); rw [map_neg, neg_neg] at h1 h2
      rw [neg_neg, map_mul, map_mul, ← exp_conj, ← h1, ← h2]; simp [s]
  exact ⟨B, v, Cv, dB, eq_of_upper eF hBup, sBall, sv, B2', B1', hCv⟩

theorem exists_DB {G M : ℂ → ℂ} (dG : Differentiable ℂ G) (dM : Differentiable ℂ M)
    (eG : ∀ k, G (-k) = G k) (eM : ∀ k, M (-k) = M k) (sG : ∀ k, G (-conj k) = conj (G k))
    (sM : ∀ k, M (-conj k) = conj (M k)) (pG : ∀ u : ℝ, 0 < (G u).re) (decG : Dec3 fun k => G k - 1)
    {c : ℝ} (hc : 0 < c) (pΨ : ∀ u : ℝ, 0 < (G u - M u).re)
    (decΨ : Dec3 fun k => (G k - M k) * (1 + k ^ 2) ^ 6 / c - 1) : ∃ D B, DB G M D B := by
  obtain ⟨D, g, Cg, dD, hDall, sDall, sg, D1', hCg⟩ := exists_factorD dG eG sG pG decG
  obtain ⟨B, v, Cv, dB, hBall, sBall, sv, B2', B1', hCv⟩ := exists_factorB
    (F := fun k => G k - M k) (by fun_prop) (fun k => by rw [eG, eM])
    (fun k => by rw [sG, sM, map_sub]) hc pΨ decΨ
  have hs0 : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have posp : ∀ y : ℝ, 0 ≤ y → ∃ t : ℝ, 0 < t ∧ pw (y * I) = t := fun y hy => by
    refine ⟨((1 + y) ^ 6)⁻¹, by positivity, ?_⟩
    rw [pw]; push_cast; congr 2; linear_combination -(y : ℂ) * I_sq
  have posD : ∀ y : ℝ, 0 ≤ y → 0 < (D (y * I)).re := fun y hy => by
    obtain ⟨t, ht, e⟩ := exp_re_pos sg y
    rw [D1' _ (by simpa using hy), e]; simpa using ht
  have posB : ∀ y : ℝ, 0 ≤ y → 0 < (B (-(y * I))).re := fun y hy => by
    obtain ⟨t, ht, e⟩ := exp_re_pos sv y
    obtain ⟨t', ht', e'⟩ := posp y hy
    rw [B2' _ (by simpa using hy), e, e']
    rw [← ofReal_mul, ← ofReal_mul, ofReal_re]; positivity
  refine ⟨D, B, dD, dB, hDall, hBall, sDall, sBall, fun hM => ?_, posD, posB,
    ⟨max 1 (Real.exp Cg * (1 + Cg)), le_max_left _ _, fun k hk => ?_⟩,
    ⟨max (Real.sqrt c * 64 * Real.exp Cv) (Real.exp Cv / Real.sqrt c), ?_, fun k hk => ?_,
      fun k hk => ?_⟩⟩
  · have h1 := hDall 0; have h2 := hBall 0
    rw [neg_zero] at h1 h2
    rw [hM, sub_zero, ← h1] at h2
    have p1 := posD 0 le_rfl; have p2 := posB 0 le_rfl
    have r1 := real_of_sym sDall 0; have r2 := real_of_sym sBall 0
    simp only [ofReal_zero, zero_mul, neg_zero] at p1 p2 r1 r2
    rw [← r1, ← r2] at h2 ⊢
    have h3 : (B 0).re * (B 0).re = (D 0).re * (D 0).re := by exact_mod_cast h2
    have h4 : (B 0).re = (D 0).re := by nlinarith
    rw [h4]
  · obtain ⟨h1, h2⟩ := hCg k hk
    have hC0 : 0 ≤ Cg := (norm_nonneg _).trans h1
    rw [D1' k hk]
    refine ⟨Complex.exp_ne_zero _, ?_, ?_⟩
    · rw [← Complex.exp_neg]
      refine (Complex.norm_exp_le_exp_norm _).trans ?_
      rw [norm_neg]
      refine (Real.exp_le_exp.2 h1).trans (le_trans ?_ (le_max_right _ _))
      nlinarith [Real.exp_pos Cg]
    · have h3 : ‖cexp (g k) - 1‖ ≤ ‖g k‖ * Real.exp ‖g k‖ := by
        simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp (g k) 1
      calc _ ≤ ‖k‖ * (‖g k‖ * Real.exp ‖g k‖) := by gcongr
        _ = ‖k‖ * ‖g k‖ * Real.exp ‖g k‖ := by ring
        _ ≤ Cg * Real.exp Cg := by gcongr
        _ ≤ _ := le_trans (by nlinarith [Real.exp_pos Cg]) (le_max_right _ _)
  · exact le_max_of_le_right (by positivity)
  · obtain ⟨h1, -⟩ := hCv k hk
    rw [B2' k hk, norm_mul, norm_mul]
    rw [norm_real, Real.norm_of_nonneg hs0.le]
    calc _ ≤ Real.sqrt c * (64 * ((1 + ‖k‖) ^ 6)⁻¹) * Real.exp Cv := by
          gcongr
          · exact norm_pw_le hk
          · exact (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 h1)
      _ = Real.sqrt c * 64 * Real.exp Cv * ((1 + ‖k‖) ^ 6)⁻¹ := by ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · obtain ⟨h1, -⟩ := hCv k hk
    rw [B1' k hk, norm_mul, norm_div, norm_mul]
    rw [norm_real, Real.norm_of_nonneg hs0.le]
    calc _ ≤ ‖G k - M k‖ * (1 + ‖k‖) ^ 6 / Real.sqrt c * Real.exp Cv := by
          gcongr
          · exact norm_pw_inv_le k
          · refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
            rwa [norm_neg]
      _ = Real.exp Cv / Real.sqrt c * (1 + ‖k‖) ^ 6 * ‖G k - M k‖ := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

end RapidDecay
