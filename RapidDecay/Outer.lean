module

public import RapidDecay.OuterSplit
public import RapidDecay.Pairing

/-!
# Scattering data with prescribed numerator and eigenvalues

Let `b = O(|k|^{-4})` in strips, `b(0) ≠ 0`, and let `U(k) = 4k² + b(k) b(-k)` vanish at the points
`iκ`, `κ ∈ K`. If the signs of `b(iκ)` and `b(0)` are correct, the function
`w(k) = ∏ (k - iκ)/(k + iκ) · W₁(k) e^{g(k)}` completes `b` to scattering data.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

variable {b : ℂ → ℂ} {K : Finset ℝ}

/-- `∏ (k - iκ)`. -/
def numK (K : Finset ℝ) (k : ℂ) : ℂ := ∏ κ ∈ K, (k - κ * I)

/-- `∏ (k + iκ)`. -/
def denK (K : Finset ℝ) (k : ℂ) : ℂ := ∏ κ ∈ K, (k + κ * I)

theorem numK_neg (K : Finset ℝ) (k : ℂ) : numK K (-k) = (-1) ^ K.card * denK K k := by
  rw [numK, denK, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun κ _ => by ring

theorem denK_neg (K : Finset ℝ) (k : ℂ) : denK K (-k) = (-1) ^ K.card * numK K k := by
  rw [numK, denK, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun κ _ => by ring

theorem denK_ne {k : ℂ} (h : ∀ κ ∈ K, -κ < k.im) : denK K k ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun κ hκ => add_ne_of_im (h κ hκ)

@[fun_prop]
theorem differentiable_numK (K : Finset ℝ) : Differentiable ℂ (numK K) := by
  unfold numK; fun_prop

@[fun_prop]
theorem differentiable_denK (K : Finset ℝ) : Differentiable ℂ (denK K) := by
  unfold denK; fun_prop

/-- Division by `∏ (k + iκ)`. -/
theorem exists_div_denK (K : Finset ℝ) : ∀ {f : ℂ → ℂ}, Differentiable ℂ f →
    (∀ κ ∈ K, f (-(κ * I)) = 0) → ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ ∀ k, denK K k * E k = f k := by
  classical
  induction K using Finset.induction_on with
  | empty => exact fun {f} hf _ => ⟨f, hf, fun k => by simp [denK]⟩
  | insert κ s hκ ih =>
    intro f hf h
    obtain ⟨E, dE, hE⟩ := ih hf fun κ' h' => h κ' (Finset.mem_insert_of_mem h')
    have h1 : E (-(κ * I)) = 0 := by
      have h2 := hE (-(κ * I))
      rw [h κ (Finset.mem_insert_self _ _)] at h2
      refine (mul_eq_zero.1 h2).resolve_left (Finset.prod_ne_zero_iff.2 fun κ' h' h3 => ?_)
      have h4 : ((κ' - κ : ℝ) : ℂ) * I = 0 := by push_cast; linear_combination h3
      have h5 := (mul_eq_zero.1 h4).resolve_right I_ne_zero
      have h6 : κ' = κ := by have : κ' - κ = 0 := by exact_mod_cast h5
                             linarith
      exact hκ (h6 ▸ h')
    obtain ⟨F, dF, hF⟩ := exists_div_linear dE h1
    refine ⟨F, dF, fun k => ?_⟩
    rw [denK, Finset.prod_insert hκ, ← hE k, ← hF k, denK]; ring

theorem exists_gap (K : Finset ℝ) (hK : ∀ κ ∈ K, 0 < κ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ δ ∧ ∀ κ ∈ K, δ₁ ≤ κ := by
  classical
  induction K using Finset.induction_on with
  | empty => exact ⟨δ, hδ, le_rfl, by simp⟩
  | insert κ s hκ ih =>
    obtain ⟨d, h1, h2, h3⟩ := ih fun κ' h' => hK κ' (Finset.mem_insert_of_mem h')
    refine ⟨min d κ, lt_min h1 (hK κ (Finset.mem_insert_self _ _)), (min_le_left _ _).trans h2,
      fun κ' h' => ?_⟩
    rcases Finset.mem_insert.1 h' with rfl | h'
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h3 κ' h')

/-- The entire function `w` with `w(k) w(-k) = U(k)`. -/
theorem outer_entire (db : Differentiable ℂ b) (sb : ∀ k, b (-conj k) = conj (b k))
    (hb : StripDecay b) (b0 : b 0 ≠ 0) (hK : ∀ κ ∈ K, 0 < κ) (hU : ∀ κ ∈ K, Ub b (κ * I) = 0) :
    ∃ (w g : ℂ → ℂ) (δ C : ℝ), 0 < δ ∧ (∀ κ ∈ K, δ ≤ κ) ∧ Differentiable ℂ w ∧
      (∀ k, w k * w (-k) = Ub b k) ∧ (∀ k, w (-conj k) = conj (w k)) ∧
      DifferentiableOn ℂ g {k | -δ < k.im} ∧ (∀ k, g (-conj k) = conj (g k)) ∧
      (∀ k : ℂ, 0 ≤ k.im → ‖g k‖ ≤ C ∧ ‖k‖ * ‖g k‖ ≤ C) ∧
      ∀ k : ℂ, -δ < k.im → w k = numK K k / denK K k * (W1 k * cexp (g k)) := by
  obtain ⟨δ₀, g, hδ₀, hδ₁, dg, hg, sg, C, hC⟩ := outer_split db sb hb b0
  obtain ⟨δ, hδ, hδδ, hδK⟩ := exists_gap K hK hδ₀
  have dU : Differentiable ℂ (Ub b) := by unfold Ub; fun_prop
  obtain ⟨E, dE, hE⟩ := exists_div_denK K dU fun κ hκ => by rw [Ub_neg, hU κ hκ]
  have dg' : DifferentiableOn ℂ g {k | -δ < k.im} :=
    dg.mono fun k (hk : -δ < k.im) => show -δ₀ < k.im by linarith
  have hd : ∀ k : ℂ, -δ < k.im → denK K k ≠ 0 := fun k hk =>
    denK_ne fun κ hκ => by linarith [hδK κ hκ]
  have hW : ∀ k : ℂ, -δ < k.im → W1 k ≠ 0 := fun k hk => W1_ne (by linarith)
  have dW : DifferentiableOn ℂ W1 {k | -δ < k.im} :=
    differentiableOn_W1.mono fun k (hk : -δ < k.im) => show -3 < k.im by linarith
  have mneg : MapsTo (fun k : ℂ => -k) {k | k.im < δ} {k | -δ < k.im} := fun k hk => by
    have : k.im < δ := hk
    show -δ < (-k).im
    rw [neg_im]; linarith
  obtain ⟨w, dw, w1, w2⟩ := differentiable_glue hδ
    (f₁ := fun k => numK K k / denK K k * (W1 k * cexp (g k)))
    (f₂ := fun k => numK K k * E k / (W1 (-k) * cexp (g (-k))))
    (((differentiable_numK K).differentiableOn.div (differentiable_denK K).differentiableOn hd).mul
      (dW.mul dg'.cexp))
    (((differentiable_numK K).mul dE).differentiableOn.div
      ((dW.comp differentiable_neg.differentiableOn mneg).mul
        (dg'.comp differentiable_neg.differentiableOn mneg).cexp) fun k hk =>
      mul_ne_zero (hW _ (mneg hk)) (Complex.exp_ne_zero _)) fun k hk => by
      have h1 := hg k (by linarith)
      have h2 := hd k (abs_lt.1 hk).1
      have h3 : W1 (-k) * cexp (g (-k)) ≠ 0 :=
        mul_ne_zero (hW _ (by rw [neg_im]; linarith [(abs_lt.1 hk).2])) (Complex.exp_ne_zero _)
      rw [← hE] at h1
      rw [eq_div_iff h3, div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff h2]
      linear_combination numK K k * h1
  have hup : ∀ k : ℂ, 0 ≤ k.im → w k * w (-k) = Ub b k := fun k hk => by
    have h2 := hd k (by linarith)
    have h3 := hW k (by linarith)
    rw [w1 k (by linarith), w2 (-k) (by rw [neg_im]; linarith), neg_neg, ← Ub_neg, ← hE,
      denK_neg, numK_neg]
    field_simp
  have hall : ∀ k, w k * w (-k) = Ub b k := fun k => by
    rcases le_total 0 k.im with hk | hk
    · exact hup k hk
    · have := hup (-k) (by rw [neg_im]; linarith)
      rw [neg_neg, Ub_neg] at this
      rw [mul_comm]; exact this
  have sN : ∀ k, numK K (-conj k) / denK K (-conj k) = conj (numK K k / denK K k) := fun k => by
    rw [numK_neg, denK_neg, mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num)), map_div₀]
    simp only [numK, denK, map_prod, map_add, map_sub, map_mul, conj_ofReal, conj_I]
    congr 1 <;> exact Finset.prod_congr rfl fun κ _ => by ring
  refine ⟨w, g, δ, C, hδ, hδK, dw, hall, fun k => ?_, dg', sg, hC, w1⟩
  have dc : Differentiable ℂ fun k => conj (w (-conj k)) := by
    have h1 : Differentiable ℂ fun k => w (-k) := dw.comp differentiable_neg
    have h2 : Differentiable ℂ (conj ∘ (fun k => w (-k)) ∘ conj) := fun k =>
      by simpa using (h1 (conj k)).conj_conj
    rwa [show (fun k => conj (w (-conj k))) = conj ∘ (fun k => w (-k)) ∘ conj from
      funext fun k => by simp]
  have e := eq_of_eq_real dc dw fun u _ => by
    rw [w1 _ (by simpa using hδ), w1 _ (by simpa using hδ), W1_conj, sg, sN, exp_conj, ← map_mul,
      ← map_mul, conj_conj]
  have := congrFun e k
  rw [← this, conj_conj]

theorem numK_im (K : Finset ℝ) (y : ℝ) :
    numK K (y * I) = ((∏ κ ∈ K, (y - κ) : ℝ) : ℂ) * I ^ K.card := by
  rw [numK, ofReal_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun κ _ => by push_cast; ring

theorem denK_im (K : Finset ℝ) (y : ℝ) :
    denK K (y * I) = ((∏ κ ∈ K, (y + κ) : ℝ) : ℂ) * I ^ K.card := by
  rw [denK, ofReal_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun κ _ => by push_cast; ring

theorem W1_im {y : ℝ} (hy : -3 < y) : ∃ p : ℝ, 0 < p ∧ W1 (y * I) = -p := by
  refine ⟨2 * ((y + 3) * (y + 4) / (y + 5)), ?_, ?_⟩
  · have h3 : 0 < y + 3 := by linarith
    have h4 : 0 < y + 4 := by linarith
    have h5 : 0 < y + 5 := by linarith
    positivity
  · have h5 : ((y : ℂ) + 5) ≠ 0 := by
      have : (y + 5 : ℝ) ≠ 0 := by linarith
      exact_mod_cast this
    rw [W1, show (y : ℂ) * I + 5 * I = (y + 5) * I by ring]
    push_cast
    field_simp
    linear_combination ((y + 3) * (y + 4) : ℂ) * I_sq

theorem exp_im {g : ℂ → ℂ} (sg : ∀ k, g (-conj k) = conj (g k)) (y : ℝ) :
    ∃ p : ℝ, 0 < p ∧ cexp (g (y * I)) = p := by
  have h := sg (y * I)
  have e : -conj ((y : ℂ) * I) = y * I := by simp
  rw [e] at h
  refine ⟨Real.exp (g (y * I)).re, Real.exp_pos _, ?_⟩
  rw [ofReal_exp, conj_eq_iff_re.1 h.symm]

theorem norm_numK_le {k : ℂ} (hk : 0 ≤ k.im) (hK : ∀ κ ∈ K, 0 < κ) :
    ‖numK K k / denK K k‖ ≤ 1 := by
  rw [numK, denK, ← Finset.prod_div_distrib, norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun κ hκ => ?_
  have h0 := hK κ hκ
  have h1 := norm_pos_iff.2 (add_ne_of_im (k := k) (s := κ) (by linarith))
  rw [norm_div, div_le_one h1]
  refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
  simp; nlinarith

/-- `|k| |∏ (k - iκ)/(k + iκ) - 1|` is bounded in the upper half-plane. -/
theorem exists_blaschke_bound (K : Finset ℝ) (hK : ∀ κ ∈ K, 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℂ, 0 ≤ k.im → ‖k‖ * ‖numK K k / denK K k - 1‖ ≤ C := by
  classical
  induction K using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, fun k _ => by simp [numK, denK]⟩
  | insert κ s hκ ih =>
    have hs : ∀ κ' ∈ s, 0 < κ' := fun κ' h' => hK κ' (Finset.mem_insert_of_mem h')
    have h0 := hK κ (Finset.mem_insert_self _ _)
    obtain ⟨C, C0, hC⟩ := ih hs
    refine ⟨C + 2 * κ, by positivity, fun k hk => ?_⟩
    have h1 := add_ne_of_im (k := k) (s := κ) (by linarith)
    have e : numK (insert κ s) k / denK (insert κ s) k - 1 =
        (numK s k / denK s k - 1) + numK s k / denK s k * (-(2 * κ * I) / (k + κ * I)) := by
      have h2 : (k - κ * I) / (k + κ * I) = 1 + -(2 * κ * I) / (k + κ * I) := by
        field_simp; ring
      rw [numK, denK, Finset.prod_insert hκ, Finset.prod_insert hκ, mul_div_mul_comm, h2, numK,
        denK]; ring
    have h3 : ‖k‖ ≤ ‖k + κ * I‖ := by
      refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2
      rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
      simp; nlinarith
    have h4 : ‖-(2 * κ * I : ℂ) / (k + κ * I)‖ = 2 * κ / ‖k + κ * I‖ := by
      rw [norm_div, norm_neg, norm_mul, norm_mul, norm_I, norm_real, Real.norm_of_nonneg h0.le]
      simp
    have h5 : ‖k‖ * (2 * κ / ‖k + κ * I‖) ≤ 2 * κ := by
      rw [mul_div_assoc', div_le_iff₀ (norm_pos_iff.2 h1)]; nlinarith
    rw [e]
    calc _ ≤ ‖k‖ * (‖numK s k / denK s k - 1‖ + 1 * (2 * κ / ‖k + κ * I‖)) := by
          gcongr
          refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
          rw [norm_mul, h4]
          gcongr
          exact norm_numK_le hk hs
      _ ≤ _ := by rw [mul_add, one_mul]; exact add_le_add (hC k hk) h5

end RapidDecay
