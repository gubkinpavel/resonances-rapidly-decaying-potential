module

public import RapidDecay.FactorProblem

/-!
# From the Marchenko equation on a line to the factorization problem
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

variable {w b : ℂ → ℂ} {K : Finset ℝ} {x : ℝ} {ε : ℂ} {α : ℂ → ℂ}

/-- The entire function `γ` determined by the relation of the factorization problem. -/
theorem exists_gamma (h : ScatData w b K) (hα : Differentiable ℂ α) (x : ℝ) :
    ∃ γ : ℂ → ℂ, Differentiable ℂ γ ∧
      ∀ k, 2 * I * k * γ k = w k * α (-k) - b k * cexp (2 * I * k * x) * α k := by
  set N : ℂ → ℂ := fun k => w k * α (-k) - b k * cexp (2 * I * k * x) * α k
  have hN : Differentiable ℂ N := by
    have h1 := h.dw
    have h2 := h.db
    have h3 : Differentiable ℂ fun k => α (-k) := hα.comp differentiable_neg
    fun_prop
  have hN0 : N 0 = 0 := by simp [N, h.zero]
  have hd : Differentiable ℂ (dslope N 0) := by
    rw [← differentiableOn_univ, differentiableOn_dslope univ_mem]
    exact hN.differentiableOn
  refine ⟨fun k => (2 * I)⁻¹ * dslope N 0 k, hd.const_mul _, fun k => ?_⟩
  rcases eq_or_ne k 0 with rfl | hk
  · simpa [N] using hN0.symm
  · change 2 * I * k * ((2 * I)⁻¹ * dslope N 0 k) = _
    rw [dslope_of_ne _ hk, slope_def_field, hN0, sub_zero, sub_zero]
    have : (I : ℂ) ≠ 0 := I_ne_zero
    field_simp
    simp only [N]

theorem LineSol.norm_le {Y₀ : ℝ} {m : ℂ → ℂ} (h : LineSol Y₀ m ε α) (Y : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℂ, -Y ≤ k.im → 1 ≤ ‖k‖ → ‖α k - ε‖ ≤ C / ‖k‖ ∧ ‖α k‖ ≤ ‖ε‖ + C := by
  obtain ⟨C, hC⟩ := h.bound Y
  refine ⟨|C|, abs_nonneg _, fun k hk h1 => ?_⟩
  have h0 : 0 < ‖k‖ := by linarith
  have h2 : ‖α k - ε‖ ≤ |C| / ‖k‖ :=
    (hC k hk (norm_pos_iff.1 h0)).trans (by gcongr; exact le_abs_self C)
  refine ⟨h2, ?_⟩
  calc ‖α k‖ = ‖ε + (α k - ε)‖ := by ring_nf
    _ ≤ ‖ε‖ + ‖α k - ε‖ := norm_add_le _ _
    _ ≤ _ := by gcongr; exact h2.trans (div_le_self (abs_nonneg _) h1)

/-- The formula `γ/D = ε + ∫ m α / (k' - k) dk'` above the line. -/
theorem LineSol.above (h : ScatData w b K) (hb : StripDecay b) {Y₀ : ℝ} (hY₀ : 0 < Y₀)
    (hK : ∀ κ ∈ K, κ < Y₀) (hα : LineSol Y₀ (mrc w b x) ε α) {k : ℂ} (hk : Y₀ < k.im) :
    w k * α (-k) - b k * cexp (2 * I * k * x) * α k =
      w k * (ε + cT Y₀ (fun z => mrc w b x z * α z) (-k)) := by
  have hM := hα.mult hY₀ (h.mult hb hY₀ hK x)
  have hne : w k ≠ 0 :=
    h.ne_zero (hY₀.le.trans hk.le) (fun h0 => by rw [h0, zero_im] at hk; linarith) fun κ hκ h0 => by
      rw [h0] at hk; simp at hk; linarith [hK κ hκ]
  obtain ⟨C, hC⟩ := hM.bound (k.im + 1)
  have h1 := cauchy_strip (F := fun z => mrc w b x z * α z) (Y₁ := Y₀) (Y₂ := k.im + 1) (C := C)
    (fun z hz => (hM.diff z hz.1).differentiableWithinAt) (fun z hz => by
      have h2 := hC z hz
      have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h2) (by positivity)
      rw [div_eq_mul_inv]
      exact h2.trans (mul_le_mul_of_nonneg_left (inv_cube_le (abs_re_le_norm z)) hC0))
    (k := k) hk (by linarith)
  have h2 := hα.eq (k.im + 1) (by linarith) (-k) (by simp)
  have e : ∀ Y, cT Y (fun z => mrc w b x z * α z) (-k) =
      ∫ u, mrc w b x (ln Y u) * α (ln Y u) * (ln Y u - k)⁻¹ := fun Y => by
    simp only [cT, sub_eq_add_neg]
  rw [← e, ← e] at h1
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h3 : 2 * Real.pi * I * (mrc w b x k * α k) =
      -(b k / w k * cexp (2 * I * k * x) * α k) := by
    simp only [mrc]; field_simp; rw [I_sq]; ring
  rw [h3] at h1
  rw [h2]
  have h4 : cT Y₀ (fun z => mrc w b x z * α z) (-k) = cT (k.im + 1) (fun z => mrc w b x z * α z) (-k) -
      b k / w k * cexp (2 * I * k * x) * α k := by linear_combination h1
  rw [h4]; field_simp; ring

/-- A solution of the Marchenko equation solves the factorization problem. -/
theorem LineSol.fp (h : ScatData w b K) (hb : StripDecay b) {Y₀ : ℝ} (hY₀ : 0 < Y₀)
    (hK : ∀ κ ∈ K, κ < Y₀) (hα : LineSol Y₀ (mrc w b x) ε α) : ∃ γ, FP w b x ε α γ := by
  obtain ⟨γ, hγ, hrel⟩ := exists_gamma h hα.diff x
  obtain ⟨C₁, hC₁, h1⟩ := hα.norm_le (Y₀ + 1)
  obtain ⟨Cw, hCw⟩ := h.asym
  have hCw0 : 0 ≤ Cw := (norm_nonneg _).trans (hCw 0 le_rfl)
  obtain ⟨Cb, hCb⟩ := hb (Y₀ + 1)
  have hCb0 : 0 ≤ Cb := by
    have := (norm_nonneg _).trans (hCb 0 (by simp; linarith)); simpa using this
  set E := Real.exp (2 * (Y₀ + 1) * |x|)
  obtain ⟨C, hC⟩ := (hα.mult hY₀ (h.mult hb hY₀ hK x)).bound Y₀
  have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (hC (ln Y₀ 0) (by simp [strip]))) (by positivity)
  set C₂ := C * (1 + 1⁻¹) * Real.pi
  have hC₂ : 0 ≤ C₂ := by have := Real.pi_pos; positivity
  set A := (Cw + Cb * E) * (‖ε‖ + C₁) + C₁ + (Cw * (‖ε‖ + C₂) + C₂)
  refine ⟨γ, hα.diff, hγ, hrel, 1, A, fun k hk hR => ?_⟩
  have h0 : 0 < ‖k‖ := by linarith
  have hk0 : k ≠ 0 := norm_pos_iff.1 h0
  have hE : 0 < E := Real.exp_pos _
  have hA1 : C₁ ≤ A := by
    have p1 : 0 ≤ (Cw + Cb * E) * (‖ε‖ + C₁) := by positivity
    have p2 : 0 ≤ Cw * (‖ε‖ + C₂) + C₂ := by positivity
    simp only [A]; linarith
  refine ⟨(h1 k (by linarith) hR).1.trans (by gcongr), ?_⟩
  have h2k : ‖2 * I * k‖ = 2 * ‖k‖ := by rw [norm_mul, norm_mul, norm_I, norm_ofNat]; ring
  have h2k0 : 2 * I * k ≠ 0 := by simpa using hk0
  rw [le_div_iff₀ h0]
  rcases le_total k.im (Y₀ + 1) with him | him
  · obtain ⟨a1, a2⟩ := h1 (-k) (by simpa using him) (by simpa using hR)
    obtain ⟨a3, a4⟩ := h1 k (by linarith) hR
    rw [norm_neg] at a1
    have b1 : ‖b k * cexp (2 * I * k * x)‖ ≤ Cb * E := by
      rw [norm_mul, norm_exp_ikx]
      have b2 := hCb k (abs_le.2 ⟨by linarith, him⟩)
      gcongr
      · refine b2.trans (mul_le_of_le_one_right hCb0 (inv_le_one_of_one_le₀ ?_))
        exact one_le_pow₀ (by linarith)
      · refine Real.exp_le_exp.2 ?_
        calc -2 * k.im * x ≤ |-2 * k.im * x| := le_abs_self _
          _ = 2 * k.im * |x| := by rw [abs_mul, abs_mul, abs_of_nonneg hk]; norm_num
          _ ≤ _ := by gcongr
    have e : 2 * I * k * (γ k - ε) = (w k - 2 * I * k) * α (-k) + 2 * I * k * (α (-k) - ε) -
        b k * cexp (2 * I * k * x) * α k := by rw [mul_sub, hrel]; ring
    have e2 := congrArg norm e
    rw [norm_mul, h2k] at e2
    have e3 : ‖2 * I * k * (α (-k) - ε)‖ ≤ 2 * C₁ := by
      rw [norm_mul, h2k]
      calc _ ≤ 2 * ‖k‖ * (C₁ / ‖k‖) := by gcongr
        _ = _ := by field_simp
    have e4 : 2 * ‖k‖ * ‖γ k - ε‖ ≤ Cw * (‖ε‖ + C₁) + 2 * C₁ + Cb * E * (‖ε‖ + C₁) := by
      rw [e2]
      refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ e3)) ?_)
      · rw [norm_mul]; gcongr; exact hCw k hk
      · rw [norm_mul]; gcongr
    have hn := norm_nonneg ε
    have p1 : 0 ≤ (Cw + Cb * E) * (‖ε‖ + C₁) := by positivity
    have p2 : 0 ≤ Cw * (‖ε‖ + C₂) + C₂ := by positivity
    simp only [A]
    nlinarith
  · set t := cT Y₀ (fun z => mrc w b x z * α z) (-k)
    have e := hα.above h hb hY₀ hK (k := k) (by linarith)
    have ht : ‖t‖ ≤ C₂ / ‖k‖ := by
      have := norm_cT_le' (Y := Y₀) (δ := 1) one_pos (F := fun z => mrc w b x z * α z) (C := C)
        (fun u => hC _ (by simp [strip])) (k := -k) (fun u => ?_) (neg_ne_zero.2 hk0)
      · simpa [t, C₂] using this
      · have h3 := abs_im_le_norm (ln Y₀ u + -k)
        rw [ln_add_im, neg_im] at h3
        refine le_trans ?_ h3
        rw [abs_of_nonpos (by linarith)]; linarith
    have e1 : 2 * I * k * (γ k - ε) = (w k - 2 * I * k) * (ε + t) + 2 * I * k * t := by
      rw [mul_sub, hrel, e]; ring
    have e2 := congrArg norm e1
    rw [norm_mul, h2k] at e2
    have ht' : ‖t‖ ≤ C₂ := ht.trans (div_le_self hC₂ hR)
    have e3 : ‖2 * I * k * t‖ ≤ 2 * C₂ := by
      rw [norm_mul, h2k]
      calc _ ≤ 2 * ‖k‖ * (C₂ / ‖k‖) := by gcongr
        _ = _ := by field_simp
    have e4 : 2 * ‖k‖ * ‖γ k - ε‖ ≤ Cw * (‖ε‖ + C₂) + 2 * C₂ := by
      rw [e2]
      refine (norm_add_le _ _).trans (add_le_add ?_ e3)
      rw [norm_mul]; gcongr
      · exact hCw k hk
      · exact (norm_add_le _ _).trans (by gcongr)
    have p1 : 0 ≤ (Cw + Cb * E) * (‖ε‖ + C₁) := by positivity
    have p2 : 0 ≤ Cw * (‖ε‖ + C₂) := by positivity
    simp only [A]
    nlinarith

/-- The homogeneous Marchenko equation has only the zero solution. -/
theorem LineSol.eq_zero (h : ScatData w b K) (hb : StripDecay b) {Y₀ : ℝ} (hY₀ : 0 < Y₀)
    (hK : ∀ κ ∈ K, κ < Y₀) (hα : LineSol Y₀ (mrc w b x) 0 α) : α = 0 := by
  obtain ⟨γ, hγ⟩ := hα.fp h hb hY₀ hK
  have h0 : FP w b x 0 0 0 := ⟨differentiable_const _, differentiable_const _, fun k => by simp,
    0, 0, fun k _ _ => by simp⟩
  exact (FP.unique h hγ h0).1

end RapidDecay
