module

public import RapidDecay.DirectL2
public import RapidDecay.Count

/-!
# Counting zeros in squares with centers on the real line

An entire function `U` with `|U(x+iy)| ≤ (1+|x|)² exp(C(1+|y|)^σ)` and `|U(x)| ≥ 4x²` on the real line
has `O(Y^σ)` zeros in every square of side `2Y` centered on the real line. In particular
`N_Λ(Y) = O(Y^ρ)` for the resonances of a potential of the class `𝒲_δ`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

variable {S : ℂ → ℕ} {U : ℂ → ℂ} {V : ℝ → ℝ} {σ C δ : ℝ}

theorem rectGrowth_of_growth (dU : Differentiable ℂ U) (hU : ∀ z, analyticOrderAt U z ≠ ⊤)
    (hσ : 1 ≤ σ) (hC : 0 ≤ C)
    (hb : ∀ k : ℂ, ‖U k‖ ≤ (1 + |k.re|) ^ 2 * Real.exp (C * (1 + |k.im|) ^ σ))
    (hl : ∀ x : ℝ, 4 * x ^ 2 ≤ ‖U x‖) (hS : ∀ z, S z ≤ (analyticOrderAt U z).toNat) :
    RectGrowth S σ := by
  refine ⟨2 * (16 + C * 7 ^ σ), fun Y hY x => ?_⟩
  have hY0 : 0 < Y := by linarith
  have hYσ : Y ≤ Y ^ σ := Real.self_le_rpow_of_one_le hY hσ
  refine (countIn_le_iff (by positivity)).2 fun F hF => ?_
  obtain ⟨x', hx1, hx2⟩ : ∃ x' : ℝ, |x' - x| ≤ 1 ∧ 1 ≤ |x'| := by
    rcases le_total 0 x with h | h
    · exact ⟨x + 1, by simp, by rw [abs_of_nonneg (by linarith)]; linarith⟩
    · exact ⟨x - 1, by simp, by rw [abs_of_nonpos (by linarith)]; linarith⟩
  have hx0 : 0 < |x'| := by linarith
  set f : ℂ → ℂ := fun k => U (k + x')
  have df : Differentiable ℂ f := dU.comp (by fun_prop)
  have ho : ∀ z, analyticOrderAt f z = analyticOrderAt U (z + x') := fun z =>
    analyticOrderAt_comp_of_deriv_ne_zero (f := U) (g := fun k : ℂ => k + x') (z₀ := z)
      (by fun_prop) (by simp)
  have f0 : 4 * x' ^ 2 ≤ ‖f 0‖ := by simpa [f] using hl x'
  have hx2' : 0 < x' ^ 2 := by rw [← sq_abs]; positivity
  have hM : ∀ z : ℂ, ‖z‖ = 6 * Y → ‖f z‖ ≤ (8 * Y * |x'|) ^ 2 * Real.exp (C * (7 * Y) ^ σ) :=
    fun z hz => by
      refine (hb _).trans ?_
      have h1 : |(z + x').re| ≤ 6 * Y + |x'| := by
        rw [add_re, ofReal_re]
        exact (abs_add_le _ _).trans (by linarith [abs_re_le_norm z])
      have h2 : |(z + x').im| ≤ 6 * Y := by
        rw [add_im, ofReal_im, add_zero]; exact (abs_im_le_norm z).trans hz.le
      have h3 : 1 + |(z + x').re| ≤ 8 * Y * |x'| := by nlinarith
      gcongr
      linarith
  have hj := jensen_prod df (fun z => by rw [ho]; exact hU _)
    (norm_pos_iff.1 ((by positivity : (0 : ℝ) < 4 * x' ^ 2).trans_le f0)) (by positivity) hM
    (F.map ⟨fun z => z - (x' : ℂ), sub_left_injective⟩)
  rw [Finset.prod_map] at hj
  simp only [Function.Embedding.coeFn_mk, ho, sub_add_cancel] at hj
  have hprod : (2 : ℝ) ^ (∑ z ∈ F, S z) ≤ ∏ z ∈ F, (6 * Y / ‖z - x'‖) ^ (analyticOrderAt U z).toNat := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun z hz => ?_
    rcases Nat.eq_zero_or_pos (analyticOrderAt U z).toNat with h0 | h0
    · have h1 := hS z
      rw [h0] at h1 ⊢
      rw [Nat.le_zero.1 h1, pow_zero, pow_zero]
    have hne : z - x' ≠ 0 := fun h1 => by
      have h2 : z = x' := sub_eq_zero.1 h1
      have h3 : U z ≠ 0 := norm_pos_iff.1 (by rw [h2]; exact (by positivity : (0 : ℝ) < 4 * x' ^ 2).trans_le (hl x'))
      rw [(dU.analyticAt z).analyticOrderAt_eq_zero.2 h3] at h0
      simp at h0
    have h4 : ‖z - x'‖ ≤ 3 * Y := by
      obtain ⟨h5, h6⟩ := hF z hz
      refine (norm_le_abs_re_add_abs_im _).trans ?_
      rw [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero]
      have := abs_sub_le z.re x x'
      rw [abs_sub_comm x x'] at this
      linarith
    have h5 : 2 ≤ 6 * Y / ‖z - x'‖ := by
      rw [le_div_iff₀ (norm_pos_iff.2 hne)]; linarith
    calc (2 : ℝ) ^ S z ≤ 2 ^ (analyticOrderAt U z).toNat := pow_le_pow_right₀ (by norm_num) (hS z)
      _ ≤ _ := by gcongr
  -- the bound for the power of two
  have h6 : (2 : ℝ) ^ (∑ z ∈ F, S z) ≤ Real.exp ((16 + C * 7 ^ σ) * Y ^ σ) := by
    have h7 : 4 * x' ^ 2 * 2 ^ (∑ z ∈ F, S z) ≤
        4 * x' ^ 2 * ((4 * Y) ^ 2 * Real.exp (C * (7 * Y) ^ σ)) := by
      calc _ ≤ ‖f 0‖ * ∏ z ∈ F, (6 * Y / ‖z - x'‖) ^ (analyticOrderAt U z).toNat := by gcongr
        _ ≤ _ := hj
        _ = _ := by rw [mul_pow, sq_abs]; ring
    have h8 := le_of_mul_le_mul_left h7 (by positivity)
    refine h8.trans ?_
    have h9 : (4 * Y) ^ 2 ≤ Real.exp (16 * Y ^ σ) := by
      calc (4 * Y) ^ 2 ≤ Real.exp (4 * Y) ^ 2 := by
            gcongr; linarith [Real.add_one_le_exp (4 * Y)]
        _ = Real.exp (8 * Y) := by rw [← Real.exp_natCast_mul]; push_cast; ring_nf
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    calc _ ≤ Real.exp (16 * Y ^ σ) * Real.exp (C * (7 * Y) ^ σ) := by gcongr
      _ = _ := by rw [Real.mul_rpow (by norm_num) hY0.le, ← Real.exp_add]; ring_nf
  have h10 := Real.log_le_log (by positivity) h6
  rw [Real.log_exp, Real.log_pow] at h10
  have h11 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at this ⊢; linarith
  push_cast at h10
  have h12 : 0 ≤ ∑ z ∈ F, (S z : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  nlinarith

/-- (9.1) for `𝒰`. -/
theorem DecayClass.wU_bound (hδ : 0 < δ) (h : DecayClass δ V) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℂ,
    ‖wU V k‖ ≤ (1 + |k.re|) ^ 2 * Real.exp (C * (1 + |k.im|) ^ rho δ) := by
  obtain ⟨C, hC, hb⟩ := h.bJ_bound hδ
  refine ⟨5 + (2 + 2 * C), by positivity, fun k => ?_⟩
  have h1 := wJ_unit (h.em hδ).ofReal k
  have h2 : wU V k = 4 * k ^ 2 + bJ (cpx V) k * bJ (cpx V) (-k) := by rw [← h1, wU]; ring
  have hX := one_le_rpow_rho hδ k.im
  have hX' := le_rpow_rho hδ k.im
  have h3 := hb k
  have h4 := hb (-k)
  rw [neg_im, abs_neg] at h4
  set X := (1 + |k.im|) ^ rho δ
  have h5 : ‖k‖ ≤ (1 + |k.re|) * (1 + |k.im|) :=
    (norm_le_abs_re_add_abs_im k).trans (by nlinarith [abs_nonneg k.re, abs_nonneg k.im])
  have h6 : (1 + |k.im|) ^ 2 ≤ Real.exp (2 * X) := by
    calc (1 + |k.im|) ^ 2 ≤ Real.exp X ^ 2 := by gcongr; linarith [Real.add_one_le_exp X]
      _ = _ := by rw [← Real.exp_natCast_mul]; norm_num
  have h7 : 1 ≤ (1 + |k.re|) ^ 2 := one_le_pow₀ (by linarith [abs_nonneg k.re])
  calc ‖wU V k‖ ≤ 4 * ‖k‖ ^ 2 + Real.exp (C * X) * Real.exp (C * X) := by
        rw [h2]
        refine (norm_add_le _ _).trans (add_le_add (by simp) ?_)
        rw [norm_mul]; gcongr
    _ ≤ 4 * ((1 + |k.re|) ^ 2 * Real.exp ((2 + 2 * C) * X)) +
        (1 + |k.re|) ^ 2 * Real.exp ((2 + 2 * C) * X) := by
        have h8 : ‖k‖ ^ 2 ≤ (1 + |k.re|) ^ 2 * Real.exp ((2 + 2 * C) * X) := by
          calc ‖k‖ ^ 2 ≤ ((1 + |k.re|) * (1 + |k.im|)) ^ 2 := by gcongr
            _ ≤ (1 + |k.re|) ^ 2 * Real.exp (2 * X) := by rw [mul_pow]; gcongr
            _ ≤ _ := by gcongr; linarith
        have h9 : Real.exp (C * X) * Real.exp (C * X) ≤
            (1 + |k.re|) ^ 2 * Real.exp ((2 + 2 * C) * X) := by
          rw [← Real.exp_add]
          calc _ ≤ 1 * Real.exp ((2 + 2 * C) * X) := by
                rw [one_mul]; exact Real.exp_le_exp.2 (by nlinarith)
            _ ≤ _ := by gcongr
        linarith
    _ = (1 + |k.re|) ^ 2 * (5 * Real.exp ((2 + 2 * C) * X)) := by ring
    _ ≤ _ := by gcongr; exact mul_exp_le (by norm_num) hX

theorem four_sq_le_norm_wU (hV : EM V) (x : ℝ) : 4 * x ^ 2 ≤ ‖wU V x‖ := by
  rw [wU_real, norm_real, Real.norm_of_nonneg (by positivity)]
  exact four_sq_le_norm_wJ hV x

/-- `N_Λ(Y) = O(Y^ρ)` for the full resonance set. -/
theorem rectGrowth_res (hδ : 0 < δ) (h : DecayClass δ V) : RectGrowth (res V) (rho δ) := by
  have hV := h.em hδ
  obtain ⟨C, hC, hb⟩ := h.wU_bound hδ
  refine rectGrowth_of_growth (differentiable_wU hV) (fun z => by rw [wU_order hV]; exact ENat.natCast_ne_top _)
    (one_le_rho hδ) hC hb (four_sq_le_norm_wU hV) fun z => ?_
  rw [wU_order hV, ENat.toNat_natCast]
  rcases eq_or_ne z 0 with rfl | hz
  · rw [res_zero]; exact Nat.zero_le _
  · rw [res_eq hV hz]; exact Nat.le_add_right _ _

end RapidDecay
