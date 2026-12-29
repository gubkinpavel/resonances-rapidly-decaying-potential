module

public import RapidDecay.HalfPlanePoisson
public import RapidDecay.OuterData
public import RapidDecay.WAsym

/-!
# The logarithm of the outer factor

In the upper half-plane `W₁ e^g = 2iz e^φ` with `φ(z) = g(z) + log(1+3i/z) + log(1+4i/z) - log(1+5i/z)`.
If `w = ∏ (z-iκ)/(z+iκ) W₁ e^g` is the Jost function of `V`, then `z φ(z) = iL/2 + O(1/z)`,
`L = ∫ V + 4 ∑ κ`, and the Poisson type formula holds.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

variable {K : Finset ℝ} {g : ℂ → ℂ}

/-- The logarithm of `W₁ e^g / (2iz)`. -/
def phz (g : ℂ → ℂ) (z : ℂ) : ℂ := g z + Complex.log (1 + (3 : ℝ) * I / z) +
  Complex.log (1 + (4 : ℝ) * I / z) - Complex.log (1 + (5 : ℝ) * I / z)

theorem exp_phz (g : ℂ → ℂ) {z : ℂ} (hz : 0 ≤ z.im) (h0 : z ≠ 0) :
    2 * I * z * cexp (phz g z) = W1 z * cexp (g z) := by
  have e : ∀ s : ℝ, 0 < s → cexp (Complex.log (1 + s * I / z)) = (z + s * I) / z ∧
      z + s * I ≠ 0 := fun s hs =>
    ⟨by rw [Complex.exp_log ((continuousOn_mul_log hs).2.2 z hz h0)]; field_simp,
      add_ne_of_im (by linarith)⟩
  obtain ⟨a3, b3⟩ := e 3 (by norm_num)
  obtain ⟨a4, b4⟩ := e 4 (by norm_num)
  obtain ⟨a5, b5⟩ := e 5 (by norm_num)
  rw [phz, Complex.exp_sub, Complex.exp_add, Complex.exp_add, a3, a4, a5, W1]
  push_cast at b3 b4 b5 ⊢
  field_simp

theorem phz_reg {δ : ℝ} (hδ : 0 < δ) (dg : DifferentiableOn ℂ g {k | -δ < k.im}) :
    ContinuousOn (fun z => z * phz g z) {z | 0 ≤ z.im} ∧
      DifferentiableOn ℂ (fun z => z * phz g z) {z | 0 < z.im} := by
  have s1 : {z : ℂ | 0 ≤ z.im} ⊆ {k | -δ < k.im} := fun z (hz : 0 ≤ z.im) =>
    show -δ < z.im by linarith
  have s2 : {z : ℂ | 0 < z.im} ⊆ {k | -δ < k.im} := fun z (hz : 0 < z.im) =>
    show -δ < z.im by linarith
  obtain ⟨c3, d3, -⟩ := continuousOn_mul_log (s := 3) (by norm_num)
  obtain ⟨c4, d4, -⟩ := continuousOn_mul_log (s := 4) (by norm_num)
  obtain ⟨c5, d5, -⟩ := continuousOn_mul_log (s := 5) (by norm_num)
  constructor
  · refine ((((continuousOn_id.mul (dg.continuousOn.mono s1)).add c3).add c4).sub c5).congr
      fun z _ => ?_
    simp only [phz, id, Pi.mul_apply, Pi.add_apply, Pi.sub_apply]; ring
  · exact differentiableOn_id.mul ((((dg.mono s2).add d3).add d4).sub d5)

theorem norm_phz_le {C : ℝ} (hC : ∀ k : ℂ, 0 ≤ k.im → ‖g k‖ ≤ C ∧ ‖k‖ * ‖g k‖ ≤ C) {z : ℂ}
    (hz : 0 ≤ z.im) (hz1 : 10 ≤ ‖z‖) : ‖phz g z‖ ≤ (C + 18) / ‖z‖ := by
  have hz0 : 0 < ‖z‖ := by linarith
  have e : ∀ s : ℝ, 0 < s → s ≤ 5 → ‖Complex.log (1 + s * I / z)‖ ≤ 3 / 2 * (s / ‖z‖) := by
    intro s hs hs5
    have h1 : ‖(s * I / z : ℂ)‖ = s / ‖z‖ := by
      rw [norm_div, norm_mul, norm_I, norm_real, Real.norm_of_nonneg hs.le, mul_one]
    rw [← h1]
    refine norm_log_one_add_half_le_self ?_
    rw [h1, div_le_iff₀ hz0]; linarith
  have a3 := e 3 (by norm_num) (by norm_num)
  have a4 := e 4 (by norm_num) (by norm_num)
  have a5 := e 5 (by norm_num) (by norm_num)
  have a0 : ‖g z‖ ≤ C / ‖z‖ := by rw [le_div_iff₀ hz0, mul_comm]; exact (hC z hz).2
  have t : (C + 18) / ‖z‖ = C / ‖z‖ + 3 / 2 * (3 / ‖z‖) + 3 / 2 * (4 / ‖z‖) + 3 / 2 * (5 / ‖z‖) := by
    ring
  rw [t]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add₃_le).trans ?_) a5)
  linarith

/-- Two terms of the expansion of the Blaschke factor. -/
theorem blaschke_asym (K : Finset ℝ) (hK : ∀ κ ∈ K, 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 0 ≤ z.im → z ≠ 0 →
      ‖numK K z / denK K z - 1 + 2 * I * (∑ κ ∈ K, κ : ℝ) / z‖ ≤ C / ‖z‖ ^ 2 := by
  classical
  induction K using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, fun k _ _ => by simp [numK, denK]⟩
  | insert κ s hκ ih =>
    have hs : ∀ κ' ∈ s, 0 < κ' := fun κ' h' => hK κ' (Finset.mem_insert_of_mem h')
    have h0 := hK κ (Finset.mem_insert_self _ _)
    obtain ⟨C, C0, hC⟩ := ih hs
    obtain ⟨B, B0, hB⟩ := exists_blaschke_bound s hs
    refine ⟨C + 2 * κ * B + 2 * κ ^ 2, by positivity, fun z hz hz0 => ?_⟩
    have h1 := add_ne_of_im (k := z) (s := κ) (by linarith)
    have hn := norm_pos_iff.2 hz0
    have h3 : ‖z‖ ≤ ‖z + κ * I‖ := by
      refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2
      rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
      simp; nlinarith
    set β := numK s z / denK s z
    have e : numK (insert κ s) z / denK (insert κ s) z - 1 +
        2 * I * (∑ κ' ∈ insert κ s, κ' : ℝ) / z =
        (β - 1 + 2 * I * (∑ κ' ∈ s, κ' : ℝ) / z) + (β - 1) * (-(2 * κ * I) / (z + κ * I)) +
          (-(2 * κ ^ 2) / (z * (z + κ * I))) := by
      have h2 : (z - κ * I) / (z + κ * I) = 1 + -(2 * κ * I) / (z + κ * I) := by
        field_simp; ring
      have h4 : -(2 * κ * I) / (z + κ * I) = -(2 * κ * I) / z + -(2 * κ ^ 2) / (z * (z + κ * I)) := by
        field_simp; linear_combination (κ : ℂ) * I_sq
      rw [numK, denK, Finset.prod_insert hκ, Finset.prod_insert hκ, mul_div_mul_comm, h2,
        Finset.sum_insert hκ]
      change (1 + _) * β - 1 + _ = _
      push_cast
      linear_combination h4
    have n2 : ‖-(2 * κ * I : ℂ) / (z + κ * I)‖ ≤ 2 * κ / ‖z‖ := by
      rw [norm_div, norm_neg, norm_mul, norm_mul, norm_I, norm_real, Real.norm_of_nonneg h0.le,
        norm_ofNat, mul_one]
      gcongr
    have n3 : ‖-(2 * κ ^ 2 : ℂ) / (z * (z + κ * I))‖ ≤ 2 * κ ^ 2 / ‖z‖ ^ 2 := by
      rw [norm_div, norm_neg, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg h0.le,
        norm_ofNat, norm_mul, sq ‖z‖]
      gcongr
    have n1 : ‖β - 1‖ ≤ B / ‖z‖ := by
      rw [le_div_iff₀ hn, mul_comm]; exact hB z hz
    rw [e]
    refine (norm_add₃_le).trans ?_
    rw [norm_mul]
    calc _ ≤ C / ‖z‖ ^ 2 + B / ‖z‖ * (2 * κ / ‖z‖) + 2 * κ ^ 2 / ‖z‖ ^ 2 := by
          gcongr; exact hC z hz hz0
      _ = _ := by field_simp

variable {V : ℝ → ℝ}

theorem phz_asym (hV : EM V) (hK : ∀ κ ∈ K, 0 < κ) (hR : OuterRep (wJ (cpx V)) K g) :
    ∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.im → 10 ≤ ‖z‖ →
      ‖z * phz g z - I * ((∫ x, V x) + 4 * ∑ κ ∈ K, κ : ℝ) / 2‖ ≤ C / ‖z‖ := by
  obtain ⟨δ, C, hδ, -, -, hC, hw⟩ := hR
  obtain ⟨C₁, h₁⟩ := wJ_asym2 hV.ofReal
  obtain ⟨C₂, C₂0, h₂⟩ := blaschke_asym K hK
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 le_rfl).1
  set s := ∑ κ ∈ K, κ
  set v := ∫ x, V x
  set A := C + 18
  have hs : 0 ≤ s := Finset.sum_nonneg fun κ h => (hK κ h).le
  set D := A * Real.exp A
  refine ⟨(C₁ + 4 * s * D + 2 * C₂ * (1 + D) + 2 * (A ^ 2 * Real.exp A)) / 2, fun z hz hz1 => ?_⟩
  have hn : 0 < ‖z‖ := by linarith
  have h0 : z ≠ 0 := norm_pos_iff.1 hn
  have b1 := h₁ z hz (by linarith)
  have b2 := h₂ z hz h0
  have b3 := norm_phz_le hC hz hz1
  set φ := phz g z
  set β := numK K z / denK K z
  have b3' : ‖φ‖ ≤ A := b3.trans (div_le_self (by positivity) (by linarith))
  have b4 : ‖cexp φ - 1‖ ≤ D / ‖z‖ := by
    have h3 : ‖cexp φ - 1‖ ≤ ‖φ‖ * Real.exp ‖φ‖ := by
      simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp φ 1
    calc _ ≤ A / ‖z‖ * Real.exp A := h3.trans (by gcongr)
      _ = _ := by ring
  have b5 : ‖cexp φ - 1 - φ‖ ≤ A ^ 2 * Real.exp A / ‖z‖ ^ 2 := by
    have h3 : ‖cexp φ - 1 - φ‖ ≤ ‖φ‖ ^ 2 * Real.exp ‖φ‖ := by
      simpa [Finset.sum_range_succ, sub_sub] using Complex.norm_exp_sub_sum_le_norm_mul_exp φ 2
    calc _ ≤ (A / ‖z‖) ^ 2 * Real.exp A := h3.trans (by gcongr)
      _ = _ := by ring
  have hw' : wJ (cpx V) z = β * (2 * I * z * cexp φ) := by
    rw [hw z (by linarith), exp_phz g hz h0]
  have hv : ∫ x, (cpx V) x = (v : ℂ) := integral_ofReal
  rw [hw', hv] at b1
  have e : z * φ - I * (v + 4 * s : ℝ) / 2 = -I / 2 *
      ((β * (2 * I * z * cexp φ) - 2 * I * z + v) - 4 * s * (cexp φ - 1) -
        2 * I * z * ((β - 1 + 2 * I * s / z) * (1 + (cexp φ - 1))) -
        2 * I * z * (cexp φ - 1 - φ)) := by
    push_cast
    field_simp
    linear_combination (2 * z * φ - 4 * I * s * cexp φ) * I_sq
  have t : (C₁ + 4 * s * D + 2 * C₂ * (1 + D) + 2 * (A ^ 2 * Real.exp A)) / 2 / ‖z‖ =
      1 / 2 * (C₁ / ‖z‖ + 4 * s * (D / ‖z‖) + 2 * ‖z‖ * (C₂ / ‖z‖ ^ 2 * (1 + D)) +
        2 * ‖z‖ * (A ^ 2 * Real.exp A / ‖z‖ ^ 2)) := by field_simp
  have hD : 0 ≤ D := by positivity
  have n0 : ‖-I / 2‖ = 1 / 2 := by simp
  have nz : ‖2 * I * z‖ = 2 * ‖z‖ := by simp
  have m1 : ‖(4 * s : ℂ) * (cexp φ - 1)‖ ≤ 4 * s * (D / ‖z‖) := by
    rw [norm_mul, norm_mul, norm_ofNat, norm_real, Real.norm_of_nonneg hs]; gcongr
  have m2 : ‖2 * I * z * ((β - 1 + 2 * I * s / z) * (1 + (cexp φ - 1)))‖ ≤
      2 * ‖z‖ * (C₂ / ‖z‖ ^ 2 * (1 + D)) := by
    rw [norm_mul, nz, norm_mul]
    gcongr
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]
    gcongr
    exact b4.trans (div_le_self hD (by linarith))
  have m3 : ‖2 * I * z * (cexp φ - 1 - φ)‖ ≤ 2 * ‖z‖ * (A ^ 2 * Real.exp A / ‖z‖ ^ 2) := by
    rw [norm_mul, nz]; gcongr
  rw [e, norm_mul, n0, t]
  gcongr
  exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add b1 m1)) m2)) m3)

/-- The Poisson type formula for the outer factor. -/
theorem phz_poisson (hV : EM V) (hK : ∀ κ ∈ K, 0 < κ) (hR : OuterRep (wJ (cpx V)) K g) {y : ℝ}
    (hy : 0 < y) : ∫ u : ℝ, u ^ 2 * (phz g u).re * (u ^ 2 + y ^ 2)⁻¹ =
      Real.pi * (((∫ x, V x) + 4 * ∑ κ ∈ K, κ) / 2 - y * (phz g (y * I)).re) := by
  obtain ⟨C, hC⟩ := phz_asym hV hK hR
  obtain ⟨δ, -, hδ, dg, -, -, -⟩ := hR
  obtain ⟨c1, d1⟩ := phz_reg hδ dg
  set L := (∫ x, V x) + 4 * ∑ κ ∈ K, κ
  set H : ℂ → ℂ := fun z => z * (z * phz g z - I * (L : ℝ) / 2)
  have cH : ContinuousOn H {z | 0 ≤ z.im} := continuousOn_id.mul (c1.sub continuousOn_const)
  have dH : DifferentiableOn ℂ H {z | 0 < z.im} :=
    differentiableOn_id.mul (d1.sub (differentiableOn_const _))
  obtain ⟨M₁, hM₁⟩ : ∃ M₁, ∀ z ∈ Metric.closedBall (0 : ℂ) 10 ∩ {z | 0 ≤ z.im}, ‖H z‖ ≤ M₁ :=
    ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_im))
      |>.exists_bound_of_continuousOn (cH.mono inter_subset_right)
  have hM : ∀ z : ℂ, 0 ≤ z.im → ‖H z‖ ≤ max M₁ C := fun z hz => by
    rcases le_total ‖z‖ 10 with h | h
    · exact (hM₁ z ⟨by simpa using h, hz⟩).trans (le_max_left _ _)
    · have := hC z hz h
      rw [le_div_iff₀ (by linarith)] at this
      simp only [H]
      rw [norm_mul, mul_comm]
      exact this.trans (le_max_right _ _)
  have key := congrArg re (cauchy_im cH dH hM hy)
  have i2 : Integrable fun u : ℝ => H u * ((u ^ 2 + y ^ 2)⁻¹ : ℝ) := by
    have Hc : Continuous fun u : ℝ => H u := cH.comp_continuous continuous_ofReal fun u => by simp
    refine ((integrable_inv_sq_add hy).1.const_mul (max M₁ C)).mono' (Hc.aestronglyMeasurable.mul
      (continuous_ofReal.measurable.comp (by fun_prop)).aestronglyMeasurable)
      (Eventually.of_forall fun u => ?_)
    rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
    gcongr; exact hM _ (by simp)
  have e1 : (∫ u : ℝ, H u * ((u ^ 2 + y ^ 2)⁻¹ : ℝ)).re =
      ∫ u : ℝ, u ^ 2 * (phz g u).re * (u ^ 2 + y ^ 2)⁻¹ := by
    have := integral_re i2
    refine Eq.trans this.symm ?_
    congr 1; ext u
    have : (H u).re = u ^ 2 * (phz g u).re := by
      simp only [H]; rw [re_ofReal_mul, sub_re, re_ofReal_mul]
      have : (I * (L : ℂ) / 2).re = 0 := by simp
      rw [this]; ring
    rw [← this]
    exact re_mul_ofReal _ _
  rw [e1, re_mul_ofReal] at key
  rw [key]
  have : (H (y * I)).re = y * (L / 2 - y * (phz g (y * I)).re) := by
    have e2 : H (y * I) = ((y * (L / 2) : ℝ) : ℂ) - ((y ^ 2 : ℝ) : ℂ) * phz g (y * I) := by
      simp only [H]; push_cast
      linear_combination ((y : ℂ) ^ 2 * phz g (y * I) - y * L / 2) * I_sq
    rw [e2, sub_re, ofReal_re, re_ofReal_mul]; ring
  rw [this]; field_simp

end RapidDecay
