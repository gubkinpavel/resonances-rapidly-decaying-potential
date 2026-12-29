module

public import RapidDecay.SubsetPoisson

/-!
# Subsets of resonance sets: necessity for compact support, and the criteria
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Complex Set Topology Metric
open scoped ComplexConjugate ENNReal

namespace RapidDecay

variable {S : ℂ → ℕ} {V : ℝ → ℝ} {δ : ℝ}

/-- The Poisson sums far from the origin. -/
theorem CompactClass.poisson_far (hV : CompactClass V) {c : ℝ} (hc : 0 < c)
    (hd : ∀ z, S z ≠ 0 → c ≤ -z.im) (h : S ≤ res V) : ∃ X M : ℝ, 1 ≤ X ∧
      ∀ (x : ℝ), X ≤ |x| → ∀ G : Finset ℂ, (∀ ζ ∈ G, S ζ ≠ 0) →
        ∑ ζ ∈ G, (S ζ : ℝ) * poisK ζ x ≤ M := by
  have hem := hV.em
  obtain ⟨C, hC, hb⟩ := hV.wJ_bound
  simp only [Real.rpow_one] at hb
  obtain ⟨g, G₀, B, dg, G0, B0, hg1, hg2, hgI⟩ := exists_damping
  have gI : 0 < ‖g I‖ := norm_pos_iff.2 hgI
  set w := wJ (cpx V) with hw
  have dw : Differentiable ℂ w := differentiable_wJ hem.ofReal
  set C1 := Real.exp (C * 2) with hC1
  have C11 : 1 ≤ C1 := Real.one_le_exp (by positivity)
  set Q := G₀ * (2 + C1 + 2) * Real.exp (C + 2) / ‖g I‖ with hQ
  refine ⟨C1, (2 + 2 / c ^ 2) * Q ^ 2, C11, fun x hx G hG => ?_⟩
  have x1 : 1 ≤ |x| := C11.trans hx
  -- the function
  set f : ℂ → ℂ := fun k => w (-k) * g (k - -x) with hf
  have dwn : Differentiable ℂ fun k => w (-k) := dw.comp differentiable_neg
  have dgs : Differentiable ℂ fun k => g (k - -x) := dg.comp (differentiable_id.sub_const _)
  have df : Differentiable ℂ f := dwn.mul dgs
  have wb : ∀ k, ‖w k‖ ≤ 2 * ‖k‖ + Real.exp (C * (1 + max 0 (-k.im))) := fun k => by
    calc ‖w k‖ = ‖2 * I * k + (w k - 2 * I * k)‖ := by congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (le_of_eq (by simp)) (hb k))
  have hr : ∀ u : ℝ, ‖f u‖ ≤ G₀ * (2 * |x| + C1 + 2) := fun u => by
    have h1 := wb (-u)
    rw [norm_neg, norm_real, Real.norm_eq_abs, neg_im, ofReal_im, neg_zero, neg_zero, max_self,
      add_zero, mul_one] at h1
    have h2 := hg1 (u - -x)
    push_cast at h2
    have h3 : Real.exp C ≤ C1 := Real.exp_le_exp.2 (by linarith)
    have h4 : |u| ≤ |x| + |u - -x| := by
      calc |u| = |-x + (u - -x)| := by congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (by rw [abs_neg])
    set v := |u - -x|
    have v0 : 0 ≤ v := abs_nonneg _
    have h5 : ‖w (-(u : ℂ))‖ ≤ (2 * |x| + C1 + 2) * (1 + v) := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * |x| + C1) v0]
    calc ‖f u‖ = ‖w (-(u : ℂ))‖ * ‖g (u - -x)‖ := norm_mul _ _
      _ ≤ (2 * |x| + C1 + 2) * (1 + v) * ‖g (u - -x)‖ :=
          mul_le_mul_of_nonneg_right h5 (norm_nonneg _)
      _ = (2 * |x| + C1 + 2) * (‖g (u - -x)‖ * (1 + v)) := by ring
      _ ≤ (2 * |x| + C1 + 2) * G₀ := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  have hgr : ∀ k : ℂ, 0 ≤ k.im →
      ‖f k‖ ≤ (2 + Real.exp C) * (B * Real.exp |x|) * Real.exp ((C + 2) * ‖k‖) := fun k _ => by
    have n0 := norm_nonneg k
    have h1 : ‖w (-k)‖ ≤ (2 + Real.exp C) * Real.exp ((C + 1) * ‖k‖) := by
      refine (wb (-k)).trans ?_
      rw [norm_neg, neg_im, neg_neg]
      have h2 : max 0 k.im ≤ ‖k‖ := max_le n0 ((le_abs_self _).trans (abs_im_le_norm k))
      have h3 : ‖k‖ ≤ Real.exp ((C + 1) * ‖k‖) := by
        refine le_trans ?_ (Real.add_one_le_exp _); nlinarith
      have h4 : Real.exp (C * (1 + max 0 k.im)) ≤ Real.exp C * Real.exp ((C + 1) * ‖k‖) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left h2 hC])
      linarith
    have h5 : ‖g (k - -x)‖ ≤ B * Real.exp |x| * Real.exp ‖k‖ := by
      refine (hg2 _).trans ?_
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) B0
      refine (norm_sub_le _ _).trans ?_
      rw [norm_neg, norm_real, Real.norm_eq_abs, add_comm]
    calc ‖f k‖ = ‖w (-k)‖ * ‖g (k - -x)‖ := norm_mul _ _
      _ ≤ (2 + Real.exp C) * Real.exp ((C + 1) * ‖k‖) * (B * Real.exp |x| * Real.exp ‖k‖) :=
          mul_le_mul h1 h5 (norm_nonneg _) (by positivity)
      _ = (2 + Real.exp C) * (B * Real.exp |x|) * (Real.exp ((C + 1) * ‖k‖) * Real.exp ‖k‖) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  -- the lower bound at the point `-x + i`
  have hp : |x| * ‖g I‖ ≤ ‖f ((-x : ℝ) + I)‖ := by
    have e : ((-x : ℝ) + I : ℂ) - -x = I := by push_cast; ring
    have e2 : ‖f ((-x : ℝ) + I)‖ = ‖w (-((-x : ℝ) + I))‖ * ‖g I‖ := by
      rw [hf]; simp only; rw [norm_mul, e]
    rw [e2]
    refine mul_le_mul_of_nonneg_right ?_ gI.le
    have h1 := hb (-((-x : ℝ) + I))
    have h2 : max 0 (-(-((-x : ℝ) + I : ℂ)).im) = 1 := by simp
    rw [h2, show C * (1 + 1) = C * 2 by ring] at h1
    have h3 : |x| ≤ ‖-((-x : ℝ) + I : ℂ)‖ := by
      refine le_trans (le_of_eq ?_) (abs_re_le_norm _); simp
    have h4 : 2 * ‖-((-x : ℝ) + I : ℂ)‖ ≤ ‖w (-((-x : ℝ) + I))‖ +
        ‖w (-((-x : ℝ) + I)) - 2 * I * (-((-x : ℝ) + I))‖ := by
      calc 2 * ‖-((-x : ℝ) + I : ℂ)‖ = ‖2 * I * (-((-x : ℝ) + I : ℂ))‖ := by
            rw [norm_mul, norm_mul, norm_I, norm_ofNat, mul_one]
        _ = ‖w (-((-x : ℝ) + I)) - (w (-((-x : ℝ) + I)) - 2 * I * (-((-x : ℝ) + I)))‖ := by
            congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    linarith
  have fp : f ((-x : ℝ) + I) ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) hp)
  have hQ' : G₀ * (2 * |x| + C1 + 2) * Real.exp (C + 2) ≤ Q * ‖f ((-x : ℝ) + I)‖ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hp (by positivity))
    have e : Q * (|x| * ‖g I‖) = G₀ * ((2 + C1 + 2) * |x|) * Real.exp (C + 2) := by
      rw [hQ]; field_simp
    rw [e]
    gcongr
    nlinarith
  have wz : ∀ ζ ∈ G, w ζ = 0 := fun ζ hζ => by
    have h1 : res V ζ ≠ 0 := fun h0 => hG ζ hζ (Nat.le_zero.1 (h0 ▸ h ζ))
    have h0 : ζ ≠ 0 := by rintro rfl; exact h1 (res_zero V)
    by_contra h2; exact h1 ((res_eq_zero_iff hem h0).2 h2)
  have key := sum_of_blaschke (S := fun z => S (-z)) df hc (by positivity : 0 ≤ C + 2)
    (by positivity) hgr hr fp hQ' (G.map (Equiv.neg ℂ).toEmbedding) (fun z hz => ?_)
    (fun z hz => ?_) (fun z hz => ?_)
  · rw [Finset.sum_map] at key
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun ζ _ => ?_)) key
    simp only [Equiv.coe_toEmbedding, Equiv.neg_apply, neg_neg, poisK, neg_im, neg_re, abs_neg,
      neg_sq]
    rw [show (-x - -ζ.re) ^ 2 = (x - ζ.re) ^ 2 by ring]
  all_goals
    obtain ⟨ζ, hζ, rfl⟩ := Finset.mem_map.1 hz
    simp only [Equiv.coe_toEmbedding, Equiv.neg_apply]
  · rw [neg_im]; exact hd ζ (hG ζ hζ)
  · rw [neg_neg]
    have h0 : ζ ≠ 0 := by
      rintro rfl; have := hd 0 (hG 0 hζ); simp at this; linarith
    refine (h ζ).trans ?_
    rw [res_eq hem h0]
    refine ENat.toNat_le_toNat ?_ (order_ne_top df fp _)
    rw [hf, show (fun k => w (-k) * g (k - -x)) = (fun k => w (-k)) * fun k => g (k - -x) from rfl,
      analyticOrderAt_mul (dwn.analyticAt _) (dgs.analyticAt _), analyticOrderAt_comp_neg, neg_neg]
    exact le_self_add
  · rw [hf]; simp only; rw [neg_neg, wz ζ hζ, zero_mul]

/-- **Theorem 1.1**, necessity, with eigenvalues. -/
theorem subset_compact_nec (hV : CompactClass V) (hS : InLowerHalfPlane S) (h : S ≤ res V) :
    PoissonBounded S ∧ LogDepth S 1 := by
  have hL := hV.logDepth hS h
  refine ⟨?_, hL⟩
  obtain ⟨c, hc, hd⟩ := hL
  have hd' : ∀ z, S z ≠ 0 → c ≤ -z.im := fun z hz => by
    have h1 := hd z hz
    rw [abs_of_neg (hS z hz), Real.rpow_one] at h1
    have : 1 ≤ Real.log (Real.exp 1 + ‖z‖) := by
      rw [Real.le_log_iff_exp_le (by positivity)]; linarith [norm_nonneg z]
    nlinarith
  obtain ⟨X, M, X1, hM⟩ := hV.poisson_far hc hd' h
  classical
  -- only the points of the multiset matter
  have red : ∀ (G : Finset ℂ) (x : ℝ), ∑ ζ ∈ G, (S ζ : ℝ) * poisK ζ x =
      ∑ ζ ∈ G with S ζ ≠ 0, (S ζ : ℝ) * poisK ζ x := fun G x => by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ζ _ => ?_
    split_ifs with h1
    · rfl
    · rw [not_not.1 h1]; simp
  set K := 2 + 8 * X ^ 2 / c ^ 2 with hK
  have K1 : 1 ≤ K := by
    have : 0 ≤ 8 * X ^ 2 / c ^ 2 := by positivity
    linarith
  have M0 : 0 ≤ M := by simpa using hM X (le_abs_self X) ∅ (by simp)
  rw [poissonBounded_iff]
  refine ⟨K * M, fun G x => ?_⟩
  rw [red]
  have hG : ∀ ζ ∈ ({ζ ∈ G | S ζ ≠ 0} : Finset ℂ), S ζ ≠ 0 := fun ζ hζ => (Finset.mem_filter.1 hζ).2
  rcases le_total X |x| with hx | hx
  · exact (hM x hx _ hG).trans (le_mul_of_one_le_left M0 K1)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (hM X (le_abs_self X) _ hG) (by linarith))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ζ hζ => ?_
    have h1 := hd' ζ (hG ζ hζ)
    have z0 : ζ.im ≠ 0 := by intro h2; rw [h2] at h1; linarith
    have h2 : c ^ 2 ≤ ζ.im ^ 2 := by
      rw [← neg_sq ζ.im]; exact pow_le_pow_left₀ hc.le h1 2
    have h3 : (X - ζ.re) ^ 2 + ζ.im ^ 2 ≤ K * ((x - ζ.re) ^ 2 + ζ.im ^ 2) := by
      have h4 : 8 * X ^ 2 ≤ 8 * X ^ 2 / c ^ 2 * ζ.im ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
      have h5 : 0 ≤ 8 * X ^ 2 / c ^ 2 * (x - ζ.re) ^ 2 := by positivity
      have h6 : (X - x) ^ 2 ≤ 4 * X ^ 2 := by
        obtain ⟨h7, h8⟩ := abs_le.1 hx
        nlinarith
      nlinarith [sq_nonneg ((x - ζ.re) - (X - x))]
    have h4 : poisK ζ x ≤ K * poisK ζ X := by
      rw [poisK, poisK, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      calc _ ≤ |ζ.im| * (K * ((x - ζ.re) ^ 2 + ζ.im ^ 2)) :=
            mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
        _ = _ := by ring
    calc _ ≤ (S ζ : ℝ) * (K * poisK ζ X) := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)
      _ = _ := by ring

/-- **Theorem 1.1**. -/
theorem subset_compact_iff' (hS : InLowerHalfPlane S) :
    (∃ V : ℝ → ℝ, CompactClass V ∧ NoEigenvalues V ∧ S ≤ res V) ↔
      PoissonBounded S ∧ LogDepth S 1 :=
  ⟨fun ⟨_, h1, _, h2⟩ => subset_compact_nec h1 hS h2, fun h => subset_compact_suff hS h.1 h.2⟩

/-- **Theorem 1.4**. -/
theorem subset_decay_iff' (hδ : 0 < δ) (hS : InLowerHalfPlane S) :
    (∃ V : ℝ → ℝ, DecayClass δ V ∧ NoEigenvalues V ∧ S ≤ res V) ↔
      LogDepth S (1 / rho δ) ∧ RectGrowth S (rho δ) :=
  ⟨fun ⟨_, h1, _, h2⟩ => subset_decay_nec hδ h1 hS h2, fun h =>
    let ⟨V, _, h1, _, h2, h3⟩ := subset_decay_continuous' hδ hS h.1 h.2
    ⟨V, h1, h2, h3⟩⟩

/-- **Appendix A** for Theorems 1.1 and 1.4. -/
theorem subset_iff_eigen' (hS : InLowerHalfPlane S) :
    ((∃ V : ℝ → ℝ, CompactClass V ∧ S ≤ res V) ↔ PoissonBounded S ∧ LogDepth S 1) ∧
    ∀ δ : ℝ, 0 < δ → ((∃ V : ℝ → ℝ, DecayClass δ V ∧ S ≤ res V) ↔
      LogDepth S (1 / rho δ) ∧ RectGrowth S (rho δ)) :=
  ⟨⟨fun ⟨_, h1, h2⟩ => subset_compact_nec h1 hS h2, fun h =>
    let ⟨V, h1, _, h2⟩ := (subset_compact_iff' hS).2 h
    ⟨V, h1, h2⟩⟩, fun _ hδ => ⟨fun ⟨_, h1, h2⟩ => subset_decay_nec hδ h1 hS h2, fun h =>
    let ⟨V, h1, _, h2⟩ := (subset_decay_iff' hδ hS).2 h
    ⟨V, h1, h2⟩⟩⟩

end RapidDecay
