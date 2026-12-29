module

public import RapidDecay.TypeCount
public import RapidDecay.HalfPlaneZeros
public import RapidDecay.GenusOneLower
public import RapidDecay.PolyStrip
public import RapidDecay.Support
public import RapidDecay.Growth
public import RapidDecay.Necessity

/-!
# Exponential type of the Jost function implies compact support

Let `F(k) = b(k) = -2ikB(k)`. If `w` has exponential type, then so has `F(k)F(-k) = w(k)w(-k) - 4k²`, and
it is bounded on the real axis. Therefore the zeros of `F` satisfy the Blaschke condition, and their
canonical product `Π` of genus one has exponential type. In the factorization `F = k^l e^P Π` the even part
of `P` is constant and the odd part is imaginary on the real axis. If the degree of `P` were at least three,
then `F` would be unbounded in the strip `|Im k| ≤ 2`, because `|Π|` is not small there. This contradicts
the bound (2.7) for potentials of the class `𝒲_δ`. Thus `F` has exponential type.
-/

@[expose] public section

noncomputable section

open Filter Topology Complex Set MeasureTheory
open scoped ComplexConjugate

namespace RapidDecay

variable {V : ℝ → ℝ} {δ : ℝ}

/-- The nonzero zeros of an entire function. -/
def zer (F : ℂ → ℂ) (z : ℂ) : ℕ := if z = 0 then 0 else (analyticOrderAt F z).toNat

theorem zer_zero (F : ℂ → ℂ) : zer F 0 = 0 := by simp [zer]

/-- An entire function `F` with `F(-conj k) = conj F(k)` such that `F(k)F(-k)` has exponential type and is
bounded on the real axis. -/
structure SqType (F : ℂ → ℂ) : Prop where
  dF : Differentiable ℂ F
  ord : ∀ z, analyticOrderAt F z ≠ ⊤
  symm : ∀ k, F (-conj k) = conj (F k)
  type : ExpGrowth (fun k => F k * F (-k)) 1
  bdd : ∃ M : ℝ, ∀ u : ℝ, ‖F u * F (-u)‖ ≤ M

namespace SqType

variable {F : ℂ → ℂ}

theorem dH (h : SqType F) : Differentiable ℂ fun k => F k * F (-k) :=
  h.dF.mul (h.dF.comp differentiable_neg)

theorem ordH (h : SqType F) (z : ℂ) : analyticOrderAt (fun k => F k * F (-k)) z =
    ((analyticOrderAt F z).toNat + (analyticOrderAt F (-z)).toNat : ℕ) := by
  have e : (fun k => F k * F (-k)) = F * fun k => F (-k) := rfl
  rw [e, analyticOrderAt_mul (h.dF.analyticAt z) ((show Differentiable ℂ fun k => F (-k) from
    h.dF.comp differentiable_neg).analyticAt z), analyticOrderAt_comp_neg, Nat.cast_add,
    ENat.natCast_toNat (h.ord _), ENat.natCast_toNat (h.ord _)]

theorem zer_symm (h : SqType F) : IsSymmetric (zer F) := fun z => by
  unfold zer
  rw [analyticOrderAt_symm h.dF h.symm z]
  simp

theorem discGrowth (h : SqType F) : DiscGrowth (zer F) 1 := by
  refine discGrowth_of_expGrowth h.dH (fun z => by rw [h.ordH]; exact ENat.natCast_ne_top _)
    zero_le_one h.type (zer_zero F) fun z hz => ?_
  rw [h.ordH, ENat.toNat_natCast, zer, ite_eq_right hz]
  exact Nat.le_add_right _ _

theorem blaschke (h : SqType F) :
    Summable fun z : ℂ => (zer F z : ℝ) * (|z.im| / ‖z‖ ^ 2) := by
  obtain ⟨C, hC, hg⟩ := h.type
  obtain ⟨M, hM⟩ := h.bdd
  have hfin := h.discGrowth.finite 1
  have hg' : ∀ k : ℂ, 0 ≤ k.im → ‖F k * F (-k)‖ ≤ Real.exp C * Real.exp (C * ‖k‖) := fun k _ => by
    refine (hg k).trans (le_of_eq ?_)
    rw [Real.rpow_one, ← Real.exp_add]; ring_nf
  have key : ∀ T : ℂ → ℕ, (∀ z, 0 < z.im → T z ≤ (analyticOrderAt F z).toNat +
      (analyticOrderAt F (-z)).toNat) → {z : ℂ | ‖z‖ ≤ 1 ∧ T z ≠ 0}.Finite →
      Summable fun z : ℂ => ((if 0 < z.im then T z else 0 : ℕ) : ℝ) * (z.im / ‖z‖ ^ 2) :=
    fun T hT hf => summable_upper_zeros h.dH (fun z => by rw [h.ordH]; exact ENat.natCast_ne_top _)
      hC (Real.exp_pos C).le hg' hM (fun z => by
        split_ifs with h1
        · rw [h.ordH, ENat.toNat_natCast]; exact hT z h1
        · exact Nat.zero_le _) (fun z hz => by by_contra h1; simp [h1] at hz)
      (hf.subset fun z hz => ⟨hz.1, fun h1 => hz.2 (by simp [h1])⟩)
  have hz0 : ∀ z : ℂ, 0 < z.im → z ≠ 0 := fun z hz h1 => by simp [h1] at hz
  have h1 := key (zer F) (fun z hz => by
    rw [zer, ite_eq_right (hz0 z hz)]; exact Nat.le_add_right _ _) hfin
  have h2 := key (fun z => zer F (-z)) (fun z hz => by
    rw [zer, ite_eq_right (neg_ne_zero.2 (hz0 z hz))]; exact Nat.le_add_left _ _)
    ((hfin.preimage neg_injective.injOn).subset fun z hz => ⟨by simpa using hz.1, hz.2⟩)
  refine (h1.add ((Equiv.neg ℂ).summable_iff.2 h2)).congr fun z => ?_
  simp only [Function.comp_apply, Equiv.neg_apply, neg_im, neg_neg, norm_neg]
  rcases lt_trichotomy z.im 0 with h3 | h3 | h3
  · simp [h3, h3.not_gt, abs_of_neg h3]
  · simp [h3]
  · simp [h3, h3.not_gt, abs_of_pos h3]

theorem invSum_bound (h : SqType F) : ∃ β : ℝ, 0 ≤ β ∧ ∀ r, ‖invSum (zer F) r‖ ≤ β := by
  have hs : GenSum 1 1 (zer F) := h.discGrowth.genSum zero_le_one (by norm_num)
  have hB := h.blaschke
  refine ⟨∑' z : ℂ, (zer F z : ℝ) * (|z.im| / ‖z‖ ^ 2), tsum_nonneg fun z => by positivity,
    fun r => ?_⟩
  have h1 := invSum_re h.zer_symm r
  have h2 : ‖invSum (zer F) r‖ = |(invSum (zer F) r).im| := by
    have : invSum (zer F) r = ((invSum (zer F) r).im : ℂ) * I := Complex.ext (by simp [h1]) (by simp)
    conv_lhs => rw [this]
    rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
  rw [h2, invSum_im hs, ← Real.norm_eq_abs]
  refine tsum_of_norm_bounded hB.hasSum fun z => ?_
  split_ifs
  · rw [norm_mul, norm_div, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (show (0 : ℝ) ≤ zer F z from Nat.cast_nonneg _), abs_of_nonneg (sq_nonneg ‖z‖)]
  · rw [norm_zero]; positivity

theorem prod_growth (h : SqType F) : ExpGrowth (genProd 1 1 (zer F)) 1 := by
  have hs : GenSum 1 1 (zer F) := h.discGrowth.genSum zero_le_one (by norm_num)
  obtain ⟨c, hc, hcount⟩ := h.discGrowth.linear (zer_zero F)
  obtain ⟨β, hβ, hb⟩ := h.invSum_bound
  refine ⟨β + 40 * c, by positivity, fun k => ?_⟩
  rw [Real.rpow_one]
  rcases eq_or_ne k 0 with rfl | hk
  · rw [genProd_zero one_ne_zero, norm_one]; exact Real.one_le_exp (by positivity)
  have hk0 := norm_pos_iff.2 hk
  refine (norm_genProd_one_le hs hk (summable_logSum hc hcount hk0)).trans (Real.exp_le_exp.2 ?_)
  have h1 := logSum_le hc hcount hk0
  have h2 : (k * invSum (zer F) ‖k‖).re ≤ ‖k‖ * β := (re_le_norm _).trans (by
    rw [norm_mul]; gcongr; exact hb _)
  nlinarith

/-- The factorization of `F` and the properties of the polynomial. -/
theorem factor (h : SqType F) {a : ℝ} (ha : ExpGrowth F a) :
    ∃ (l : ℕ) (P : Polynomial ℂ), (∀ k, F k = k ^ l * genProd 1 1 (zer F) k * cexp (P.eval k)) ∧
      (∀ j, 2 ≤ j → Even j → P.coeff j = 0) ∧ ∀ j, Odd j → (P.coeff j).re = 0 := by
  have hs : GenSum 1 1 (zer F) := h.discGrowth.genSum zero_le_one (by norm_num)
  set l := (analyticOrderAt F 0).toNat
  set G : ℂ → ℂ := fun k => k ^ l * genProd 1 1 (zer F) k
  have dG : Differentiable ℂ G := (differentiable_id.pow l).mul hs.differentiable
  have hG : ∀ z, analyticOrderAt F z = analyticOrderAt G z := fun z => by
    have e : G = (fun k : ℂ => k ^ l) * genProd 1 1 (zer F) := rfl
    rw [e, analyticOrderAt_mul (by fun_prop) (hs.differentiable.analyticAt z),
      analyticOrderAt_pow_zero, genProd_one_order hs (zer_zero F), zer]
    split_ifs with hz
    · subst hz; rw [Nat.cast_zero, add_zero, ENat.natCast_toNat (h.ord 0)]
    · rw [zero_add, ENat.natCast_toNat (h.ord z)]
  have hG0 : ∀ z, analyticOrderAt G z ≠ ⊤ := fun z => by rw [← hG]; exact h.ord z
  have gG : ExpGrowth G 1 := by
    have h1 := (expGrowth_msProd (Multiset.replicate l 0)).mul h.prod_growth
    refine (funext fun k => ?_ : (fun k => msProd (Multiset.replicate l 0) k *
      genProd 1 1 (zer F) k) = G) ▸ h1
    simp [G, msProd]
  obtain ⟨P, -, hP⟩ := exp_poly_of_orders h.dF dG hG0 hG (b := max a 1) (by positivity)
    (ha.mono (le_max_left _ _)) (gG.mono (le_max_right _ _))
  refine ⟨l, P, hP, ?_, ?_⟩
  · -- the product `F(k)F(-k)`
    set G₂ : ℂ → ℂ := fun k => G k * G (-k)
    have dG₂ : Differentiable ℂ G₂ := dG.mul (dG.comp differentiable_neg)
    have hG₂ : ∀ z, analyticOrderAt (fun k => F k * F (-k)) z = analyticOrderAt G₂ z := fun z => by
      have e : (fun k => F k * F (-k)) = F * fun k => F (-k) := rfl
      have e' : G₂ = G * fun k => G (-k) := rfl
      rw [e, e', analyticOrderAt_mul (h.dF.analyticAt z) ((show Differentiable ℂ fun k => F (-k) from
        h.dF.comp differentiable_neg).analyticAt z), analyticOrderAt_mul (dG.analyticAt z)
        ((show Differentiable ℂ fun k => G (-k) from dG.comp differentiable_neg).analyticAt z),
        analyticOrderAt_comp_neg, analyticOrderAt_comp_neg, hG, hG]
    have h0 : ∀ z, analyticOrderAt G₂ z ≠ ⊤ := fun z => by
      rw [← hG₂, h.ordH]; exact ENat.natCast_ne_top _
    have gG₂ : ExpGrowth G₂ 1 := by
      refine gG.mul ?_
      obtain ⟨C, hC, h1⟩ := gG
      exact ⟨C, hC, fun k => by simpa using h1 (-k)⟩
    obtain ⟨P', hP'd, hP'⟩ := exp_poly_of_orders h.dH dG₂ h0 hG₂ zero_le_one h.type gG₂
    rw [Nat.floor_one] at hP'd
    intro j hj hje
    have h1 := coeff_eq_of_exp_eq (A := P + P.comp (-Polynomial.X)) (B := P') dG₂ h0
      (fun k hk => by
        have h2 := hP' k
        rw [hP, hP] at h2
        refine mul_left_cancel₀ hk ?_
        rw [← h2, Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X,
          Complex.exp_add]
        simp only [G₂]; ring) (j := j) (by omega)
    have h2 : (P.comp (-Polynomial.X)).coeff j = P.coeff j * (-1) ^ j := by
      have := Polynomial.comp_C_mul_X_coeff (p := P) (r := -1) (n := j)
      rwa [Polynomial.C_neg, Polynomial.C_1, neg_one_mul] at this
    rw [Polynomial.coeff_add, h2, hje.neg_one_pow, mul_one,
      Polynomial.coeff_eq_zero_of_natDegree_lt (show P'.natDegree < j by omega)] at h1
    linear_combination h1 / 2
  · intro j hj
    set Pc := (P.map (starRingEnd ℂ)).comp (-Polynomial.X)
    have hPc : ∀ k, Pc.eval k = conj (P.eval (-conj k)) := fun k => by
      rw [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, ← Polynomial.eval_map_apply]
      simp
    have h1 := coeff_eq_of_exp_eq (A := P) (B := Pc + Polynomial.C (l * (Real.pi * I))) dG hG0
      (fun k hk => by
        have h2 := h.symm k
        rw [hP, hP] at h2
        have h3 := congrArg conj h2
        rw [conj_conj, map_mul, map_mul, genProd_symm h.zer_symm, conj_conj, map_pow, map_neg,
          conj_conj, ← Complex.exp_conj, ← hPc] at h3
        refine mul_left_cancel₀ hk ?_
        rw [← h3, Polynomial.eval_add, Polynomial.eval_C, Complex.exp_add, Complex.exp_natCast_mul,
          Complex.exp_pi_mul_I, neg_pow]
        simp only [G]; ring) (j := j) (by rintro rfl; simp at hj)
    have h2 : Pc.coeff j = conj (P.coeff j) * (-1) ^ j := by
      have := Polynomial.comp_C_mul_X_coeff (p := P.map (starRingEnd ℂ)) (r := -1) (n := j)
      rwa [Polynomial.C_neg, Polynomial.C_1, neg_one_mul, Polynomial.coeff_map] at this
    rw [Polynomial.coeff_add, h2, hj.neg_one_pow, Polynomial.coeff_C, ite_eq_right (by
      rintro rfl; simp at hj), add_zero] at h1
    have h3 := congrArg Complex.re h1
    simp at h3
    linarith

end SqType

end RapidDecay
