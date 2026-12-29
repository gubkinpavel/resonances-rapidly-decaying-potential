module

public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Dividing out zeros of an entire function
-/

@[expose] public section

noncomputable section

open Filter Topology Complex Set

namespace RapidDecay

/-- Division by a power of a linear factor. -/
theorem exists_div_pow {f : ℂ → ℂ} (hf : Differentiable ℂ f) {z : ℂ}
    (h : analyticOrderAt f z ≠ ⊤) : ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g z ≠ 0 ∧
      ∀ k, f k = (k - z) ^ (analyticOrderAt f z).toNat * g k := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h
  rw [← hn, ENat.toNat_natCast]
  induction n generalizing f with
  | zero =>
    refine ⟨f, hf, ?_, fun k => by simp⟩
    have := (hf.analyticAt z).analyticOrderAt_eq_zero.1 (by rw [← hn]; rfl)
    exact this
  | succ n ih =>
    have h0 : f z = 0 := by
      by_contra h0
      rw [(hf.analyticAt z).analyticOrderAt_eq_zero.2 h0] at hn
      exact absurd hn (by norm_cast)
    have hd : Differentiable ℂ (dslope f z) := by
      rw [← differentiableOn_univ, differentiableOn_dslope univ_mem]; exact hf.differentiableOn
    have e : ∀ k, f k = (k - z) * dslope f z k := fun k => by
      have := sub_smul_dslope f z k
      rw [h0, sub_zero, smul_eq_mul] at this
      exact this.symm
    have h1 : analyticOrderAt f z = 1 + analyticOrderAt (dslope f z) z := by
      conv_lhs => rw [funext e]
      have h2 := analyticOrderAt_mul (f := fun k => k - z) (g := dslope f z) (z₀ := z)
        (by fun_prop) (hd.analyticAt z)
      have h3 : analyticOrderAt (fun k : ℂ => k - z) z = 1 := by
        have := ((by fun_prop : Differentiable ℂ fun k : ℂ => k - z).analyticAt
          z).analyticOrderAt_eq_natCast (n := 1)
        rw [Nat.cast_one] at this
        exact this.2 ⟨fun _ => 1, analyticAt_const, one_ne_zero,
          Eventually.of_forall fun k => by simp⟩
      rw [h3] at h2; exact h2
    have h4 : analyticOrderAt (dslope f z) z = n := by
      rw [h1] at hn
      have h5 : analyticOrderAt (dslope f z) z ≠ ⊤ := by
        intro h5; rw [h5] at hn; simp at hn
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 h5
      rw [← hm] at hn ⊢
      norm_cast at hn ⊢; omega
    obtain ⟨g, hg, hg0, hgk⟩ := ih hd (by rw [h4]; simp) h4.symm
    exact ⟨g, hg, hg0, fun k => by rw [e, hgk, pow_succ]; ring⟩

/-- Division by all zeros from a finite set. -/
theorem exists_divide {f : ℂ → ℂ} (hf : Differentiable ℂ f) (Z : Finset ℂ)
    (h : ∀ z, analyticOrderAt f z ≠ ⊤) : ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∀ z ∈ Z, g z ≠ 0) ∧
      ∀ k, f k = (∏ z ∈ Z, (k - z) ^ (analyticOrderAt f z).toNat) * g k := by
  classical
  induction Z using Finset.induction_on generalizing f with
  | empty => exact ⟨f, hf, by simp, by simp⟩
  | insert a Z ha ih =>
    obtain ⟨g, hg, hg0, hgk⟩ := exists_div_pow hf (h a)
    have ho : ∀ z, z ≠ a → analyticOrderAt g z = analyticOrderAt f z := fun z hz => by
      conv_rhs => rw [funext hgk]
      have h2 := analyticOrderAt_mul (f := fun k => (k - a) ^ (analyticOrderAt f a).toNat)
        (g := g) (z₀ := z) (by fun_prop) (hg.analyticAt z)
      rw [((by fun_prop : Differentiable ℂ fun k : ℂ =>
        (k - a) ^ (analyticOrderAt f a).toNat).analyticAt z).analyticOrderAt_eq_zero.2
          (pow_ne_zero _ (sub_ne_zero.2 hz)), zero_add] at h2
      exact h2.symm
    have hg1 : ∀ z, analyticOrderAt g z ≠ ⊤ := fun z => by
      rcases eq_or_ne z a with rfl | hz
      · rw [(hg.analyticAt z).analyticOrderAt_eq_zero.2 hg0]; simp
      · rw [ho z hz]; exact h z
    obtain ⟨g', h1, h2, h3⟩ := ih hg hg1
    refine ⟨g', h1, fun z hz => ?_, fun k => ?_⟩
    · rcases Finset.mem_insert.1 hz with rfl | hz
      · intro h4; exact hg0 (by rw [h3, h4, mul_zero])
      · exact h2 z hz
    · rw [hgk, h3, Finset.prod_insert ha, ← mul_assoc]
      congr 2
      refine Finset.prod_congr rfl fun z hz => ?_
      rw [ho z (by rintro rfl; exact ha hz)]

/-- An entire function without zeros is an exponential. -/
theorem exists_entire_log {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h : ∀ k, f k ≠ 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ k, f k = cexp (g k) := by
  obtain ⟨g, hg⟩ := (show Differentiable ℂ fun k => deriv f k / f k from
    hf.deriv.div hf h).isExactOn_univ
  have hg' : ∀ k, HasDerivAt g (deriv f k / f k) k := fun k => hg k (mem_univ k)
  have hc : ∀ k, HasDerivAt (fun k => f k * cexp (-g k)) 0 k := fun k => by
    refine ((hf k).hasDerivAt.mul (hg' k).fun_neg.cexp).congr_deriv ?_
    have := h k; field_simp; ring
  have h1 := is_const_of_deriv_eq_zero (fun k => (hc k).differentiableAt) fun k => (hc k).deriv
  have hc0 : f 0 * cexp (-g 0) ≠ 0 := mul_ne_zero (h 0) (Complex.exp_ne_zero _)
  refine ⟨fun k => g k + Complex.log (f 0 * cexp (-g 0)),
    fun k => (hg' k).differentiableAt.add_const _, fun k => ?_⟩
  rw [Complex.exp_add, Complex.exp_log hc0, ← h1 k 0, mul_left_comm, ← Complex.exp_add]
  simp

end RapidDecay
