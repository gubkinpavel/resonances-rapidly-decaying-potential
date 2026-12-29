module

public import RapidDecay.Norming
public import RapidDecay.FactorProblem
public import RapidDecay.Necessity

/-!
# The scattering data of a given potential

The functions `w`, `b` of a real superexponentially decreasing potential are scattering data in the
sense of `ScatData`, and `a₊(x,·)`, `a₋(x,·)` solve the factorization problem. Hence `w` and `b`
determine the potential.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

variable {q : ℝ → ℂ} {V V₁ V₂ : ℝ → ℝ}

theorem sig_eq_zero {k : ℂ} (hk : 0 ≤ k.im) : sig k = 0 := max_eq_left (by linarith)

/-- The functions `a₊(x,·)`, `a₋(x,·)` solve the factorization problem. -/
theorem fp_jostA (hq : EM q) (x : ℝ) :
    FP (wJ q) (bJ q) x 1 (fun k => jostA q k x) fun k => jostA (refl q) k (-x) := by
  refine ⟨differentiable_jostA hq x, differentiable_jostA (em_refl hq) (-x), fun k => ?_, ?_⟩
  · rcases eq_or_ne k 0 with rfl | hk
    · simp [bJ_zero]
    have h1 := fM_eq hq hk x
    have h2 : cexp (I * k * x) * cexp (I * -k * x) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_zero]; ring_nf
    have h3 : cexp (2 * I * k * x) = cexp (I * k * x) * cexp (I * k * x) := by
      rw [← Complex.exp_add]; ring_nf
    have h4 : cexp (I * k * ((-x : ℝ) : ℂ)) = cexp (I * -k * x) := by push_cast; ring_nf
    simp only [fM, fP] at h1
    rw [h4] at h1
    rw [wJ_eq q hk, bJ_eq q hk, h3]
    linear_combination 2 * I * k * cexp (I * k * x) * h1 -
      2 * I * k * (jostA (refl q) k (-x) - cD q k * jostA q (-k) x) * h2
  · have key : ∀ (q : ℝ → ℂ) (_ : EM q) (x : ℝ), ∃ C : ℝ, ∀ k : ℂ, 0 ≤ k.im → 1 ≤ ‖k‖ →
        ‖jostA q k x - 1‖ ≤ C / ‖k‖ := fun q hq x =>
      ⟨_, fun k hk h1 => by
        have := norm_jostA_sub_one_le_sig hq h1 x
        rwa [sig_eq_zero hk, ← div_eq_inv_mul] at this⟩
    obtain ⟨C, hC⟩ := key q hq x
    obtain ⟨C', hC'⟩ := key (refl q) (em_refl hq) (-x)
    refine ⟨1, max C C', fun k hk h1 => ⟨(hC k hk h1).trans ?_, (hC' k hk h1).trans ?_⟩⟩
    · gcongr; exact le_max_left _ _
    · gcongr; exact le_max_right _ _

/-- `w - 2ik` is bounded in the closed upper half-plane. -/
theorem wJ_asym (hq : EM q) : ∃ C : ℝ, ∀ k : ℂ, 0 ≤ k.im → ‖wJ q k - 2 * I * k‖ ≤ C := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (f := fun k => wJ q k - 2 * I * k)
    (by have := (differentiable_wJ hq).continuous; fun_prop)
  set m := max (wtail q 0 0) (wtail (refl q) 0 0)
  refine ⟨max M (10 * cst q ^ 3 * (1 + m) ^ 2), fun k hk => ?_⟩
  rcases le_total ‖k‖ 1 with h | h
  · exact (hM k (by simpa using h)).trans (le_max_left _ _)
  · refine (norm_wJ_sub_le hq h (m := m) ?_ ?_).trans (le_max_right _ _) <;> rw [sig_eq_zero hk]
    exacts [le_max_left _ _, le_max_right _ _]

/-- The unitarity relation in terms of `w`, `b`. -/
theorem wJ_unit (hq : EM q) (k : ℂ) : wJ q k * wJ q (-k) - bJ q k * bJ q (-k) = 4 * k ^ 2 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [bJ_zero]
  rw [wJ_eq q hk, wJ_eq q (neg_ne_zero.2 hk), bJ_eq q hk, bJ_eq q (neg_ne_zero.2 hk)]
  linear_combination 4 * k ^ 2 * cD_mul_sub hq hk - 4 * k ^ 2 *
    (cD q k * cD q (-k) - cB q k * cB q (-k)) * I_sq

/-- The scattering data of a potential. -/
theorem exists_scatData (hV : EM V) : ∃ K : Finset ℝ,
    (∀ κ, κ ∈ K ↔ 0 < κ ∧ wJ (cpx V) (κ * I) = 0) ∧ ScatData (wJ (cpx V)) (bJ (cpx V)) K := by
  have hq : EM (cpx V) := hV.ofReal
  have hfin : {κ : ℝ | 0 < κ ∧ wJ (cpx V) (κ * I) = 0}.Finite := by
    refine Set.Finite.of_finite_image (f := fun κ : ℝ => (κ : ℂ) * I)
      ((finite_zeros_wJ hV 0).subset ?_) fun a _ b _ h => by simpa using h
    rintro _ ⟨κ, ⟨h1, h2⟩, rfl⟩
    exact ⟨h2, by simpa using h1.le⟩
  have hK : ∀ κ, κ ∈ hfin.toFinset ↔ 0 < κ ∧ wJ (cpx V) (κ * I) = 0 := fun κ => by simp
  refine ⟨hfin.toFinset, hK, differentiable_wJ hq, differentiable_bJ hq, wJ_unit hq, wJ_conj V,
    bJ_conj V, bJ_zero _, fun κ h => ((hK κ).1 h).1, fun k hk h => ?_, fun κ h => ?_, wJ_asym hq⟩
  · have h1 := re_eq_zero_of_wJ_eq_zero hV hk h
    have h2 : k = (k.im : ℂ) * I := by apply Complex.ext <;> simp [h1]
    exact ⟨k.im, (hK _).2 ⟨hk, by rw [← h2]; exact h⟩, h2⟩
  · obtain ⟨h1, h2⟩ := (hK κ).1 h
    exact ⟨h2, norming hV h1 h2⟩

/-- If `a₊(x,·) = a₊'(x,·)` on an interval, then the potentials agree there. -/
theorem ae_eq_of_jostA {q₁ q₂ : ℝ → ℂ} (h₁ : EM q₁) (h₂ : EM q₂) {X : ℝ} {k : ℂ}
    (h : ∀ x, X ≤ x → jostA q₁ k x = jostA q₂ k x) (h0 : ∀ x, X ≤ x → jostA q₁ k x ≠ 0) :
    ∀ᵐ x : ℝ, X < x → q₁ x = q₂ x := by
  have s1 := sol_fP h₁ k
  have s2 := sol_fP h₂ k
  have hf : ∀ x, X ≤ x → fP q₁ k x = fP q₂ k x := fun x hx => by rw [fP, fP, h x hx]
  have hf' : ∀ x, X < x → fP' q₁ k x = fP' q₂ k x := fun x hx => by
    refine (hasDerivAt_fP h₁ k x).unique ((hasDerivAt_fP h₂ k x).congr_of_eventuallyEq ?_)
    filter_upwards [lt_mem_nhds hx] with y hy using hf y hy.le
  filter_upwards [s1.snd.ae_hasDerivAt, s2.snd.ae_hasDerivAt] with x hx1 hx2 hx
  have h3 := hx1.unique (hx2.congr_of_eventuallyEq (by
    filter_upwards [lt_mem_nhds hx] with y hy using hf' y hy))
  rw [hf x hx.le] at h3
  have h4 : fP q₂ k x ≠ 0 := by
    rw [← hf x hx.le, fP]; exact mul_ne_zero (Complex.exp_ne_zero _) (h0 x hx.le)
  linear_combination mul_right_cancel₀ h4 h3

/-- `a₊(x,k)` does not vanish for real `k ≠ 0`. -/
theorem jostA_ne_zero (hV : EM V) {u : ℝ} (hu : u ≠ 0) (x : ℝ) : jostA (cpx V) u x ≠ 0 := by
  intro h
  have h1 := wr_fP hV.ofReal u x
  have h2 := fP_conj V u x
  rw [conj_ofReal] at h2
  have h3 : fP (cpx V) u x = 0 := by rw [fP]; exact mul_eq_zero_of_right _ h
  rw [show fP (cpx V) = fP fun x => (V x : ℂ) from rfl] at h2 h3
  rw [h3, map_zero] at h2
  rw [wr, h3, h2] at h1
  simp [hu] at h1

/-- **Uniqueness.** The functions `w`, `b` determine the potential. -/
theorem ae_eq_of_data (h₁ : EM V₁) (h₂ : EM V₂) (hw : wJ (cpx V₁) = wJ (cpx V₂))
    (hb : bJ (cpx V₁) = bJ (cpx V₂)) : ∀ᵐ x : ℝ, V₁ x = V₂ x := by
  obtain ⟨K, -, hS⟩ := exists_scatData h₁
  have h : ∀ x k, jostA (cpx V₁) k x = jostA (cpx V₂) k x := fun x k => by
    have e2 := fp_jostA h₂.ofReal x
    change FP (wJ (cpx V₂)) (bJ (cpx V₂)) x 1 _ _ at e2
    rw [← hw, ← hb] at e2
    exact congrFun (FP.unique hS (fp_jostA h₁.ofReal x) e2).1 k
  have h1 : ∀ n : ℕ, ∀ᵐ x : ℝ, -(n : ℝ) < x → cpx V₁ x = cpx V₂ x := fun n =>
    ae_eq_of_jostA h₁.ofReal h₂.ofReal (k := ((1 : ℝ) : ℂ)) (fun x _ => h x _)
      fun x _ => jostA_ne_zero h₁ one_ne_zero x
  filter_upwards [ae_all_iff.2 h1] with x hx
  obtain ⟨n, hn⟩ := exists_nat_gt (-x)
  exact_mod_cast hx n (by linarith)

end RapidDecay
