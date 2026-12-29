module

public import RapidDecay.BalanceDisc

/-!
# Splitting of the zeros in a disc
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open Set Metric Filter Topology Complex

namespace RapidDecay

/-- The sign of a nonreal zero: `ε` in the upper half-plane, `-ε` at the conjugate points. -/
def tau (ε : ℂ → ℝ) (z : ℂ) : ℝ := if 0 < z.im then ε z else -ε (conj z)

/-- The multiplicity of a zero of `H` in the factor. -/
def splitOrd (H : ℂ → ℂ) (ε : ℂ → ℝ) (z : ℂ) : ℕ :=
  if Odd (ordn H z) then (if tau ε z = 1 then (ordn H z + 1) / 2 else (ordn H z - 1) / 2)
  else ordn H z / 2

variable {H : ℂ → ℂ} {ε : ℂ → ℝ}

theorem tau_sign (hε : ∀ a, ε a = 1 ∨ ε a = -1) (z : ℂ) : tau ε z = 1 ∨ tau ε z = -1 := by
  unfold tau; split_ifs
  · exact hε z
  · rcases hε (conj z) with h | h <;> rw [h] <;> simp

theorem tau_neg (hs : ∀ a, ε (-conj a) = ε a) {z : ℂ} (hz : z.im ≠ 0) : tau ε (-z) = -tau ε z := by
  have h2 : ε (-z) = ε (conj z) := by rw [← hs (conj z), conj_conj]
  unfold tau
  rcases lt_or_gt_of_ne hz with h | h
  · simp [h, h.not_gt, h2]
  · simp [h, h.not_gt, hs]

theorem tau_symm (hs : ∀ a, ε (-conj a) = ε a) (z : ℂ) : tau ε (-conj z) = tau ε z := by
  have h1 : (-conj z).im = z.im := by simp
  have h2 : ε (conj (-conj z)) = ε (conj z) := by
    rw [map_neg, hs]
  unfold tau; rw [h1, hs, h2]

theorem splitOrd_add (h : EvenPos H) (hε : ∀ a, ε a = 1 ∨ ε a = -1) (hs : ∀ a, ε (-conj a) = ε a)
    (z : ℂ) : splitOrd H ε z + splitOrd H ε (-z) = ordn H z := by
  unfold splitOrd
  rw [h.ordn_neg]
  by_cases ho : Odd (ordn H z)
  · have h1 : 1 ≤ ordn H z := ho.pos
    have h2 : ordn H z % 2 = 1 := Nat.odd_iff.1 ho
    simp only [ho, ite_true, tau_neg hs (h.odd_im ho)]
    rcases tau_sign hε z with h3 | h3
    · rw [h3]; norm_num; omega
    · rw [h3]; norm_num; omega
  · have h2 : ordn H z % 2 = 0 := Nat.even_iff.1 (Nat.not_odd_iff_even.1 ho)
    simp only [ho, ite_false]; omega

theorem splitOrd_symm (h : EvenPos H) (hs : ∀ a, ε (-conj a) = ε a) (z : ℂ) :
    splitOrd H ε (-conj z) = splitOrd H ε z := by
  unfold splitOrd; rw [h.ordn_symm, tau_symm hs]

/-- The product over the odd zeros of a given sign. -/
theorem prod_sign (h : EvenPos H) (hε : ∀ a, ε a = 1 ∨ ε a = -1) {F : Finset ℂ}
    (hF : ∀ z ∈ F, conj z ∈ F) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (k : ℂ) :
    ∏ a ∈ F with Odd (ordn H a) ∧ 0 < a.im, (k - if ε a = σ then a else conj a) =
      ∏ z ∈ F, if Odd (ordn H z) ∧ tau ε z = σ then k - z else 1 := by
  classical
  rw [← Finset.prod_filter]
  have im' : ∀ a : ℂ, (conj a).im = -a.im := fun a => by simp
  refine Finset.prod_nbij (fun a => if ε a = σ then a else conj a) (fun a ha => ?_)
    (fun a ha b hb hab => ?_) (fun z hz => ?_) fun a _ => rfl
  · obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 ha
    split_ifs with h4
    · exact Finset.mem_filter.2 ⟨h1, h2, by rw [tau, ite_eq_left h3, h4]⟩
    · refine Finset.mem_filter.2 ⟨hF a h1, by rwa [h.ordn_conj], ?_⟩
      rw [tau, ite_eq_right (by rw [im']; linarith), conj_conj]
      rcases hσ with rfl | rfl <;> rcases hε a with h5 | h5 <;> simp_all
  · have ha' := (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).2.2
    have hb' := (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).2.2
    beta_reduce at hab
    split_ifs at hab with h1 h2 h2
    · exact hab
    · have := congrArg Complex.im hab; rw [im'] at this; linarith
    · have := congrArg Complex.im hab; rw [im'] at this; linarith
    · exact (starRingEnd ℂ).injective hab
  · obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hz)
    rcases lt_or_gt_of_ne (h.odd_im h2) with h4 | h4
    · refine ⟨conj z, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hF z h1, by rwa [h.ordn_conj], by
        rw [im']; linarith⟩), ?_⟩
      rw [tau, ite_eq_right h4.not_gt] at h3
      have h5 : ε (conj z) ≠ σ := fun h5 => by
        rw [h5] at h3; rcases hσ with rfl | rfl <;> norm_num at h3
      simp only [h5, ite_false, conj_conj]
    · refine ⟨z, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨h1, h2, h4⟩), ?_⟩
      rw [tau, ite_eq_left h4] at h3
      simp only [h3, ite_true]

/-- The algebraic identity between the products. -/
theorem prod_split (h : EvenPos H) (hε : ∀ a, ε a = 1 ∨ ε a = -1) {F : Finset ℂ}
    (hF : ∀ z ∈ F, conj z ∈ F) (k : ℂ) :
    (∏ z ∈ F, (k - z) ^ splitOrd H ε z) ^ 2 *
        ∏ a ∈ F with Odd (ordn H a) ∧ 0 < a.im, (k - if ε a = -1 then a else conj a) =
      (∏ z ∈ F, (k - z) ^ ordn H z) *
        ∏ a ∈ F with Odd (ordn H a) ∧ 0 < a.im, (k - if ε a = 1 then a else conj a) := by
  rw [prod_sign h hε hF (Or.inr rfl), prod_sign h hε hF (Or.inl rfl), ← Finset.prod_pow,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun z _ => ?_
  unfold splitOrd
  by_cases ho : Odd (ordn H z)
  · obtain ⟨m, hm⟩ := ho
    have ho : Odd (ordn H z) := ⟨m, hm⟩
    simp only [ho, ite_true, true_and]
    rcases tau_sign hε z with h3 | h3
    · have e : (ordn H z + 1) / 2 = m + 1 := by omega
      have e1 : ¬ ((1 : ℝ) = -1) := by norm_num
      simp only [h3, e1, ite_true, ite_false, e]; rw [hm]; ring
    · have e : (ordn H z - 1) / 2 = m := by omega
      have e1 : ¬ ((-1 : ℝ) = 1) := by norm_num
      simp only [h3, e1, ite_true, ite_false, e]; rw [hm]; ring
  · obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.1 ho
    have e : ordn H z / 2 = m := by omega
    simp only [ho, ite_false, false_and, mul_one, e]; rw [hm]; ring

theorem prod_neg_pow {F : Finset ℂ} (hF : ∀ z ∈ F, -z ∈ F) (p : ℂ → ℕ) (k : ℂ) {m : ℕ}
    (hm : Even m) : (∏ z ∈ F, (-k - z) ^ p z) ^ m = (∏ z ∈ F, (k - z) ^ p (-z)) ^ m := by
  rw [← Finset.prod_pow, ← Finset.prod_pow]
  refine Finset.prod_nbij' (fun z => -z) (fun z => -z) (fun z hz => hF z hz) (fun z hz => hF z hz)
    (fun z _ => neg_neg z) (fun z _ => neg_neg z) fun z _ => ?_
  rw [neg_neg, ← pow_mul, ← pow_mul, ← neg_sub, ← (hm.mul_left (p z)).neg_pow]
  congr 1; ring

theorem prod_symm_pow {F : Finset ℂ} (hF : ∀ z ∈ F, -conj z ∈ F) (p : ℂ → ℕ) (k : ℂ) {m : ℕ}
    (hm : Even m) :
    conj (∏ z ∈ F, (-conj k - z) ^ p z) ^ m = (∏ z ∈ F, (k - z) ^ p (-conj z)) ^ m := by
  rw [map_prod, ← Finset.prod_pow, ← Finset.prod_pow]
  refine Finset.prod_nbij' (fun z => -conj z) (fun z => -conj z) (fun z hz => hF z hz)
    (fun z hz => hF z hz) (fun z _ => by simp) (fun z _ => by simp) fun z _ => ?_
  have e : -conj (-conj z) = z := by simp
  rw [e, map_pow, ← pow_mul, ← pow_mul, ← (hm.mul_left (p z)).neg_pow]
  congr 1; simp; ring

end RapidDecay
