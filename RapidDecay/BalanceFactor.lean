module

public import RapidDecay.BalanceSplit

/-!
# The factor in a disc: construction and bound
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open Set Metric Filter Topology Complex

namespace RapidDecay

/-- The factor of `H` in a disc, up to the fourth roots of unity. -/
theorem exists_disc_factor : ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℂ → ℂ, EvenPos H → ∀ R : ℝ, 0 < R →
    ∃ Z : ℂ → ℂ, DifferentiableOn ℂ Z (ball 0 R) ∧
      (∀ z ∈ ball (0 : ℂ) R, H z ≠ 0 →
        (Z z * Z (-z)) ^ 4 = H z ^ 4 ∧ conj (Z (-conj z)) ^ 4 = Z z ^ 4) ∧
      ∀ z : ℂ, ‖z‖ + 1 < R → ∀ M : ℝ, 0 < M → (∀ w ∈ closedBall z 1, ‖H w‖ ≤ M) →
        ‖Z z‖ ^ 2 ≤ M * Real.exp (C * (1 + Real.log (2 + |z.im|))) := by
  classical
  obtain ⟨C, C0, hC⟩ := exists_balanced_sym
  refine ⟨C, C0, fun H h R hR => ?_⟩
  -- the zeros in the disc
  set F : Finset ℂ := (h.finite_zeros (isCompact_closedBall (0 : ℂ) R)).toFinset
  have mF : ∀ z, z ∈ F ↔ ‖z‖ ≤ R ∧ H z = 0 := fun z => by simp [F]
  have Fn : ∀ z ∈ F, -z ∈ F := fun z hz => by
    rw [mF] at hz ⊢; rw [norm_neg, h.even]; exact hz
  have Fs : ∀ z ∈ F, -conj z ∈ F := fun z hz => by
    rw [mF] at hz ⊢; rw [norm_neg, RCLike.norm_conj, h.symm, hz.2, map_zero]; exact ⟨hz.1, rfl⟩
  have Fc : ∀ z ∈ F, conj z ∈ F := fun z hz => by simpa using Fn _ (Fs z hz)
  obtain ⟨g, dg, hg, hHg⟩ := exists_divide h.d F h.top
  have hHg : ∀ k, H k = (∏ z ∈ F, (k - z) ^ ordn H z) * g k := hHg
  have g0 : ∀ k ∈ ball (0 : ℂ) R, g k ≠ 0 := fun k hk hk0 => by
    refine hg k ((mF k).2 ⟨(mem_ball_zero_iff.1 hk).le, ?_⟩) hk0
    rw [hHg, hk0, mul_zero]
  obtain ⟨e, de, he⟩ := exists_sqrt_ball dg hR g0
  obtain ⟨ε, hε, hs, hb⟩ := hC (F.filter fun a => Odd (ordn H a) ∧ 0 < a.im) fun a ha => by
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 ha
    exact Finset.mem_filter.2 ⟨Fs a h1, by rwa [h.ordn_symm], by simpa using h3⟩
  set Z : ℂ → ℂ := fun k => (∏ z ∈ F, (k - z) ^ splitOrd H ε z) * e k
  have dZ : DifferentiableOn ℂ Z (ball 0 R) :=
    (Differentiable.differentiableOn (by fun_prop)).mul de
  have bn : ∀ {k : ℂ}, k ∈ ball (0 : ℂ) R → -k ∈ ball (0 : ℂ) R := fun hk => by simpa using hk
  have bs : ∀ {k : ℂ}, k ∈ ball (0 : ℂ) R → -conj k ∈ ball (0 : ℂ) R := fun hk => by simpa using hk
  have e4 : ∀ k ∈ ball (0 : ℂ) R, e k ^ 4 = g k ^ 2 := fun k hk => by rw [← he k hk]; ring
  refine ⟨Z, dZ, fun k hk hk0 => ⟨?_, ?_⟩, fun z hz M M0 hM => ?_⟩
  · -- the product
    have h1 := prod_neg_pow Fn (splitOrd H ε) k (m := 4) (by decide)
    have h2 := prod_neg_pow Fn (ordn H) k (m := 2) (by decide)
    simp only [h.ordn_neg] at h2
    have h3 : (∏ z ∈ F, (k - z) ^ splitOrd H ε z) * (∏ z ∈ F, (k - z) ^ splitOrd H ε (-z)) =
        ∏ z ∈ F, (k - z) ^ ordn H z := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun z _ => by rw [← pow_add, splitOrd_add h hε hs]
    have h4 : H k ^ 4 = H k ^ 2 * H (-k) ^ 2 := by rw [h.even]; ring
    calc (Z k * Z (-k)) ^ 4 = (∏ z ∈ F, (k - z) ^ splitOrd H ε z) ^ 4 *
          (∏ z ∈ F, (-k - z) ^ splitOrd H ε z) ^ 4 * (e k ^ 4 * e (-k) ^ 4) := by
            simp only [Z]; ring
      _ = ((∏ z ∈ F, (k - z) ^ splitOrd H ε z) * (∏ z ∈ F, (k - z) ^ splitOrd H ε (-z))) ^ 4 *
          (g k ^ 2 * g (-k) ^ 2) := by rw [h1, e4 k hk, e4 _ (bn hk)]; ring
      _ = (∏ z ∈ F, (k - z) ^ ordn H z) ^ 2 * g k ^ 2 *
          ((∏ z ∈ F, (-k - z) ^ ordn H z) ^ 2 * g (-k) ^ 2) := by rw [h3, h2]; ring
      _ = _ := by rw [h4, hHg k, hHg (-k)]; ring
  · -- the symmetry
    have h1 := prod_symm_pow Fs (splitOrd H ε) k (m := 4) (by decide)
    have h2 := prod_symm_pow Fs (ordn H) k (m := 2) (by decide)
    simp only [h.ordn_symm] at h2
    simp only [splitOrd_symm h hs] at h1
    have h3 : conj (g (-conj k)) ^ 2 = g k ^ 2 := by
      have h4 : conj (H (-conj k)) = H k := by rw [h.symm, conj_conj]
      have h5 : (∏ z ∈ F, (k - z) ^ ordn H z) ^ 2 ≠ 0 := by
        refine pow_ne_zero _ fun h6 => hk0 ?_
        rw [hHg, h6, zero_mul]
      refine mul_left_cancel₀ h5 ?_
      calc _ = (conj (∏ z ∈ F, (-conj k - z) ^ ordn H z)) ^ 2 * conj (g (-conj k)) ^ 2 := by rw [h2]
        _ = conj (H (-conj k)) ^ 2 := by rw [hHg (-conj k), map_mul]; ring
        _ = _ := by rw [h4, hHg k]; ring
    calc _ = (conj (∏ z ∈ F, (-conj k - z) ^ splitOrd H ε z)) ^ 4 * conj (e (-conj k) ^ 4) := by
          simp only [Z]; rw [map_mul, map_pow]; ring
      _ = (∏ z ∈ F, (k - z) ^ splitOrd H ε z) ^ 4 * e k ^ 4 := by
          rw [h1, e4 _ (bs hk), map_pow, h3, e4 k hk]
      _ = _ := by simp only [Z]; ring
  · -- the bound
    rcases eq_or_ne (Z z) 0 with h0 | h0
    · rw [h0, norm_zero, zero_pow two_ne_zero]; positivity
    have hsub : closedBall z 1 ⊆ ball (0 : ℂ) R := fun w hw => by
      rw [mem_ball_zero_iff]
      rw [mem_closedBall, dist_eq_norm] at hw
      linarith [norm_le_norm_add_norm_sub' w z]
    have h1 := log_factor_le (Z := Z) (H := H) (z := z)
      ((dZ.analyticOnNhd isOpen_ball).mono hsub)
      ((h.d.differentiableOn.analyticOnNhd isOpen_univ).mono (subset_univ _))
      (B := F.filter fun a => Odd (ordn H a) ∧ 0 < a.im)
      (p := fun a => if ε a = 1 then a else conj a) (q := fun a => if ε a = -1 then a else conj a)
      (fun w hw => by
        have h2 := prod_split h hε Fc w
        have h3 := he w (hsub hw)
        rw [hHg w, ← h3]
        simp only [Z]
        linear_combination e w ^ 2 * h2) hM M0 h0 (h.finite_zeros (isCompact_closedBall _ _))
    have h2 : ∑ a ∈ F with Odd (ordn H a) ∧ 0 < a.im, (kL (z - if ε a = 1 then a else conj a) -
        kL (z - if ε a = -1 then a else conj a)) =
        ∑ a ∈ F with Odd (ordn H a) ∧ 0 < a.im, ε a * (kL (z - a) - kL (z - conj a)) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rcases hε a with h3 | h3
      · have : ¬ ((1 : ℝ) = -1) := by norm_num
        simp only [h3, this, ite_true, ite_false, one_mul]
      · have : ¬ ((-1 : ℝ) = 1) := by norm_num
        simp only [h3, this, ite_true, ite_false]; ring
    rw [h2] at h1
    have h3 := h1.trans ((le_abs_self _).trans (hb z))
    have hz0 : 0 < ‖Z z‖ := norm_pos_iff.2 h0
    have h4 : Real.log (‖Z z‖ ^ 2) ≤ Real.log M + C * (1 + Real.log (2 + |z.im|)) := by
      rw [Real.log_pow]; push_cast; linarith
    rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add, Real.exp_log M0] at h4
    exact h4

end RapidDecay
