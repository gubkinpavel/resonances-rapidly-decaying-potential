module

public import RapidDecay.RectCount
public import RapidDecay.FullSmooth
public import RapidDecay.SubsetPoisson

/-!
# Representation of an even entire function by its zeros in the lower half-plane
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Complex Set Topology
open scoped ComplexConjugate

namespace RapidDecay

variable {U : ℂ → ℂ} {σ C : ℝ}

/-- The order at zero of an even function with `U(x) ≥ 4x²`. -/
theorem order_zero_of_even (dU : Differentiable ℂ U) (eU : ∀ k, U (-k) = U k)
    (hl : ∀ x : ℝ, 4 * x ^ 2 ≤ ‖U x‖) : ∃ m : ℕ, m ≤ 1 ∧ analyticOrderAt U 0 = (2 * m : ℕ) := by
  have h1 : U ((1 : ℝ) : ℂ) ≠ 0 := fun h => by have := hl 1; rw [h] at this; norm_num at this
  have hn := order_ne_top dU h1 0
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hn
  obtain ⟨g, hg, g0, hU⟩ := ((dU.analyticAt 0).analyticOrderAt_eq_natCast).1 hn.symm
  simp only [sub_zero, smul_eq_mul] at hU
  have gc := hg.continuousAt
  -- parity
  have par : (-1 : ℂ) ^ n = 1 := by
    have e1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), (-1 : ℂ) ^ n * g (-z) = g z := by
      have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), U (-z) = (-z) ^ n * g (-z) :=
        (continuous_neg.tendsto' (0 : ℂ) 0 neg_zero).eventually hU
      filter_upwards [hU.filter_mono nhdsWithin_le_nhds, h2.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with z a b hz
      rw [eU, a, neg_pow] at b
      refine mul_left_cancel₀ (pow_ne_zero n hz) ?_
      rw [b]; ring
    have t1 : Tendsto (fun z => (-1 : ℂ) ^ n * g (-z)) (𝓝[≠] 0) (𝓝 ((-1) ^ n * g 0)) := by
      have : Tendsto (fun z => g (-z)) (𝓝 0) (𝓝 (g 0)) :=
        gc.tendsto.comp (continuous_neg.tendsto' (0 : ℂ) 0 neg_zero)
      exact (this.const_mul _).mono_left nhdsWithin_le_nhds
    have t2 : Tendsto (fun z => (-1 : ℂ) ^ n * g (-z)) (𝓝[≠] 0) (𝓝 (g 0)) :=
      (gc.tendsto.mono_left nhdsWithin_le_nhds).congr' (e1.mono fun z h => h.symm)
    have := tendsto_nhds_unique t1 t2
    exact mul_right_cancel₀ g0 (by rw [this, one_mul])
  have ev : Even n := by
    by_contra h
    rw [(Nat.not_even_iff_odd.1 h).neg_one_pow] at par
    norm_num at par
  -- the order is at most two
  have n2 : n < 3 := by
    by_contra! h3
    have ht : Tendsto (fun u : ℝ => (u : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    have t3 : Tendsto (fun u : ℝ => u * (‖g 0‖ + 1)) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun u : ℝ => u * (‖g 0‖ + 1) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have b1 := gc.norm.eventually_lt_const (lt_add_one ‖g 0‖)
    obtain ⟨u, ⟨h4, h5⟩, h6, h7, h8⟩ := ((ht.eventually (hU.and b1)).and
      ((t3.eventually_lt_const (show (0 : ℝ) < 4 by norm_num)).and
      (Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))))).exists
    have h9 := hl u
    rw [h4, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg h7.le] at h9
    have h10 : u ^ n ≤ u ^ 3 := pow_le_pow_of_le_one h7.le h8.le h3
    have h11 : 4 * u ^ 2 ≤ u ^ 3 * (‖g 0‖ + 1) :=
      h9.trans (mul_le_mul h10 h5.le (norm_nonneg _) (by positivity))
    have h12 : u ^ 2 * 4 ≤ u ^ 2 * (u * (‖g 0‖ + 1)) := by linarith
    have h13 := le_of_mul_le_mul_left h12 (by positivity)
    linarith
  obtain ⟨m, hm⟩ := ev
  exact ⟨m, by omega, by rw [← hn]; congr 1; omega⟩

/-- **Representation by the zeros**. -/
theorem exists_zeros_of_even (dU : Differentiable ℂ U) (eU : ∀ k, U (-k) = U k)
    (sU : ∀ k, U (-conj k) = conj (U k)) (hσ : 1 ≤ σ) (hC : 0 ≤ C)
    (hb : ∀ k : ℂ, ‖U k‖ ≤ (1 + |k.re|) ^ 2 * Real.exp (C * (1 + |k.im|) ^ σ))
    (hr : ∀ x : ℝ, U x = ‖U x‖) (hl : ∀ x : ℝ, 4 * x ^ 2 ≤ ‖U x‖) :
    ∃ (S : ℂ → ℕ) (m : ℕ) (Q : Polynomial ℝ), InLowerHalfPlane S ∧ IsSymmetric S ∧
      RectGrowth S σ ∧ m ≤ 1 ∧ Q.natDegree ≤ ⌊σ / 2⌋₊ ∧ U = calU S ⌊σ / 2⌋₊ m Q := by
  have h1 : U ((1 : ℝ) : ℂ) ≠ 0 := fun h => by have := hl 1; rw [h] at this; norm_num at this
  have nt := order_ne_top dU h1
  set S : ℂ → ℕ := fun z => if z.im < 0 then (analyticOrderAt U z).toNat else 0 with hS
  have S1 : InLowerHalfPlane S := fun z hz => by
    by_contra h; exact hz (by rw [hS]; simp only [h, ite_false])
  have S2 : IsSymmetric S := fun z => by
    simp only [hS, neg_im, conj_im, neg_neg]
    rw [analyticOrderAt_symm dU sU]
  have S3 : ∀ z, S z ≤ (analyticOrderAt U z).toNat := fun z => by
    simp only [hS]; split_ifs
    · exact le_rfl
    · exact Nat.zero_le _
  have R := rectGrowth_of_growth dU nt hσ hC hb hl S3
  obtain ⟨m, hm, h0⟩ := order_zero_of_even dU eU hl
  have hg : ExpGrowth U σ := by
    refine ⟨C + 2, by positivity, fun k => (hb k).trans ?_⟩
    have n0 := norm_nonneg k
    have h2 : (1 + |k.im|) ^ σ ≤ (1 + ‖k‖) ^ σ :=
      Real.rpow_le_rpow (by positivity) (by linarith [abs_im_le_norm k]) (by linarith)
    have h3 : 1 + ‖k‖ ≤ (1 + ‖k‖) ^ σ := Real.self_le_rpow_of_one_le (by linarith) hσ
    have h4 : (1 + |k.re|) ^ 2 ≤ Real.exp (2 * (1 + ‖k‖) ^ σ) := by
      rw [show 2 * (1 + ‖k‖) ^ σ = ((2 : ℕ) : ℝ) * (1 + ‖k‖) ^ σ by norm_num, Real.exp_natCast_mul]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      linarith [Real.add_one_le_exp ((1 + ‖k‖) ^ σ), abs_re_le_norm k]
    calc _ ≤ Real.exp (2 * (1 + ‖k‖) ^ σ) * Real.exp (C * (1 + ‖k‖) ^ σ) := by gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  obtain ⟨Q, hQ, hU⟩ := hadamard_calU dU eU (by linarith) hg (fun z hz => (S1 z hz).ne) S2 R.disc
    hr h0 fun k hk => by
      have ev : analyticOrderAt U k = analyticOrderAt U (-k) := by
        rw [← analyticOrderAt_comp_neg, show (fun k => U (-k)) = U from funext eU]
      have c1 : ∀ z, ((analyticOrderAt U z).toNat : ℕ∞) = analyticOrderAt U z := fun z =>
        ENat.natCast_toNat (nt z)
      simp only [hS, neg_im]
      rcases lt_trichotomy k.im 0 with h | h | h
      · rw [ite_eq_left h, ite_eq_right (by linarith), add_zero, c1]
      · rw [ite_eq_right (by linarith), ite_eq_right (by linarith), add_zero, Nat.cast_zero,
          (dU.analyticAt k).analyticOrderAt_eq_zero]
        have ek : k = (k.re : ℂ) := Complex.ext rfl (by simp [h])
        intro h5
        have h6 := hl k.re
        rw [← ek, h5, norm_zero] at h6
        have : k.re = 0 := by nlinarith [sq_nonneg k.re]
        exact hk (by rw [ek, this, ofReal_zero])
      · rw [ite_eq_right (by linarith), ite_eq_left (by linarith), zero_add, c1, ev]
  exact ⟨S, m, Q, S1, S2, R, hm, hQ, hU⟩

end RapidDecay
