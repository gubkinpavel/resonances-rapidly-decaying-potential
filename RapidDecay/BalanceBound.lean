module

public import RapidDecay.BalancePotential

/-!
# The bound for the potential of balanced charges
-/

@[expose] public section

noncomputable section

open Finset
open scoped ComplexConjugate

namespace RapidDecay

theorem exists_abs_bound {f : ℂ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ K, 0 ≤ K ∧ ∀ w, |f w| ≤ K := by
  obtain ⟨K, hK⟩ := hc.exists_bound_of_continuous hf
  exact ⟨K, (norm_nonneg _).trans (hK 0), hK⟩

theorem psi_conj (w : ℂ) : psi (conj w) = psi w := by
  have : ‖(1 / 2 : ℝ) • conj w‖ = ‖(1 / 2 : ℝ) • w‖ := by
    rw [norm_smul, norm_smul, RCLike.norm_conj]
  rw [psi, psi, kL, kL, kL, kL, this, RCLike.norm_conj]

/-- The variation of a balanced sum in the vertical direction. -/
theorem vertical_bound {f f1 f2 : ℂ → ℝ} (hd : ∀ (c v : ℂ) (t : ℝ),
      HasDerivAt (fun t : ℝ => f (c + t • v)) (v.re * f1 (c + t • v) + v.im * f2 (c + t • v)) t)
    {B : Finset ℂ} {ε : ℂ → ℝ} {ρ C : ℝ} (hρ : 0 ≤ ρ)
    (h : ∀ z, |∑ a ∈ B, ε a * f2 (ρ • (z - a))| ≤ C) (z : ℂ) :
    |∑ a ∈ B, ε a * f (ρ • (z - a)) - ∑ a ∈ B, ε a * f (ρ • (conj z - a))| ≤
      2 * |z.im| * ρ * C := by
  set v : ℂ := (ρ * (2 * z.im) : ℝ) • Complex.I with hv
  have hvr : v.re = 0 := by simp [v]
  have hvi : v.im = ρ * (2 * z.im) := by simp [v]
  have e : ∀ (t : ℝ) (a : ℂ), ρ • (conj z - a) + t • v =
      ρ • (conj z + (t * (2 * z.im) : ℝ) • Complex.I - a) := fun t a => by
    simp only [v, smul_sub, smul_add, smul_smul]; module
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => ∑ a ∈ B, ε a * f (ρ • (conj z - a) + t • v))
      (ρ * (2 * z.im) * ∑ a ∈ B, ε a * f2 (ρ • (conj z - a) + t • v)) t := fun t => by
    refine (HasDerivAt.fun_sum fun a _ => (hd (ρ • (conj z - a)) v t).const_mul (ε a)).congr_deriv ?_
    rw [mul_sum]
    exact sum_congr rfl fun a _ => by rw [hvr, hvi]; ring
  have h2 : ∀ t : ℝ, ‖ρ * (2 * z.im) * ∑ a ∈ B, ε a * f2 (ρ • (conj z - a) + t • v)‖ ≤
      2 * |z.im| * ρ * C := fun t => by
    simp only [e]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg hρ]
    calc _ ≤ ρ * (2 * |z.im|) * C := by gcongr; exact h _
      _ = _ := by ring
  have := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (h1 t).hasDerivWithinAt) (fun t _ => h2 t) (Set.left_mem_Icc.2 zero_le_one)
    (Set.right_mem_Icc.2 zero_le_one)
  have e0 : ∀ a, ρ • (conj z - a) + (1 : ℝ) • v = ρ • (z - a) := fun a => by
    rw [e]
    congr 2
    apply Complex.ext <;> simp; ring
  simp only [zero_smul, add_zero, e0] at this
  simpa using this

/-- **Balanced charges.** -/
theorem exists_balanced : ∃ C : ℝ, 0 ≤ C ∧ ∀ B : Finset ℂ, ∃ ε : ℂ → ℝ,
    (∀ a, ε a = 1 ∨ ε a = -1) ∧ ∀ z : ℂ,
      |∑ a ∈ B, ε a * (kL (z - a) - kL (z - conj a))| ≤ C * (1 + Real.log (2 + |z.im|)) := by
  obtain ⟨f1, f2, -, h2, -, c2, hd⟩ := exists_partials (n := 3)
    (contDiff_infty.1 contDiff_psi _) hasCompactSupport_psi
  obtain ⟨M, M0, hM⟩ := quad3_of_contDiff (contDiff_infty.1 contDiff_psi _)
    hasCompactSupport_psi
  obtain ⟨M', M0', hM'⟩ := quad3_of_contDiff h2 c2
  obtain ⟨K, K0, hK⟩ := exists_abs_bound contDiff_psi.continuous hasCompactSupport_psi
  obtain ⟨K', K0', hK'⟩ := exists_abs_bound h2.continuous c2
  have f20 : ∀ w, 2 < ‖w‖ → f2 w = 0 := fun w hw => by
    have h3 := hd w Complex.I 0
    have h4 : (fun t : ℝ => psi (w + t • Complex.I)) =ᶠ[nhds 0] fun _ => 0 := by
      have : Filter.Tendsto (fun t : ℝ => ‖w + t • Complex.I‖) (nhds 0) (nhds ‖w‖) := by
        have : Continuous fun t : ℝ => ‖w + t • Complex.I‖ := by fun_prop
        simpa using this.tendsto 0
      filter_upwards [this.eventually_const_lt hw] with t ht using psi_zero ht.le
    have h5 := (h3.congr_of_eventuallyEq h4.symm).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    simpa using h5
  have f20' : ∀ w, 2 ≤ ‖w‖ → f2 w = 0 := fun w hw => by
    have h3 : Filter.Tendsto (fun t : ℝ => f2 (t • w)) (nhdsWithin 1 (Set.Ioi 1)) (nhds (f2 w)) := by
      have : Continuous fun t : ℝ => f2 (t • w) := h2.continuous.comp (by fun_prop)
      have h4 := this.tendsto 1
      rw [one_smul] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique h3 (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 1 < t := ht
    refine (f20 _ ?_).symm
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    nlinarith
  set C := 150000 * (K + M + (K' + M')) + 1
  have C1 : 1 ≤ C := le_add_of_nonneg_left (by positivity)
  refine ⟨2 * C * 5 + 1, by positivity, fun B => ?_⟩
  -- the parameters of the grids
  obtain ⟨m, hm⟩ : ∃ m : ℕ, B.card * (8 * (M + M') * (1 / 2 : ℝ) ^ m) ≤ 1 := by
    have : Filter.Tendsto (fun m : ℕ => B.card * (8 * (M + M') * (1 / 2 : ℝ) ^ m)) Filter.atTop
        (nhds (B.card * (8 * (M + M') * 0))) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _).const_mul _
    rw [mul_zero, mul_zero] at this
    exact (this.eventually_le_const one_pos).exists
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (∑ a ∈ B, 4 * |a.im|) * (1 / 2 : ℝ) ^ N ≤ 1 := by
    have : Filter.Tendsto (fun m : ℕ => (∑ a ∈ B, 4 * |a.im|) * (1 / 2 : ℝ) ^ m) Filter.atTop
        (nhds ((∑ a ∈ B, 4 * |a.im|) * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
    rw [mul_zero] at this
    exact (this.eventually_le_const one_pos).exists
  obtain ⟨ε, h⟩ : ∃ ε, Balanced B ε ((1 / 2) ^ m) (m + N) := exists_signs B ((1 / 2) ^ m) (m + N)
  refine ⟨ε, h.1, fun z => ?_⟩
  have q' : (0 : ℝ) < (1 / 2) ^ m := by positivity
  have hBc : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
  have b1 : ∀ j ≤ N, ∀ z, |∑ a ∈ B, ε a * psi ((1 / 2 : ℝ) ^ j • (z - a))| ≤ C := fun j hj z =>
    (piece_bound M0 hM hK (fun w hw => psi_zero hw) h (le_trans (by gcongr; linarith) hm) hj z).trans
      (by simp only [C]; linarith)
  have b2 : ∀ j ≤ N, ∀ z, |∑ a ∈ B, ε a * f2 ((1 / 2 : ℝ) ^ j • (z - a))| ≤ C := fun j hj z =>
    (piece_bound M0' hM' hK' f20' h (le_trans (by gcongr; linarith) hm) hj z).trans
      (by simp only [C]; linarith)
  -- the differences of the pieces
  set G : ℕ → ℂ → ℝ := fun j z => ∑ a ∈ B, ε a * psi ((1 / 2 : ℝ) ^ j • (z - a))
  have d1 : ∀ j < N, |G j z - G j (conj z)| / (2 * C) ≤ 1 := fun j hj => by
    rw [div_le_one (by positivity)]
    refine (abs_sub _ _).trans ?_
    linarith [b1 j hj.le z, b1 j hj.le (conj z)]
  have d2 : ∀ j < N, |G j z - G j (conj z)| / (2 * C) ≤ |z.im| * (1 / 2) ^ j := fun j hj => by
    rw [div_le_iff₀ (by positivity)]
    refine (vertical_bound hd (by positivity) (b2 j hj.le) z).trans (le_of_eq (by ring))
  have d3 := sum_min_le (abs_nonneg z.im) N d1 d2
  rw [← sum_div, div_le_iff₀ (by positivity)] at d3
  have hconj : ∀ a, kL (z - conj a) = kL (conj z - a) := fun a => by
    rw [kL, kL, ← RCLike.norm_conj (z - conj a), map_sub, Complex.conj_conj]
  have e : ∑ a ∈ B, ε a * (kL (z - a) - kL (z - conj a)) = ∑ j ∈ range N, (G j z - G j (conj z)) +
      ∑ a ∈ B, ε a * (kL ((1 / 2 : ℝ) ^ N • (z - a)) - kL ((1 / 2 : ℝ) ^ N • (conj z - a))) := by
    simp only [G, ← sum_sub_distrib]
    rw [sum_comm, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [hconj, kL_telescope (z - a) N, kL_telescope (conj z - a) N, sum_sub_distrib, ← mul_sum,
      ← mul_sum]
    ring
  have tail : |∑ a ∈ B, ε a * (kL ((1 / 2 : ℝ) ^ N • (z - a)) - kL ((1 / 2 : ℝ) ^ N • (conj z - a)))|
      ≤ 1 := by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ hN)
    rw [sum_mul]
    refine sum_le_sum fun a _ => ?_
    have h1 : |ε a| = 1 := by rcases h.1 a with h | h <;> rw [h] <;> simp
    have h3 : kL ((1 / 2 : ℝ) ^ N • (conj z - a)) = kL ((1 / 2 : ℝ) ^ N • (z - conj a)) := by
      rw [kL, kL, norm_smul, norm_smul, ← RCLike.norm_conj (z - conj a), map_sub, Complex.conj_conj]
    rw [abs_mul, h1, one_mul, h3]
    refine (abs_kL_sub_le _ _).trans (le_of_eq ?_)
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), sub_sub_sub_cancel_left]
    have : conj a - a = (-(2 * a.im) : ℝ) • Complex.I := by apply Complex.ext <;> simp; ring
    rw [this, norm_smul, Complex.norm_I, Real.norm_eq_abs, abs_neg, abs_mul, abs_two]
    ring
  have hlog : 0 ≤ Real.log (2 + |z.im|) := Real.log_nonneg (by linarith [abs_nonneg z.im])
  rw [e]
  calc _ ≤ |∑ j ∈ range N, (G j z - G j (conj z))| + 1 := (abs_add_le _ _).trans (by linarith)
    _ ≤ ∑ j ∈ range N, |G j z - G j (conj z)| + 1 := by gcongr; exact abs_sum_le_sum_abs _ _
    _ ≤ _ := by nlinarith

theorem kL_reflect (z a : ℂ) : kL (z - -conj a) = kL (-conj z - a) := by
  rw [kL, kL, ← RCLike.norm_conj (z - -conj a), ← norm_neg (-conj z - a)]
  congr 3
  simp; ring

/-- Balanced charges that are symmetric about the imaginary axis. -/
theorem exists_balanced_sym : ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Finset ℂ, (∀ a ∈ A, -conj a ∈ A) →
    ∃ ε : ℂ → ℝ, (∀ a, ε a = 1 ∨ ε a = -1) ∧ (∀ a, ε (-conj a) = ε a) ∧ ∀ z : ℂ,
      |∑ a ∈ A, ε a * (kL (z - a) - kL (z - conj a))| ≤ C * (1 + Real.log (2 + |z.im|)) := by
  classical
  obtain ⟨C, C0, hC⟩ := exists_balanced
  refine ⟨3 * C, by positivity, fun A hA => ?_⟩
  obtain ⟨ε₁, h1, b1⟩ := hC (A.filter fun a => 0 < a.re)
  obtain ⟨ε₀, h0, b0⟩ := hC (A.filter fun a => a.re = 0)
  set ε : ℂ → ℝ := fun a => if 0 < a.re then ε₁ a else if a.re = 0 then ε₀ a else ε₁ (-conj a)
  have re' : ∀ a : ℂ, (-conj a).re = -a.re := fun a => by simp
  have ivl : ∀ a : ℂ, -conj (-conj a) = a := fun a => by simp
  refine ⟨ε, fun a => ?_, fun a => ?_, fun z => ?_⟩
  · simp only [ε]; split_ifs
    exacts [h1 _, h0 _, h1 _]
  · simp only [ε, re', ivl]
    rcases lt_trichotomy a.re 0 with h | h | h
    · simp [h, h.not_gt, h.ne]
    · have e : -conj a = a := by apply Complex.ext <;> simp [h]
      simp [h, e]
    · simp [h, h.not_gt, h.ne']
  · set f : ℂ → ℝ := fun a => kL (z - a) - kL (z - conj a)
    have e : ∑ a ∈ A, ε a * f a = ∑ a ∈ A with 0 < a.re, ε₁ a * f a +
        ∑ a ∈ A with a.re = 0, ε₀ a * f a + ∑ a ∈ A with a.re < 0, ε₁ (-conj a) * f a := by
      simp only [sum_filter, ← sum_add_distrib]
      refine sum_congr rfl fun a _ => ?_
      simp only [ε]
      rcases lt_trichotomy a.re 0 with h | h | h
      · simp [h, h.not_gt, h.ne]
      · simp [h]
      · simp [h, h.not_gt, h.ne']
    have e2 : ∑ a ∈ A with a.re < 0, ε₁ (-conj a) * f a =
        ∑ a ∈ A with 0 < a.re, ε₁ a * (kL (-conj z - a) - kL (-conj z - conj a)) := by
      refine sum_nbij' (fun a => -conj a) (fun a => -conj a) (fun a ha => ?_) (fun a ha => ?_)
        (fun a _ => ivl a) (fun a _ => ivl a) fun a _ => ?_
      · obtain ⟨h1, h2⟩ := mem_filter.1 ha
        exact mem_filter.2 ⟨hA a h1, by rw [re']; linarith⟩
      · obtain ⟨h1, h2⟩ := mem_filter.1 ha
        exact mem_filter.2 ⟨hA a h1, by rw [re']; linarith⟩
      · have e3 := kL_reflect z (-conj a)
        have e4 := kL_reflect z (conj (-conj a))
        rw [ivl] at e3
        rw [show -conj (conj (-conj a)) = conj a by simp] at e4
        simp only [f, e3, e4]
    have b1' := b1 (-conj z)
    have him : (-conj z).im = z.im := by simp
    rw [him] at b1'
    rw [e, e2]
    refine (abs_add_three _ _ _).trans ?_
    linarith [b1 z, b0 z]

end RapidDecay
