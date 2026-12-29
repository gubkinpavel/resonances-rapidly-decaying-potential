module

public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Even multipliers of exponential type

Even entire functions of exponential type, real on the real line and decaying in horizontal strips,
with prescribed values at finitely many points of the imaginary axis.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open Filter Topology Complex Set

namespace RapidDecay

/-- The entire function `sin z / z`. -/
def sc (z : ℂ) : ℂ := dslope Complex.sin 0 z

theorem mul_sc (z : ℂ) : z * sc z = Complex.sin z := by
  have := sub_smul_dslope Complex.sin 0 z
  simpa [sc] using this

theorem sc_zero : sc 0 = 1 := by simp [sc]

theorem differentiable_sc : Differentiable ℂ sc := by
  rw [← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope univ_mem).2 Complex.differentiable_sin.differentiableOn

theorem sc_eq {z : ℂ} (hz : z ≠ 0) : sc z = Complex.sin z / z := by
  rw [← mul_sc]; field_simp

theorem sc_neg (z : ℂ) : sc (-z) = sc z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [sc_eq hz, sc_eq (neg_ne_zero.2 hz), Complex.sin_neg, neg_div_neg_eq]

theorem sc_conj (z : ℂ) : sc (conj z) = conj (sc z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [sc_zero]
  · rw [sc_eq hz, sc_eq ((map_ne_zero _).2 hz), map_div₀, Complex.sin_conj]

theorem sc_im_ne (y : ℝ) : sc (y * I) ≠ 0 := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [sc_zero]
  · intro h
    have h1 := mul_sc (y * I)
    rw [h, mul_zero, Complex.sin_mul_I] at h1
    have h2 : Complex.sinh y = 0 := by simpa using h1.symm
    rw [← Complex.ofReal_sinh] at h2
    exact hy (Real.sinh_eq_zero.1 (by exact_mod_cast h2))

theorem norm_sin_le (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  have h1 : ‖cexp (-z * I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]; gcongr; simpa using le_abs_self z.im
  have h2 : ‖cexp (z * I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]; gcongr; simpa using neg_le_abs z.im
  rw [Complex.sin, norm_div, norm_mul, norm_I, mul_one, Complex.norm_ofNat]
  linarith [norm_sub_le (cexp (-z * I)) (cexp (z * I))]

theorem exists_sc_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ z : ℂ, (1 + ‖z‖) * ‖sc z‖ ≤ C * Real.exp |z.im| := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    differentiable_sc.continuous.continuousOn
  refine ⟨2 + 2 * |C|, by linarith [abs_nonneg C], fun z => ?_⟩
  have he : 1 ≤ Real.exp |z.im| := Real.one_le_exp (abs_nonneg _)
  rcases le_total ‖z‖ 1 with h | h
  · have h1 := (hC z (by simpa using h)).trans (le_abs_self C)
    calc _ ≤ 2 * |C| := mul_le_mul (by linarith) h1 (norm_nonneg _) (by norm_num)
      _ ≤ _ := by nlinarith [abs_nonneg C]
  · have h1 : ‖z‖ * ‖sc z‖ ≤ Real.exp |z.im| := by
      rw [← norm_mul, mul_sc]; exact norm_sin_le z
    calc _ ≤ 2 * (‖z‖ * ‖sc z‖) := by nlinarith [norm_nonneg (sc z)]
      _ ≤ _ := by nlinarith [abs_nonneg C]

/-- Even entire functions, real on the real line, of exponential type and with polynomial decay of
order `n` in horizontal strips. -/
structure EvMult (s : ℂ → ℂ) (n : ℕ) : Prop where
  d : Differentiable ℂ s
  even : ∀ k, s (-k) = s k
  symm : ∀ k, s (conj k) = conj (s k)
  bd : ∃ C : ℝ, 1 ≤ C ∧ ∀ k, (1 + ‖k‖) ^ n * ‖s k‖ ≤ C * Real.exp (C * |k.im|)

theorem EvMult.mul {s t : ℂ → ℂ} {n m : ℕ} (hs : EvMult s n) (ht : EvMult t m) :
    EvMult (fun k => s k * t k) (n + m) := by
  refine ⟨hs.d.mul ht.d, fun k => by rw [hs.even, ht.even], fun k => by
    rw [hs.symm, ht.symm, map_mul], ?_⟩
  obtain ⟨C, C1, hC⟩ := hs.bd
  obtain ⟨D, D1, hD⟩ := ht.bd
  refine ⟨C * D + C + D, by nlinarith, fun k => ?_⟩
  calc _ = ((1 + ‖k‖) ^ n * ‖s k‖) * ((1 + ‖k‖) ^ m * ‖t k‖) := by rw [norm_mul]; ring
    _ ≤ (C * Real.exp (C * |k.im|)) * (D * Real.exp (D * |k.im|)) :=
        mul_le_mul (hC k) (hD k) (by positivity) (by positivity)
    _ = (C * D) * Real.exp ((C + D) * |k.im|) := by rw [add_mul, Real.exp_add]; ring
    _ ≤ _ := by
        gcongr
        · nlinarith
        · nlinarith

theorem EvMult.const_mul {s : ℂ → ℂ} {n : ℕ} (hs : EvMult s n) (c : ℝ) :
    EvMult (fun k => (c : ℂ) * s k) n := by
  have : EvMult (fun _ => (c : ℂ)) 0 := ⟨by fun_prop, fun _ => rfl, fun _ => (conj_ofReal c).symm,
    1 + |c|, by linarith [abs_nonneg c], fun k => by
      have := Real.one_le_exp (x := (1 + |c|) * |k.im|) (by positivity)
      rw [pow_zero, one_mul, norm_real, Real.norm_eq_abs]
      nlinarith [abs_nonneg c]⟩
  simpa using this.mul hs

theorem EvMult.add {s t : ℂ → ℂ} {n : ℕ} (hs : EvMult s n) (ht : EvMult t n) :
    EvMult (fun k => s k + t k) n := by
  refine ⟨hs.d.add ht.d, fun k => by rw [hs.even, ht.even], fun k => by
    rw [hs.symm, ht.symm, map_add], ?_⟩
  obtain ⟨C, C1, hC⟩ := hs.bd
  obtain ⟨D, D1, hD⟩ := ht.bd
  refine ⟨C + D, by linarith, fun k => ?_⟩
  have e1 : Real.exp (C * |k.im|) ≤ Real.exp ((C + D) * |k.im|) := by gcongr; linarith
  have e2 : Real.exp (D * |k.im|) ≤ Real.exp ((C + D) * |k.im|) := by gcongr; linarith
  calc _ ≤ (1 + ‖k‖) ^ n * (‖s k‖ + ‖t k‖) := by gcongr; exact norm_add_le _ _
    _ = (1 + ‖k‖) ^ n * ‖s k‖ + (1 + ‖k‖) ^ n * ‖t k‖ := by ring
    _ ≤ C * Real.exp (C * |k.im|) + D * Real.exp (D * |k.im|) := add_le_add (hC k) (hD k)
    _ ≤ _ := by nlinarith

theorem mult_sc {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) : EvMult (fun k => sc (ε * k)) 1 := by
  obtain ⟨C, C1, hC⟩ := exists_sc_bound
  have hi : 1 ≤ ε⁻¹ := (one_le_inv₀ h0).2 h1
  refine ⟨differentiable_sc.comp (by fun_prop), fun k => by rw [mul_neg, sc_neg], fun k => by
    rw [← sc_conj, map_mul, conj_ofReal], ε⁻¹ * C, by nlinarith, fun k => ?_⟩
  have h2 := hC (ε * k)
  rw [norm_mul, norm_real, Real.norm_of_nonneg h0.le, im_ofReal_mul, abs_mul,
    abs_of_pos h0] at h2
  have e1 : Real.exp (ε * |k.im|) ≤ Real.exp (ε⁻¹ * C * |k.im|) := by
    gcongr; nlinarith
  calc _ = (1 + ‖k‖) * ‖sc (ε * k)‖ := by rw [pow_one]
    _ ≤ (ε⁻¹ * (1 + ε * ‖k‖)) * ‖sc (ε * k)‖ := by
        gcongr
        rw [mul_add, inv_mul_cancel_left₀ h0.ne']; linarith
    _ = ε⁻¹ * ((1 + ε * ‖k‖) * ‖sc (ε * k)‖) := by ring
    _ ≤ ε⁻¹ * (C * Real.exp (ε * |k.im|)) := by gcongr
    _ ≤ _ := by rw [← mul_assoc]; gcongr

theorem mult_sc4 {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) : EvMult (fun k => sc (ε * k) ^ 4) 4 := by
  have h := mult_sc h0 h1
  have := (h.mul h).mul (h.mul h)
  refine (funext fun k => ?_ : (fun k => sc (ε * k) ^ 4) = _) ▸ this
  ring

/-- Interpolation at the points `iq`. -/
theorem exists_interp {p : ℝ} (hp : 0 ≤ p) (E : Finset ℝ) (hE : ∀ q ∈ E, 0 ≤ q ∧ q ≠ p) :
    ∃ h : ℂ → ℂ, EvMult h 4 ∧ h (p * I) = 1 ∧ ∀ q ∈ E, h (q * I) = 0 := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : ℝ, sc (p * I) = c := by
    refine ⟨(sc (p * I)).re, ?_⟩
    have := sc_conj (p * I)
    rw [map_mul, conj_ofReal, conj_I, mul_neg, sc_neg] at this
    exact (conj_eq_iff_re.1 this.symm).symm
  have c0 : (c : ℂ) ≠ 0 := hc ▸ sc_im_ne p
  have h1 : EvMult sc 1 := by simpa using mult_sc one_pos le_rfl
  induction E using Finset.induction_on with
  | empty =>
    refine ⟨_, ((h1.mul h1).mul (h1.mul h1)).const_mul ((c ^ 4)⁻¹), ?_, by simp⟩
    simp only [hc]; push_cast; field_simp
  | insert q E hq ih =>
    obtain ⟨h, h4, hp1, h0⟩ := ih fun x hx => hE x (Finset.mem_insert_of_mem hx)
    obtain ⟨q0, qp⟩ := hE q (Finset.mem_insert_self _ _)
    have hd : q ^ 2 - p ^ 2 ≠ 0 := by
      have : q ^ 2 - p ^ 2 = (q - p) * (q + p) := by ring
      rw [this]
      refine mul_ne_zero (sub_ne_zero.2 qp) fun h => qp ?_
      have h5 : q + p = 0 := h
      rcases hp.eq_or_lt with h6 | h6 <;> linarith
    have hd' : (q : ℂ) ^ 2 - p ^ 2 ≠ 0 := by exact_mod_cast hd
    have hq2 : EvMult (fun k => (k ^ 2 + (q : ℂ) ^ 2) * (sc k * sc k)) 0 := by
      refine ⟨by have := differentiable_sc; fun_prop, fun k => by simp [sc_neg], fun k => by
        simp [sc_conj], ?_⟩
      obtain ⟨C, C1, hC⟩ := (h1.mul h1).bd
      refine ⟨(1 + q ^ 2) * C, by nlinarith [sq_nonneg q], fun k => ?_⟩
      have e1 : ‖k ^ 2 + (q : ℂ) ^ 2‖ ≤ (1 + q ^ 2) * (1 + ‖k‖) ^ (1 + 1) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_pow, norm_pow, norm_real, Real.norm_eq_abs, sq_abs]
        have h2 : 0 ≤ q ^ 2 * (2 * ‖k‖ + ‖k‖ ^ 2) := by positivity
        have h3 := norm_nonneg k
        rw [show (1 + 1 : ℕ) = 2 from rfl]
        linarith [show (1 + q ^ 2) * (1 + ‖k‖) ^ 2 =
          ‖k‖ ^ 2 + q ^ 2 + 1 + 2 * ‖k‖ + q ^ 2 * (2 * ‖k‖ + ‖k‖ ^ 2) by ring]
      rw [pow_zero, one_mul, norm_mul]
      calc _ ≤ ((1 + q ^ 2) * (1 + ‖k‖) ^ (1 + 1)) * ‖sc k * sc k‖ := by gcongr
        _ = (1 + q ^ 2) * ((1 + ‖k‖) ^ (1 + 1) * ‖sc k * sc k‖) := by ring
        _ ≤ (1 + q ^ 2) * (C * Real.exp (C * |k.im|)) :=
            mul_le_mul_of_nonneg_left (hC k) (by positivity)
        _ ≤ _ := by
          rw [← mul_assoc]
          gcongr
          nlinarith [sq_nonneg q]
    refine ⟨_, (hq2.const_mul ((q ^ 2 - p ^ 2) * c ^ 2)⁻¹).mul h4 |> fun H => by simpa using H, ?_, ?_⟩
    · simp only [hc, hp1, mul_pow, I_sq]
      field_simp; ring
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · simp [mul_pow]
      · simp only [h0 x hx, mul_zero]

/-- Bounded families of multipliers that converge to one and equal one at given points. -/
theorem exists_mult_family (P : Finset ℝ) (hP : ∀ p ∈ P, 0 ≤ p) :
    ∃ s : ℕ → ℂ → ℂ, (∀ n, EvMult (s n) 4) ∧ (∀ n, ∀ p ∈ P, s n (p * I) = 1) ∧
      (∃ C : ℝ, 1 ≤ C ∧ ∀ n k, ‖s n k‖ ≤ C * Real.exp (C * |k.im|)) ∧
      ∀ k, Tendsto (fun n => s n k) atTop (𝓝 1) := by
  classical
  have hex : ∀ p : ℝ, ∃ h : ℂ → ℂ, p ∈ P → EvMult h 4 ∧ h (p * I) = 1 ∧
      ∀ q ∈ P.erase p, h (q * I) = 0 := fun p => by
    by_cases hp : p ∈ P
    · obtain ⟨h, hh⟩ := exists_interp (hP p hp) (P.erase p) fun q hq =>
        ⟨hP q (Finset.mem_of_mem_erase hq), Finset.ne_of_mem_erase hq⟩
      exact ⟨h, fun _ => hh⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose h hh using hex
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ε0 : ∀ n, 0 < ε n := fun n => by positivity
  have ε1 : ∀ n, ε n ≤ 1 := fun n => by
    simp only [ε]; rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
  have εt : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have real_im : ∀ {s : ℂ → ℂ} {n}, EvMult s n → ∀ p : ℝ, s (p * I) = ((s (p * I)).re : ℂ) :=
    fun hs p => by
      have := hs.symm (p * I)
      rw [map_mul, conj_ofReal, conj_I, mul_neg, hs.even] at this
      exact (conj_eq_iff_re.1 this.symm).symm
  set c : ℕ → ℝ → ℝ := fun n p => 1 - (sc (ε n * (p * I)) ^ 4).re
  have hc : ∀ n p, (c n p : ℂ) = 1 - sc (ε n * (p * I)) ^ 4 := fun n p => by
    have := real_im (mult_sc4 (ε0 n) (ε1 n)) p
    simp only [c]; push_cast; rw [← this]
  have St : ∀ k : ℂ, Tendsto (fun n => sc (ε n * k) ^ 4) atTop (𝓝 1) := fun k => by
    have h1 : Tendsto (fun n => (ε n : ℂ) * k) atTop (𝓝 0) := by
      simpa using ((continuous_ofReal.tendsto 0).comp εt).mul_const k
    have h2 := ((differentiable_sc.continuous.tendsto 0).comp h1).pow 4
    rw [sc_zero, one_pow] at h2; exact h2
  have sumM : ∀ (Q : Finset ℝ), Q ⊆ P → ∀ n, EvMult (fun k => sc (ε n * k) ^ 4 +
      ∑ p ∈ Q, (c n p : ℂ) * h p k) 4 := fun Q => by
    induction Q using Finset.induction_on with
    | empty => intro _ n; simpa using mult_sc4 (ε0 n) (ε1 n)
    | insert q Q hq ih =>
      intro hQ n
      have := (ih (fun x hx => hQ (Finset.mem_insert_of_mem hx)) n).add
        (((hh q (hQ (Finset.mem_insert_self _ _))).1).const_mul (c n q))
      refine (funext fun k => ?_ : (fun k => sc (ε n * k) ^ 4 +
        ∑ p ∈ insert q Q, (c n p : ℂ) * h p k) = _) ▸ this
      rw [Finset.sum_insert hq]; ring
  refine ⟨fun n k => sc (ε n * k) ^ 4 + ∑ p ∈ P, (c n p : ℂ) * h p k, sumM P subset_rfl,
    fun n p hp => ?_, ?_, fun k => ?_⟩
  · have h0 : ∑ q ∈ P, (c n q : ℂ) * h q (p * I) = c n p * h p (p * I) :=
      Finset.sum_eq_single_of_mem p hp fun q hq hqp => by
        rw [(hh q hq).2.2 p (Finset.mem_erase.2 ⟨hqp.symm, hp⟩), mul_zero]
    beta_reduce
    rw [h0, (hh p hp).2.1, hc]
    ring
  · -- the uniform bound
    obtain ⟨C, C1, hC⟩ := exists_sc_bound
    have hS : ∀ n k, ‖sc (ε n * k) ^ 4‖ ≤ C ^ 4 * Real.exp (4 * |k.im|) := fun n k => by
      have h1 := hC (ε n * k)
      have h2 : |((ε n : ℂ) * k).im| ≤ |k.im| := by
        rw [im_ofReal_mul, abs_mul, abs_of_pos (ε0 n)]
        exact mul_le_of_le_one_left (abs_nonneg _) (ε1 n)
      have h3 : ‖sc (ε n * k)‖ ≤ C * Real.exp |k.im| :=
        calc _ ≤ (1 + ‖(ε n : ℂ) * k‖) * ‖sc (ε n * k)‖ :=
              le_mul_of_one_le_left (norm_nonneg _) (by linarith [norm_nonneg ((ε n : ℂ) * k)])
          _ ≤ _ := h1.trans (by gcongr)
      rw [norm_pow]
      calc _ ≤ (C * Real.exp |k.im|) ^ 4 := by gcongr
        _ = _ := by rw [mul_pow, ← Real.exp_natCast_mul]; norm_num
    have hcb : ∀ n p, |c n p| ≤ 1 + C ^ 4 * Real.exp (4 * |p|) := fun n p => by
      have h1 := hS n (p * I)
      have h2 : ‖(c n p : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖sc (ε n * (p * I)) ^ 4‖ := by
        rw [hc]; exact norm_sub_le _ _
      rw [norm_real, norm_one] at h2
      simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero] at h1
      exact h2.trans (by linarith)
    have hsum : ∀ (Q : Finset ℝ), Q ⊆ P → ∃ D : ℝ, 1 ≤ D ∧ ∀ n k,
        ‖∑ p ∈ Q, (c n p : ℂ) * h p k‖ ≤ D * Real.exp (D * |k.im|) := fun Q => by
      induction Q using Finset.induction_on with
      | empty => exact fun _ => ⟨1, le_rfl, fun n k => by simpa using (Real.exp_pos _).le⟩
      | insert q Q hq ih =>
        intro hQ
        obtain ⟨D, D1, hD⟩ := ih fun x hx => hQ (Finset.mem_insert_of_mem hx)
        obtain ⟨M, M1, hM⟩ := (hh q (hQ (Finset.mem_insert_self _ _))).1.bd
        set a := 1 + C ^ 4 * Real.exp (4 * |q|)
        have a1 : 1 ≤ a := le_add_of_nonneg_right (by positivity)
        refine ⟨D + a * M, by nlinarith, fun n k => ?_⟩
        rw [Finset.sum_insert hq]
        have h1 : ‖h q k‖ ≤ M * Real.exp (M * |k.im|) :=
          (le_mul_of_one_le_left (norm_nonneg _)
            (one_le_pow₀ (by linarith [norm_nonneg k]))).trans (hM k)
        have e1 : Real.exp (M * |k.im|) ≤ Real.exp ((D + a * M) * |k.im|) := by
          gcongr; nlinarith
        have e2 : Real.exp (D * |k.im|) ≤ Real.exp ((D + a * M) * |k.im|) := by
          gcongr; nlinarith
        calc _ ≤ ‖(c n q : ℂ) * h q k‖ + ‖∑ p ∈ Q, (c n p : ℂ) * h p k‖ := norm_add_le _ _
          _ ≤ a * (M * Real.exp ((D + a * M) * |k.im|)) + D * Real.exp ((D + a * M) * |k.im|) := by
              rw [norm_mul, norm_real]
              gcongr
              · exact hcb n q
              · exact h1.trans (by gcongr)
              · exact (hD n k).trans (by gcongr)
          _ = _ := by ring
    obtain ⟨D, D1, hD⟩ := hsum P subset_rfl
    have C4 : 1 ≤ C ^ 4 := one_le_pow₀ C1
    refine ⟨4 * C ^ 4 + D, by linarith, fun n k => ?_⟩
    have e1 : Real.exp (4 * |k.im|) ≤ Real.exp ((4 * C ^ 4 + D) * |k.im|) := by gcongr; linarith
    have e2 : Real.exp (D * |k.im|) ≤ Real.exp ((4 * C ^ 4 + D) * |k.im|) := by gcongr; linarith
    calc _ ≤ C ^ 4 * Real.exp (4 * |k.im|) + D * Real.exp (D * |k.im|) :=
          (norm_add_le _ _).trans (add_le_add (hS n k) (hD n k))
      _ ≤ C ^ 4 * Real.exp ((4 * C ^ 4 + D) * |k.im|) +
          D * Real.exp ((4 * C ^ 4 + D) * |k.im|) := by gcongr
      _ ≤ _ := by nlinarith [Real.exp_pos ((4 * C ^ 4 + D) * |k.im|)]
  · have h1 : Tendsto (fun n => ∑ p ∈ P, (c n p : ℂ) * h p k) atTop (𝓝 (∑ p ∈ P, 0 * h p k)) := by
      refine tendsto_finsetSum _ fun p _ => Tendsto.mul_const _ ?_
      simp only [hc]
      simpa using (St (p * I)).const_sub 1
    simpa using (St k).add h1

end RapidDecay
