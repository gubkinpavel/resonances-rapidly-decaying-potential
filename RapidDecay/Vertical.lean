module

public import RapidDecay.SegmentLog

/-!
# The growth of `𝒰` in the vertical direction

Lemma 8.1: if `g ≥ 0` is integrable at infinity and the zeros satisfy `N(Y) = O(Y^σ)`, then
`|𝒰(x+iy)| ≤ C (1+|x|)² exp(C(1+|y|)^σ)`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

variable {S : ℂ → ℕ} {σ A : ℝ} {q m p : ℕ} {Q : Polynomial ℝ}

theorem segment_integral_le {φ : ℝ → ℝ} (h : Integrable φ) (x : ℝ) {R : ℝ} (hR : 1 ≤ R) :
    IntervalIntegrable (fun t : ℝ => φ (x + R * t)) volume (-1) 1 ∧
      ∫ t in (-1 : ℝ)..1, |φ (x + R * t)| ≤ ∫ s, |φ s| := by
  have hR0 : 0 < R := by linarith
  constructor
  · have := ((h.comp_add_left x).comp_mul_left' hR0.ne')
    exact this.intervalIntegrable
  · have h0 : 0 ≤ ∫ s, |φ s| := integral_nonneg fun _ => abs_nonneg _
    rw [intervalIntegral.integral_comp_add_mul (fun s => |φ s|) hR0.ne' x, smul_eq_mul]
    have h1 : ∫ s in (x + R * (-1))..(x + R * 1), |φ s| ≤ ∫ s, |φ s| := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_le_integral h.abs (Eventually.of_forall fun _ => abs_nonneg _)
    have h2 : 0 ≤ ∫ s in (x + R * (-1))..(x + R * 1), |φ s| :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ => abs_nonneg _
    calc _ ≤ 1 * ∫ s in (x + R * (-1))..(x + R * 1), |φ s| := by
          gcongr; exact inv_le_one_of_one_le₀ hR
      _ ≤ _ := by rw [one_mul]; exact h1

/-- **Lemma 8.1** for the function without the factor `k^{2m}`. -/
theorem vertical_aux (h : GenSum 2 q S) (hS : ∀ z, S z ≠ 0 → z.im ≠ 0) (hs : IsSymmetric S)
    (hq : 2 * q < p) (hσ : σ < p) (hσ1 : 1 ≤ σ) (hN : RectGrowth S σ) (hQ : Q.natDegree ≤ q)
    (hm : m ≤ 1) (hi : IntegrableOn (logPot S q m Q) (Ioi 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℂ, ‖calU S q 0 Q k‖ ≤
      Real.exp (2 * (1 - (m : ℝ)) * Real.log (1 + |k.re|)) * Real.exp (C * (1 + |k.im|) ^ σ) := by
  obtain ⟨A, hA, hD⟩ := hN.discCount
  have h0 : S 0 = 0 := not_ne_iff.1 fun h1 => hS 0 h1 (by simp)
  set Qc := Q.map (algebraMap ℝ ℂ)
  obtain ⟨B, hB, hloc⟩ := local_form h h0 hq hσ (by linarith) hA hD Qc
    (Polynomial.natDegree_map_le.trans hQ)
  obtain ⟨κ, hκ, hpoly⟩ := poly_disc_le p
  obtain ⟨L, hL, hseg⟩ := segment_log
  set c : ℝ := 2 * (1 - (m : ℝ))
  have hc0 : 0 ≤ c := by
    have : (m : ℝ) ≤ 1 := by exact_mod_cast hm
    simp only [c]; linarith
  have hφ := integrable_logPot h hS hi
  set φ : ℝ → ℝ := fun x => Real.log ‖calU S q 0 Q x‖ - Real.log 4 - c * Real.log x
  set J := ∫ s, |φ s|
  have hJ : 0 ≤ J := integral_nonneg fun _ => abs_nonneg _
  set E : ℂ → ℂ := fun k => cexp (Qc.eval (k ^ 2)) * genProd 2 q S k
  have hUE : ∀ k, calU S q 0 Q k = 4 * E k := fun k => by
    rw [calU_eq, mul_zero, pow_zero, mul_one, mul_assoc]
    simp only [E, Qc, Polynomial.eval_map_algebraMap]
  have hEr : ∀ s : ℝ, genProd 2 q S s ≠ 0 := genProd_ne_zero_real h hS
  have hEr' : ∀ s : ℝ, E s ≠ 0 := fun s => mul_ne_zero (Complex.exp_ne_zero _) (hEr s)
  have hEφ : ∀ s : ℝ, Real.log ‖E s‖ = φ s + c * Real.log s := fun s => by
    simp only [φ]
    have h1 : ‖calU S q 0 Q s‖ = 4 * ‖E s‖ := by rw [hUE, norm_mul, norm_ofNat]
    rw [h1, Real.log_mul (by norm_num) (norm_ne_zero_iff.2 (hEr' s))]
    ring
  have hEc : ∀ k, ‖E (conj k)‖ = ‖E k‖ := fun k => by
    have := congrArg norm (calU_conj hs q 0 Q k)
    have e : ∀ k, ‖calU S q 0 Q k‖ = 4 * ‖E k‖ := fun k => by rw [hUE, norm_mul 4, norm_ofNat]
    rw [RCLike.norm_conj, e, e] at this
    exact mul_left_cancel₀ four_ne_zero this
  set M := κ * (J + c * L + 3 * B) + 2 * B
  have hM : 0 ≤ M := by positivity
  refine ⟨M + 3, by positivity, fun k => ?_⟩
  set x := k.re
  set R := 1 + |k.im|
  have hR : 1 ≤ R := by simp only [R]; linarith [abs_nonneg k.im]
  have hR0 : 0 < R := by linarith
  have hRσ : R ≤ R ^ σ := Real.self_le_rpow_of_one_le hR hσ1
  have hRσ1 : 1 ≤ R ^ σ := hR.trans hRσ
  obtain ⟨P, ν, dP, n1, n2, n3, hP⟩ := hloc x R hR
  set z : ℂ := (k.im / R : ℝ) * I
  have hz : ‖z‖ ≤ 1 := by
    rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hR0,
      div_le_one hR0]
    simp only [R]; linarith
  have hk : (x : ℂ) + R * z = k := by
    have : (R : ℂ) ≠ 0 := by exact_mod_cast hR0.ne'
    apply Complex.ext
    · simp [z, x]
    · simp [z]; field_simp
  have hk' : (x : ℂ) + R * conj z = conj k := by
    rw [← hk]; simp
  by_cases hg : genProd 2 q S k = 0
  · rw [hUE]; simp only [E, hg, mul_zero, norm_zero]; positivity
  have hE0 : E k ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) hg
  have hg' : genProd 2 q S (conj k) ≠ 0 := fun h1 => by
    have : E (conj k) = 0 := by simp only [E, h1, mul_zero]
    have h2 := hEc k
    rw [this, norm_zero] at h2
    exact hE0 (norm_eq_zero.1 h2.symm)
  have a1 := (abs_le.1 (hP z hz (by rwa [hk]))).2
  have a2 := (abs_le.1 (hP (conj z) (by rwa [RCLike.norm_conj]) (by rwa [hk']))).2
  have b1 := n1 z hz
  have b2 := n1 (conj z) (by rwa [RCLike.norm_conj])
  rw [hk] at a1
  rw [hk'] at a2
  change Real.log ‖E k‖ - _ - _ ≤ _ at a1
  change Real.log ‖E (conj k)‖ - _ - _ ≤ _ at a2
  rw [hEc] at a2
  set ℓ := c * Real.log (1 + |x|)
  have a3 := hpoly P ℓ dP z hz
  -- the integral over the segment
  obtain ⟨j1, j2⟩ := segment_integral_le hφ x hR
  obtain ⟨j3, j4⟩ := hseg x R hR
  have a4 : ∫ t in (-1 : ℝ)..1, |(P.eval (t : ℂ)).re - ℓ| ≤ (J + c * L + 3 * B) * R ^ σ := by
    have hPc : Continuous fun t : ℝ => |(P.eval (t : ℂ)).re - ℓ| := by fun_prop
    have hle : ∀ t ∈ Icc (-1 : ℝ) 1, |(P.eval (t : ℂ)).re - ℓ| ≤
        (|φ (x + R * t)| + c * |Real.log (x + R * t) - Real.log (1 + |x|)|) +
          (|ν t| + B * R ^ σ) := fun t ht => by
      have ht' : ‖(t : ℂ)‖ ≤ 1 := by rw [norm_real]; exact abs_le.2 ht
      have e1 : (x : ℂ) + R * t = ((x + R * t : ℝ) : ℂ) := by push_cast; ring
      have h2 := hP t ht' (by rw [e1]; exact hEr _)
      rw [e1] at h2
      change |Real.log ‖E ((x + R * t : ℝ) : ℂ)‖ - _ - _| ≤ _ at h2
      rw [hEφ] at h2
      have h3 := abs_le.1 h2
      have h4 := neg_abs_le (φ (x + R * t))
      have h5 := le_abs_self (φ (x + R * t))
      have h6 := neg_abs_le (ν t)
      have h7 := le_abs_self (ν t)
      have h8 := mul_le_mul_of_nonneg_left (le_abs_self (Real.log (x + R * t) - Real.log (1 + |x|))) hc0
      have h9 := mul_le_mul_of_nonneg_left (neg_abs_le (Real.log (x + R * t) - Real.log (1 + |x|))) hc0
      refine abs_le.2 ⟨?_, ?_⟩ <;> simp only [ℓ] <;> linarith
    refine (intervalIntegral.integral_mono_on (by norm_num) (hPc.intervalIntegrable _ _)
      ((j1.abs.add (j3.abs.const_mul c)).add (n2.abs.add intervalIntegrable_const)) hle).trans ?_
    rw [intervalIntegral.integral_add (j1.abs.add (j3.abs.const_mul c))
      (n2.abs.add intervalIntegrable_const), intervalIntegral.integral_add j1.abs
      (j3.abs.const_mul c), intervalIntegral.integral_add n2.abs intervalIntegrable_const,
      intervalIntegral.integral_const_mul]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    have h10 : c * ∫ t in (-1 : ℝ)..1, |Real.log (x + R * t) - Real.log (1 + |x|)| ≤
        c * L * R ^ σ := by
      rw [mul_assoc c L]
      exact mul_le_mul_of_nonneg_left (j4.trans (mul_le_mul_of_nonneg_left hRσ hL)) hc0
    have h11 : J ≤ J * R ^ σ := le_mul_of_one_le_right hJ hRσ1
    linarith
  have a5 : κ * ∫ t in (-1 : ℝ)..1, |(P.eval (t : ℂ)).re - ℓ| ≤
      κ * ((J + c * L + 3 * B) * R ^ σ) := by gcongr
  have a6 : Real.log ‖E k‖ ≤ ℓ + M * R ^ σ := by
    simp only [M]; linarith
  have a7 : ‖E k‖ ≤ Real.exp (ℓ + M * R ^ σ) := (Real.log_le_iff_le_exp (norm_pos_iff.2 hE0)).1 a6
  rw [hUE, norm_mul, norm_ofNat, ← Real.exp_add]
  have h4 : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
  calc _ ≤ Real.exp 3 * Real.exp (ℓ + M * R ^ σ) := by gcongr
    _ = Real.exp (3 + (ℓ + M * R ^ σ)) := by rw [← Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.2 (by simp only [ℓ, c]; linarith)

/-- **Lemma 8.1.** -/
theorem calU_vertical_bound (h : GenSum 2 q S) (hS : ∀ z, S z ≠ 0 → z.im ≠ 0) (hs : IsSymmetric S)
    (hq : 2 * q < p) (hσ : σ < p) (hσ1 : 1 ≤ σ) (hN : RectGrowth S σ) (hQ : Q.natDegree ≤ q)
    (hm : m ≤ 1) (hi : IntegrableOn (logPot S q m Q) (Ioi 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℂ, ‖calU S q m Q k‖ ≤
      (1 + |k.re|) ^ 2 * Real.exp (C * (1 + |k.im|) ^ σ) := by
  obtain ⟨C, hC, hb⟩ := vertical_aux h hS hs hq hσ hσ1 hN hQ hm hi
  refine ⟨C + 2, by positivity, fun k => ?_⟩
  have h1 : calU S q m Q k = k ^ (2 * m) * calU S q 0 Q k := by
    rw [calU_eq, calU_eq, mul_zero, pow_zero]; ring
  have hx : 1 ≤ 1 + |k.re| := by linarith [abs_nonneg k.re]
  have hy : 1 ≤ 1 + |k.im| := by linarith [abs_nonneg k.im]
  have h2 : ‖k‖ ≤ (1 + |k.re|) * (1 + |k.im|) :=
    (norm_le_abs_re_add_abs_im k).trans (by nlinarith [abs_nonneg k.re, abs_nonneg k.im])
  have h3 : (1 + |k.im|) ≤ (1 + |k.im|) ^ σ := Real.self_le_rpow_of_one_le hy hσ1
  have h4 : Real.exp (2 * (1 - (m : ℝ)) * Real.log (1 + |k.re|)) = (1 + |k.re|) ^ (2 * (1 - m)) := by
    rw [← Real.exp_log (show 0 < 1 + |k.re| by linarith), ← Real.exp_natCast_mul,
      Real.log_exp]
    congr 2
    push_cast [Nat.cast_sub hm]; ring
  have h5 : (1 + |k.im|) ^ (2 * m) ≤ Real.exp (2 * (1 + |k.im|) ^ σ) := by
    calc (1 + |k.im|) ^ (2 * m) ≤ (1 + |k.im|) ^ 2 := pow_le_pow_right₀ hy (by omega)
      _ ≤ Real.exp (1 + |k.im|) ^ 2 := by
          gcongr; linarith [Real.add_one_le_exp (1 + |k.im|)]
      _ = Real.exp (2 * (1 + |k.im|)) := by rw [← Real.exp_natCast_mul]; norm_num
      _ ≤ _ := by gcongr
  rw [h1, norm_mul, norm_pow]
  calc _ ≤ ((1 + |k.re|) * (1 + |k.im|)) ^ (2 * m) *
        ((1 + |k.re|) ^ (2 * (1 - m)) * Real.exp (C * (1 + |k.im|) ^ σ)) := by
        rw [← h4]; gcongr; exact hb k
    _ = (1 + |k.re|) ^ (2 * m + 2 * (1 - m)) * ((1 + |k.im|) ^ (2 * m) *
        Real.exp (C * (1 + |k.im|) ^ σ)) := by rw [mul_pow, pow_add]; ring
    _ = (1 + |k.re|) ^ 2 * ((1 + |k.im|) ^ (2 * m) * Real.exp (C * (1 + |k.im|) ^ σ)) := by
        rw [show 2 * m + 2 * (1 - m) = 2 by omega]
    _ ≤ (1 + |k.re|) ^ 2 * (Real.exp (2 * (1 + |k.im|) ^ σ) * Real.exp (C * (1 + |k.im|) ^ σ)) := by
        gcongr
    _ = _ := by rw [← Real.exp_add]; ring_nf

end RapidDecay
