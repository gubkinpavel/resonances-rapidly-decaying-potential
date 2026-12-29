module

public import RapidDecay.AreaMean
public import RapidDecay.Multiplier
public import RapidDecay.OuterData
public import RapidDecay.Defs

/-!
# Approximation of the numerator by functions decaying in strips

A numerator `b` that is square integrable on horizontal lines is the limit of numerators `b_n` that
decay in strips and satisfy the strict sign conditions, with uniform bounds on the lines.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

/-- Bounds on the integrals of `‖f‖ ^ 2` over the horizontal lines. -/
def LineL2 (f : ℂ → ℂ) (δ C : ℝ) : Prop :=
  ∀ y : ℝ, Integrable (fun u => ‖f (ln y u)‖ ^ 2) ∧
    ∫ u, ‖f (ln y u)‖ ^ 2 ≤ Real.exp (C * (1 + |y|) ^ rho δ)

variable {b : ℂ → ℂ} {δ C : ℝ} {K : Finset ℝ}

theorem one_le_rho (hδ : 0 < δ) : 1 ≤ rho δ := by
  unfold rho; linarith [one_div_pos.2 hδ]

theorem LineL2.strip (h : LineL2 b δ C) (hδ : 0 < δ) (hC : 0 ≤ C) (db : Differentiable ℂ b) (Y : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℂ, |k.im| ≤ Y → ‖b k‖ ≤ B := by
  have hρ := one_le_rho hδ
  set M := Real.exp (C * (2 + |Y|) ^ rho δ)
  refine ⟨√M, Real.sqrt_nonneg _, fun k hk => Real.le_sqrt_of_sq_le ?_⟩
  have := norm_le_of_lines (f := fun k => b k ^ 2) (k := k) (M := M) (db.pow 2) (Real.exp_pos _).le
    fun y hy => by
      obtain ⟨h1, h2⟩ := h y
      constructor
      · refine h1.mono' ((db.continuous.comp (continuous_ln y)).pow 2).aestronglyMeasurable
          (Eventually.of_forall fun u => by rw [norm_pow])
      · simp only [norm_pow]
        refine h2.trans ?_
        have h3 : |y| ≤ 1 + |Y| := by
          have := abs_sub_abs_le_abs_sub y k.im
          linarith [hk.trans (le_abs_self Y)]
        have h4 : 1 + |y| ≤ 2 + |Y| := by linarith
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) h4 (by linarith)) hC)
  rwa [norm_pow] at this

theorem EvMult.lineL2 {h : ℂ → ℂ} (hh : EvMult h 4) : ∃ D : ℝ, 1 ≤ D ∧ ∀ y : ℝ,
    Integrable (fun u => ‖h (ln y u)‖ ^ 2) ∧ ∫ u, ‖h (ln y u)‖ ^ 2 ≤ D * Real.exp (D * |y|) := by
  obtain ⟨C, C1, hC⟩ := hh.bd
  refine ⟨C ^ 2 * Real.pi + 2 * C, by nlinarith [Real.pi_gt_three], fun y => ?_⟩
  have hb : ∀ u, ‖h (ln y u)‖ ^ 2 ≤ (C * Real.exp (C * |y|)) ^ 2 * (1 + u ^ 2)⁻¹ := fun u => by
    have h1 := hC (ln y u)
    have him : (ln y u).im = y := by simp [ln]
    have hre : |u| ≤ ‖ln y u‖ := by simpa [ln] using abs_re_le_norm (ln y u)
    rw [him] at h1
    have h2 : (1 + u ^ 2) ≤ (1 + ‖ln y u‖) ^ 4 := by
      have h3 : u ^ 2 ≤ ‖ln y u‖ ^ 2 := by rw [← sq_abs u]; gcongr
      have h4 : 1 ≤ 1 + ‖ln y u‖ := by linarith [norm_nonneg (ln y u)]
      calc _ ≤ (1 + ‖ln y u‖) ^ 2 := by nlinarith [norm_nonneg (ln y u)]
        _ ≤ _ := pow_le_pow_right₀ h4 (by norm_num)
    have h5 : (1 + u ^ 2) * ‖h (ln y u)‖ ≤ C * Real.exp (C * |y|) :=
      (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans h1
    have h6 : (0 : ℝ) < 1 + u ^ 2 := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ h6]
    calc _ ≤ ‖h (ln y u)‖ ^ 2 * (1 + u ^ 2) ^ 2 := by gcongr; nlinarith [sq_nonneg u]
      _ = ((1 + u ^ 2) * ‖h (ln y u)‖) ^ 2 := by ring
      _ ≤ _ := by gcongr
  have hi := (integrable_inv_one_add_sq).const_mul ((C * Real.exp (C * |y|)) ^ 2)
  have i1 : Integrable (fun u => ‖h (ln y u)‖ ^ 2) :=
    hi.mono' ((hh.d.continuous.comp (continuous_ln y)).norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun u => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hb u)
  refine ⟨i1, (integral_mono i1 hi hb).trans ?_⟩
  rw [integral_const_mul, integral_univ_inv_one_add_sq, mul_pow, ← Real.exp_natCast_mul]
  have e : ((2 : ℕ) : ℝ) * (C * |y|) = (2 * C) * |y| := by push_cast; ring
  rw [e]
  have : Real.exp (2 * C * |y|) ≤ Real.exp ((C ^ 2 * Real.pi + 2 * C) * |y|) := by
    gcongr; nlinarith [Real.pi_pos, sq_nonneg C, mul_nonneg (sq_nonneg C) Real.pi_pos.le]
  calc _ = (C ^ 2 * Real.pi) * Real.exp (2 * C * |y|) := by ring
    _ ≤ _ := by gcongr; linarith

theorem stripDecay_mul_add {s h : ℂ → ℂ} (hB : ∀ Y : ℝ, ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℂ, |k.im| ≤ Y → ‖b k‖ ≤ B)
    (hs : EvMult s 4) (hh : EvMult h 4) : StripDecay fun k => b k * s k + h k := .of_four fun Y => by
  obtain ⟨B, B0, hB⟩ := hB Y
  obtain ⟨C, C1, hC⟩ := hs.bd
  obtain ⟨D, D1, hD⟩ := hh.bd
  refine ⟨B * (C * Real.exp (C * Y)) + D * Real.exp (D * Y), fun k hk => ?_⟩
  have hp : (0 : ℝ) < (1 + ‖k‖) ^ 4 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hp]
  calc _ ≤ (‖b k‖ * ‖s k‖ + ‖h k‖) * (1 + ‖k‖) ^ 4 := by
        gcongr; exact (norm_add_le _ _).trans (by rw [norm_mul])
    _ = ‖b k‖ * ((1 + ‖k‖) ^ 4 * ‖s k‖) + (1 + ‖k‖) ^ 4 * ‖h k‖ := by ring
    _ ≤ B * (C * Real.exp (C * |k.im|)) + D * Real.exp (D * |k.im|) :=
        add_le_add (mul_le_mul (hB k hk) (hC k) (by positivity) B0) (hD k)
    _ ≤ _ := by gcongr

theorem exists_approx (hδ : 0 < δ) (hC : 0 ≤ C) (db : Differentiable ℂ b)
    (sb : ∀ k, b (-conj k) = conj (b k)) (hpos : ∀ κ ∈ K, 0 < κ) (hz : ∀ κ ∈ K, Ub b (κ * I) = 0)
    (hs : ∀ κ ∈ K, 0 < (b (κ * I)).re * ∏ κ' ∈ K.erase κ, (κ - κ'))
    (ho : (b 0).re * ∏ κ ∈ K, (-κ) ≤ 0) (hL : LineL2 b δ C) :
    ∃ (bn : ℕ → ℂ → ℂ) (C' : ℝ), 1 ≤ C' ∧ (∀ n, Differentiable ℂ (bn n) ∧
      (∀ k, bn n (-conj k) = conj (bn n k)) ∧ StripDecay (bn n) ∧ SignK (bn n) K ∧
      LineL2 (bn n) δ C') ∧ ∀ k, Tendsto (fun n => bn n k) atTop (𝓝 (b k)) := by
  classical
  have hρ := one_le_rho hδ
  obtain ⟨s, sM, s1, ⟨M, M1, hM⟩, st⟩ := exists_mult_family (insert 0 K) fun p hp => by
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact le_rfl
    · exact (hpos p hp).le
  obtain ⟨h, hh, h1, h0⟩ := exists_interp (p := 0) le_rfl K fun q hq =>
    ⟨(hpos q hq).le, (hpos q hq).ne'⟩
  obtain ⟨D, D1, hD⟩ := hh.lineL2
  rw [ofReal_zero, zero_mul] at h1
  set P := ∏ κ ∈ K, (-κ)
  have P0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun κ hκ => neg_ne_zero.2 (hpos κ hκ).ne'
  set c : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) * -P
  have ct : Tendsto c atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (-P)
    rwa [zero_mul] at this
  have cb : ∀ n, |c n| ≤ |P| := fun n => by
    simp only [c]
    rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))]
    refine mul_le_of_le_one_left (abs_nonneg _) ?_
    rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
  have vK : ∀ n, ∀ κ ∈ K, b (κ * I) * s n (κ * I) + c n * h (κ * I) = b (κ * I) := fun n κ hκ => by
    rw [s1 n κ (Finset.mem_insert_of_mem hκ), h0 κ hκ]; ring
  have vK' : ∀ n, ∀ κ ∈ K, b (-(κ * I)) * s n (-(κ * I)) + c n * h (-(κ * I)) = b (-(κ * I)) :=
    fun n κ hκ => by
      rw [(sM n).even, hh.even, s1 n κ (Finset.mem_insert_of_mem hκ), h0 κ hκ]; ring
  have v0 : ∀ n, b 0 * s n 0 + c n * h 0 = b 0 + c n := fun n => by
    have := s1 n 0 (Finset.mem_insert_self _ _)
    rw [ofReal_zero, zero_mul] at this
    rw [this, h1]; ring
  refine ⟨fun n k => b k * s n k + c n * h k,
    C + 2 * M + D + (2 * M ^ 2 + 2 * P ^ 2 * D), by nlinarith [sq_nonneg P], fun n => ?_, fun k => ?_⟩
  · refine ⟨(db.mul (sM n).d).add (hh.d.const_mul _), fun k => ?_,
      stripDecay_mul_add (hL.strip hδ hC db) (sM n) (hh.const_mul (c n)), ?_, fun y => ?_⟩
    · beta_reduce
      rw [sb, (sM n).even, hh.even, (sM n).symm, hh.symm, map_add, map_mul, map_mul, conj_ofReal]
    · refine ⟨hpos, fun κ hκ => ?_, fun κ hκ => ?_, ?_⟩
      · have := hz κ hκ
        unfold Ub at this ⊢
        beta_reduce
        rw [vK n κ hκ, vK' n κ hκ]; exact this
      · beta_reduce; rw [vK n κ hκ]; exact hs κ hκ
      · beta_reduce; rw [v0, add_re, ofReal_re, add_mul]
        have : c n * P < 0 := by
          have h2 : c n * P = -(1 / ((n : ℝ) + 1) * P ^ 2) := by simp only [c]; ring
          rw [h2]; have := sq_pos_of_ne_zero P0
          have : 0 < 1 / ((n : ℝ) + 1) * P ^ 2 := by positivity
          linarith
        linarith
    · obtain ⟨i1, v1⟩ := hL y
      obtain ⟨i2, v2⟩ := hD y
      set E := Real.exp (M * |y|)
      have hb : ∀ u, ‖b (ln y u) * s n (ln y u) + c n * h (ln y u)‖ ^ 2 ≤
          2 * (M * E) ^ 2 * ‖b (ln y u)‖ ^ 2 + 2 * P ^ 2 * ‖h (ln y u)‖ ^ 2 := fun u => by
        have h3 : ‖s n (ln y u)‖ ≤ M * E := by
          have := hM n (ln y u)
          rwa [show (ln y u).im = y by simp [ln]] at this
        have h4 : ‖b (ln y u) * s n (ln y u) + c n * h (ln y u)‖ ≤
            ‖b (ln y u)‖ * (M * E) + |P| * ‖h (ln y u)‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs]
          exact add_le_add (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (cb n) (norm_nonneg _))
        calc _ ≤ (‖b (ln y u)‖ * (M * E) + |P| * ‖h (ln y u)‖) ^ 2 := by gcongr
          _ ≤ 2 * ((‖b (ln y u)‖ * (M * E)) ^ 2 + (|P| * ‖h (ln y u)‖) ^ 2) := add_sq_le
          _ = _ := by rw [mul_pow |P|, sq_abs]; ring
      have i3 := (i1.const_mul (2 * (M * E) ^ 2)).add (i2.const_mul (2 * P ^ 2))
      have cc : Continuous fun u => b (ln y u) * s n (ln y u) + c n * h (ln y u) :=
        ((db.mul (sM n).d).add (hh.d.const_mul _)).continuous.comp (continuous_ln y)
      have i4 : Integrable fun u => ‖b (ln y u) * s n (ln y u) + c n * h (ln y u)‖ ^ 2 :=
        i3.mono' (cc.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun u => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hb u)
      refine ⟨i4, (integral_mono i4 i3 hb).trans ?_⟩
      simp only [Pi.add_apply]
      rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul]
      set Y := (1 + |y|) ^ rho δ
      have hY : 1 + |y| ≤ Y := by
        have := Real.rpow_le_rpow_of_exponent_le (x := 1 + |y|) (by linarith [abs_nonneg y]) hρ
        rwa [Real.rpow_one] at this
      have hy := abs_nonneg y
      set T := C + 2 * M + D
      have T0 : 0 ≤ T := by positivity
      have e1 : (M * E) ^ 2 * Real.exp (C * Y) ≤ M ^ 2 * Real.exp (T * Y) := by
        rw [mul_pow, ← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
        gcongr
        push_cast
        nlinarith
      have e2 : D * Real.exp (D * |y|) ≤ D * Real.exp (T * Y) := by
        gcongr
        · linarith
        · linarith
      have hK : 0 ≤ 2 * M ^ 2 + 2 * P ^ 2 * D := by positivity
      calc _ ≤ 2 * (M * E) ^ 2 * Real.exp (C * Y) + 2 * P ^ 2 * (D * Real.exp (D * |y|)) := by
            gcongr
        _ ≤ 2 * (M ^ 2 * Real.exp (T * Y)) + 2 * P ^ 2 * (D * Real.exp (T * Y)) := by
            rw [mul_assoc 2]; gcongr
        _ = (2 * M ^ 2 + 2 * P ^ 2 * D) * Real.exp (T * Y) := by ring
        _ ≤ Real.exp ((2 * M ^ 2 + 2 * P ^ 2 * D) * Y) * Real.exp (T * Y) := by
            gcongr
            have := Real.add_one_le_exp ((2 * M ^ 2 + 2 * P ^ 2 * D) * Y)
            nlinarith
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
  · have t1 := (st k).const_mul (b k)
    have t2 := ((continuous_ofReal.tendsto 0).comp ct).mul_const (h k)
    simpa using t1.add t2

end RapidDecay
