module

public import RapidDecay.CompactBound
public import RapidDecay.FullSmooth

/-!
# The growth of `𝒰` in the plane for a multiset with `O(r)` points

The bound of the product in the half-planes `|Im k| ≥ 1` is extended to the strip `|Im k| ≤ 1` by
the Phragmén–Lindelöf principle. For an admissible pair, `𝒰(k) - 4k²` is bounded by
`(1 + |Re k|)² e^{C (1 + |Im k|)}`.
-/

@[expose] public section

noncomputable section

open Filter Topology Complex Set MeasureTheory Asymptotics

namespace RapidDecay

variable {S : ℂ → ℕ} {G : ℝ → ℝ} {m : ℕ} {Q : Polynomial ℝ}

/-- Growth of the product, a rough bound. -/
theorem prod_rough (hD : DiscGrowth S 1) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ k : ℂ, ‖genProd 2 0 S k‖ ≤ Real.exp (C * (1 + ‖k‖) ^ 2) := by
  have hG : GenSum 2 0 S := hD.genSum zero_le_one (by norm_num)
  obtain ⟨C, hC, h⟩ := hG.norm_le (a := 3 / 4) (by norm_num) (by norm_num) (by norm_num)
    (hD.summable zero_le_one (by norm_num))
  refine ⟨C, hC, fun k => (h k).trans (Real.exp_le_exp.2 ?_)⟩
  gcongr
  have h1 : 1 ≤ 1 + ‖k‖ := by linarith [norm_nonneg k]
  calc ‖k‖ ^ ((2 : ℕ) * (3 / 4) : ℝ) ≤ (1 + ‖k‖) ^ ((2 : ℕ) * (3 / 4) : ℝ) := by
        gcongr; linarith
    _ ≤ (1 + ‖k‖) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    _ = _ := Real.rpow_two _

/-- The bound of the product in the plane. -/
theorem prod_bound_plane (hS : ∀ z, S z ≠ 0 → z.im ≠ 0) (hD : DiscGrowth S 1) (n : ℕ)
    (hGi : Integrable G) (hG0 : ∀ t, 0 ≤ G t) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ t : ℝ, ‖genProd 2 0 S t‖ ≤ Real.exp (A + n * Real.log (1 + |t|) + G t)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℂ,
      ‖genProd 2 0 S k‖ ≤ (1 + |k.re|) ^ n * Real.exp (C * (1 + |k.im|)) := by
  have hG : GenSum 2 0 S := hD.genSum zero_le_one (by norm_num)
  obtain ⟨C, hC, h1⟩ := prod_bound hS hD n hGi hG0 hA0 hA
  obtain ⟨C', hC', h2⟩ := prod_rough hD
  have hneg : ∀ k, genProd 2 0 S (-k) = genProd 2 0 S k := fun k => by
    simp [genProd, genFac_two_zero, neg_div]
  have hout : ∀ k : ℂ, 1 ≤ |k.im| →
      ‖genProd 2 0 S k‖ ≤ (1 + |k.re|) ^ n * Real.exp (C * (1 + |k.im|)) := fun k hk => by
    rcases le_total 0 k.im with h | h
    · rw [abs_of_nonneg h] at hk ⊢; exact h1 k hk
    · rw [abs_of_nonpos h] at hk ⊢
      have := h1 (-k) (by simpa using hk)
      simpa [hneg] using this
  have hden : ∀ k : ℂ, |k.im| ≤ 1 → 1 + |k.re| ≤ 2 * ‖k + 2 * I‖ ∧ 1 ≤ ‖k + 2 * I‖ ∧
      ‖k + 2 * I‖ ≤ 3 * (1 + |k.re|) := fun k hk => by
    have h3 := abs_re_le_norm (k + 2 * I)
    have h4 := abs_im_le_norm (k + 2 * I)
    have h5 := norm_le_abs_re_add_abs_im (k + 2 * I)
    simp only [add_re, mul_re, re_ofNat, I_re, mul_zero, im_ofNat, I_im, mul_one, sub_self, add_zero,
      add_im, mul_im] at h3 h4 h5
    have h6 := abs_le.1 hk
    rw [abs_of_nonneg (show 0 ≤ k.im + 2 by linarith)] at h4 h5
    refine ⟨by linarith, by linarith, by linarith [abs_nonneg k.re]⟩
  set f : ℂ → ℂ := fun k => genProd 2 0 S k / (k + 2 * I) ^ n
  have hnf : ∀ k, ‖f k‖ = ‖genProd 2 0 S k‖ / ‖k + 2 * I‖ ^ n := fun k => by
    simp only [f, norm_div, norm_pow]
  have hbd : ∀ k : ℂ, |k.im| = 1 → ‖f k‖ ≤ 2 ^ n * Real.exp (C * 2) := fun k hk => by
    obtain ⟨h3, h4, -⟩ := hden k hk.le
    rw [hnf, div_le_iff₀ (by positivity)]
    refine (hout k hk.ge).trans ?_
    rw [hk, show (1 : ℝ) + 1 = 2 by norm_num]
    calc _ ≤ (2 * ‖k + 2 * I‖) ^ n * Real.exp (C * 2) := by gcongr
      _ = _ := by rw [mul_pow]; ring
  have hstrip : ∀ k : ℂ, |k.im| ≤ 1 → ‖f k‖ ≤ 2 ^ n * Real.exp (C * 2) := fun k hk => by
    refine PhragmenLindelof.horizontal_strip (a := -1) (b := 1) ?_ ⟨1, ?_, 2 * C' * 4, ?_⟩
      (fun z hz => hbd z (by rw [hz]; norm_num)) (fun z hz => hbd z (by rw [hz]; norm_num))
      (abs_le.1 hk).1 (abs_le.1 hk).2
    · have hcl : closure (im ⁻¹' Ioo (-1 : ℝ) 1) ⊆ {z : ℂ | |z.im| ≤ 1} :=
        closure_minimal (fun z hz => abs_le.2 ⟨hz.1.le, hz.2.le⟩)
          (isClosed_le (continuous_abs.comp continuous_im) continuous_const)
      refine DifferentiableOn.diffContOnCl fun z hz => ?_
      have h3 : z + 2 * I ≠ 0 := norm_pos_iff.1 (by linarith [(hden z (hcl hz)).2.1])
      have h4 : DifferentiableAt ℂ (fun k : ℂ => (k + 2 * I) ^ n) z := by fun_prop
      exact (hG.differentiable.differentiableAt.fun_div h4
        (pow_ne_zero n h3)).differentiableWithinAt
    · rw [lt_div_iff₀ (by norm_num)]; linarith [Real.pi_gt_three]
    · refine IsBigO.of_bound 1 (mem_inf_of_right (mem_principal.2 fun z hz => ?_))
      have hz1 : |z.im| ≤ 1 := abs_le.2 ⟨hz.1.le, hz.2.le⟩
      change ‖f z‖ ≤ 1 * ‖Real.exp (2 * C' * 4 * Real.exp (1 * |z.re|))‖
      rw [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le, hnf, one_mul]
      refine (div_le_self (norm_nonneg _) (one_le_pow₀ (hden z hz1).2.1)).trans ?_
      refine (h2 z).trans (Real.exp_le_exp.2 ?_)
      have h3 := norm_le_abs_re_add_abs_im z
      have h4 := Real.quadratic_le_exp_of_nonneg (abs_nonneg z.re)
      have h5 : (1 + ‖z‖) ^ 2 ≤ (2 + |z.re|) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h6 : (2 + |z.re|) ^ 2 ≤ 8 * Real.exp |z.re| := by nlinarith [abs_nonneg z.re]
      calc _ ≤ C' * (8 * Real.exp |z.re|) := by gcongr; exact h5.trans h6
        _ = _ := by ring
  refine ⟨2 * C + 6 * n, by positivity, fun k => ?_⟩
  have hy := abs_nonneg k.im
  rcases le_total 1 |k.im| with hk | hk
  · refine (hout k hk).trans ?_
    gcongr
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  · obtain ⟨-, h3, h4⟩ := hden k hk
    have h5 := hstrip k hk
    rw [hnf, div_le_iff₀ (by positivity)] at h5
    refine h5.trans ?_
    calc _ ≤ 2 ^ n * Real.exp (C * 2) * (3 * (1 + |k.re|)) ^ n := by gcongr
      _ = (1 + |k.re|) ^ n * (Real.exp (C * 2) * 6 ^ n) := by
          rw [mul_pow, show (6 : ℝ) = 2 * 3 by norm_num, mul_pow]; ring
      _ ≤ (1 + |k.re|) ^ n * (Real.exp (C * 2) * Real.exp (n * 6)) := by
          gcongr
          rw [Real.exp_natCast_mul]
          gcongr
          linarith [Real.add_one_le_exp (6 : ℝ)]
      _ ≤ _ := by
          rw [← Real.exp_add]; gcongr
          have : 0 ≤ (2 * C + 6 * n) * |k.im| := by positivity
          linarith

theorem plane_sub_sq {f : ℂ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k : ℂ, ‖f k‖ ≤ (1 + |k.re|) ^ 2 * Real.exp (C * (1 + |k.im|))) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ k : ℂ, ‖f k - 4 * k ^ 2‖ ≤
      (1 + |k.re|) ^ 2 * Real.exp (C' * (1 + |k.im|)) := by
  refine ⟨C + 8, by positivity, fun k => ?_⟩
  have hx := abs_nonneg k.re
  have hy := abs_nonneg k.im
  have h2 : ‖k‖ ≤ (1 + |k.re|) * (1 + |k.im|) :=
    (norm_le_abs_re_add_abs_im k).trans (by nlinarith)
  have h3 : (1 + |k.im|) ^ 2 ≤ Real.exp (2 * (1 + |k.im|)) := by
    calc _ ≤ Real.exp (1 + |k.im|) ^ 2 := by
          gcongr; linarith [Real.add_one_le_exp (1 + |k.im|)]
      _ = _ := by rw [← Real.exp_natCast_mul]; norm_num
  have h4 : 1 ≤ Real.exp (C * (1 + |k.im|)) := Real.one_le_exp (by positivity)
  have h5 : 1 ≤ Real.exp (2 * (1 + |k.im|)) := Real.one_le_exp (by positivity)
  have h6 : (5 : ℝ) ≤ Real.exp (6 * (1 + |k.im|)) := by
    linarith [Real.add_one_le_exp (6 * (1 + |k.im|))]
  have h7 : Real.exp (C * (1 + |k.im|)) + 4 * Real.exp (2 * (1 + |k.im|)) ≤
      Real.exp ((C + 8) * (1 + |k.im|)) := by
    rw [show (C + 8) * (1 + |k.im|) = C * (1 + |k.im|) + 2 * (1 + |k.im|) + 6 * (1 + |k.im|) by
      ring, Real.exp_add, Real.exp_add]
    calc _ ≤ Real.exp (C * (1 + |k.im|)) * Real.exp (2 * (1 + |k.im|)) * 5 := by nlinarith
      _ ≤ _ := by gcongr
  calc _ ≤ ‖f k‖ + ‖4 * k ^ 2‖ := norm_sub_le _ _
    _ ≤ (1 + |k.re|) ^ 2 * Real.exp (C * (1 + |k.im|)) +
        4 * ((1 + |k.re|) * (1 + |k.im|)) ^ 2 := by
        rw [norm_mul, norm_pow, norm_ofNat]; gcongr; exact h k
    _ = (1 + |k.re|) ^ 2 * (Real.exp (C * (1 + |k.im|)) + 4 * (1 + |k.im|) ^ 2) := by ring
    _ ≤ (1 + |k.re|) ^ 2 * (Real.exp (C * (1 + |k.im|)) + 4 * Real.exp (2 * (1 + |k.im|))) := by
        gcongr
    _ ≤ _ := by gcongr

/-- `𝒰(x) - 4x²` is integrable on the real line. -/
theorem integrable_calU_sub (hG : GenSum 2 0 S) (hS : ∀ z, S z ≠ 0 → z.im ≠ 0) (hs : IsSymmetric S)
    (hm : m ≤ 1) (hg : ∀ x : ℝ, 0 < x → 0 ≤ logPot S 0 m Q x)
    (hi : IntegrableOn (fun x => x ^ 2 * logPot S 0 m Q x) (Ioi 1)) {C : ℝ}
    (hb : ∀ k : ℂ, ‖calU S 0 m Q k‖ ≤ (1 + |k.re|) ^ 2 * Real.exp (C * (1 + |k.im|))) :
    Integrable fun x : ℝ => ‖calU S 0 m Q x - 4 * (x : ℂ) ^ 2‖ := by
  set g := logPot S 0 m Q
  have hexp : ∀ x : ℝ, 1 < x → Real.exp (g x) ≤ Real.exp C := fun x hx1 => by
    have hx0 : 0 < x := by linarith
    have h1 := hb x
    rw [← exp_logPot hG hS hm Q hx0, ofReal_re, ofReal_im, abs_zero, add_zero, mul_one,
      abs_of_pos hx0] at h1
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 4 * x ^ 2)
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    nlinarith
  have hc : Continuous fun x : ℝ => ‖calU S 0 m Q x - 4 * (x : ℂ) ^ 2‖ :=
    (((differentiable_calU hG m Q).continuous.comp continuous_ofReal).sub (by fun_prop)).norm
  refine integrable_of_even_tail hc (fun x => by rw [ofReal_neg, calU_neg, neg_sq]) ?_
  refine (hi.const_mul (4 * Real.exp C)).mono' hc.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx1 : 1 < x := hx
  have hx0 : 0 < x := by linarith
  have h2 := hexp x hx1
  have hg0 := hg x hx0
  have h3 : Real.exp (g x) - 1 ≤ g x * Real.exp C := by
    have h4 := Real.add_one_le_exp (-g x)
    have h5 : Real.exp (g x) * Real.exp (-g x) = 1 := by rw [← Real.exp_add]; simp
    have h6 : Real.exp (g x) - 1 ≤ g x * Real.exp (g x) := by
      nlinarith [Real.exp_pos (g x)]
    exact h6.trans (mul_le_mul_of_nonneg_left h2 hg0)
  rw [Real.norm_of_nonneg (norm_nonneg _), norm_calU_sub hG hS hs hm hg hx0]
  calc _ ≤ 4 * x ^ 2 * (g x * Real.exp C) := by gcongr
    _ = _ := by ring

/-- The bounds of `𝒰` for an admissible pair. -/
theorem compact_bounds (hS : ∀ z, S z ≠ 0 → z.im ≠ 0) (hs : IsSymmetric S) (hD : DiscGrowth S 1)
    (hA : Admissible S 0 m Q fun x => x ^ 2) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℂ, ‖calU S 0 m Q k - 4 * k ^ 2‖ ≤
      (1 + |k.re|) ^ 2 * Real.exp (C * (1 + |k.im|))) ∧
    Integrable fun x : ℝ => ‖calU S 0 m Q x - 4 * (x : ℂ) ^ 2‖ := by
  obtain ⟨hm, hQ, hg, hi⟩ := hA
  have hG : GenSum 2 0 S := hD.genSum zero_le_one (by norm_num)
  set g := logPot S 0 m Q
  have hgi : IntegrableOn g (Ioi 1) := by
    have e : ∀ x ∈ Ioi (1 : ℝ), (x ^ 2)⁻¹ * (x ^ 2 * g x) = g x := fun x hx => by
      have : 0 < x := one_pos.trans hx
      field_simp
    refine hi.mono' (((by fun_prop : Measurable fun x : ℝ => (x ^ 2)⁻¹).aestronglyMeasurable.mul
      hi.aestronglyMeasurable).congr ((ae_restrict_mem measurableSet_Ioi).mono e)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : (1 : ℝ) < x := hx
    have hx0 : 0 < x := one_pos.trans hx
    rw [Real.norm_of_nonneg (hg x hx0)]
    exact le_mul_of_one_le_left (hg x hx0) (by nlinarith)
  -- the constant polynomial
  set c := Q.eval 0
  have hQ0 : ∀ x : ℝ, Q.eval x = c := fun x => by
    rw [Polynomial.eq_C_of_natDegree_le_zero hQ]; simp [c, Polynomial.coeff_zero_eq_eval_zero]
  have hU : ∀ k : ℂ, ‖calU S 0 m Q k‖ = 4 * Real.exp c * ‖k‖ ^ (2 * m) * ‖genProd 2 0 S k‖ :=
    fun k => by
      have h1 : Polynomial.aeval (k ^ 2) Q = (c : ℂ) := by
        rw [Polynomial.eq_C_of_natDegree_le_zero hQ, Polynomial.aeval_C]
        simp [c, Polynomial.coeff_zero_eq_eval_zero]
      rw [calU_eq, h1, norm_mul, norm_mul, norm_mul, Complex.norm_exp, norm_pow, ofReal_re,
        norm_ofNat]; ring
  -- the bound on the real line
  set G0 : ℝ → ℝ := (Ioi 1).indicator g
  have hG0i : Integrable G0 := (integrable_indicator_iff measurableSet_Ioi).2 hgi
  have hG0n : ∀ t, 0 ≤ G0 t := indicator_nonneg fun x hx => hg x (one_pos.trans hx)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hG.differentiable.continuous.comp continuous_ofReal).continuousOn
  have hneg : ∀ k, genProd 2 0 S (-k) = genProd 2 0 S k := fun k => by
    simp [genProd, genFac_two_zero, neg_div]
  have hpos : ∀ t : ℝ, 1 < t → ‖genProd 2 0 S t‖ ≤
      Real.exp (|B| + |c| + (2 * (1 - m) : ℕ) * Real.log (1 + |t|) + G0 t) := fun t ht => by
    have ht0 : 0 < t := by linarith
    have h1 := exp_logPot hG hS hm Q ht0
    rw [hU, norm_real, Real.norm_of_nonneg ht0.le] at h1
    have h2 : ‖genProd 2 0 S t‖ = Real.exp (-c) * t ^ (2 * (1 - m)) * Real.exp (g t) := by
      have h3 : t ^ 2 = t ^ (2 * m) * t ^ (2 * (1 - m)) := by
        rw [← pow_add]; congr 1; omega
      have h4 : Real.exp c * Real.exp (-c) = 1 := by rw [← Real.exp_add]; simp
      have h5 : (4 * Real.exp c * t ^ (2 * m)) ≠ 0 := by positivity
      apply mul_left_cancel₀ h5
      rw [← h1, h3]
      linear_combination (-(4 * t ^ (2 * m) * t ^ (2 * (1 - m)) * Real.exp (g t))) * h4
    rw [h2, show G0 t = g t from indicator_of_mem (mem_Ioi.2 ht) g, Real.exp_add, Real.exp_add,
      Real.exp_natCast_mul, Real.exp_log (by positivity)]
    gcongr
    · linarith [neg_abs_le c, abs_nonneg B]
    · linarith [le_abs_self t]
  have hreal : ∀ t : ℝ, ‖genProd 2 0 S t‖ ≤ Real.exp (|B| + |c| +
      (2 * (1 - m) : ℕ) * Real.log (1 + |t|) + (G0 t + G0 (-t))) := fun t => by
    have hl : 0 ≤ ((2 * (1 - m) : ℕ) : ℝ) * Real.log (1 + |t|) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith [abs_nonneg t]))
    rcases le_or_gt |t| 1 with ht | ht
    · refine (hB t (abs_le.1 ht)).trans ?_
      have := Real.add_one_le_exp |B|
      refine ((le_abs_self B).trans (by linarith)).trans (Real.exp_le_exp.2 ?_)
      linarith [abs_nonneg c, hG0n t, hG0n (-t)]
    · rcases lt_abs.1 ht with h | h
      · refine (hpos t h).trans (Real.exp_le_exp.2 ?_)
        linarith [hG0n (-t)]
      · have h1 := hpos (-t) h
        rw [ofReal_neg, hneg, abs_neg] at h1
        refine h1.trans (Real.exp_le_exp.2 ?_)
        linarith [hG0n t]
  obtain ⟨C, hC, hb⟩ := prod_bound_plane hS hD (2 * (1 - m)) (hG0i.add hG0i.comp_neg)
    (fun t => add_nonneg (hG0n t) (hG0n (-t))) (by positivity) hreal
  have hUb : ∀ k : ℂ, ‖calU S 0 m Q k‖ ≤
      (1 + |k.re|) ^ 2 * Real.exp ((C + 6 + |c|) * (1 + |k.im|)) := fun k => by
    have hx := abs_nonneg k.re
    have hy := abs_nonneg k.im
    have h2 : ‖k‖ ≤ (1 + |k.re|) * (1 + |k.im|) :=
      (norm_le_abs_re_add_abs_im k).trans (by nlinarith)
    have h3 : (1 + |k.im|) ^ (2 * m) ≤ Real.exp (2 * (1 + |k.im|)) := by
      calc _ ≤ (1 + |k.im|) ^ 2 := pow_le_pow_right₀ (by linarith) (by omega)
        _ ≤ Real.exp (1 + |k.im|) ^ 2 := by
          gcongr; linarith [Real.add_one_le_exp (1 + |k.im|)]
        _ = _ := by rw [← Real.exp_natCast_mul]; norm_num
    have h4 : 4 * Real.exp c ≤ Real.exp ((4 + |c|) * (1 + |k.im|)) := by
      have h5 : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
      calc _ ≤ Real.exp 4 * Real.exp |c| := by gcongr; exact le_abs_self c
        _ ≤ _ := by
          rw [← Real.exp_add]; gcongr
          exact le_mul_of_one_le_right (by positivity) (by linarith)
    rw [hU]
    calc _ ≤ Real.exp ((4 + |c|) * (1 + |k.im|)) * ((1 + |k.re|) * (1 + |k.im|)) ^ (2 * m) *
          ((1 + |k.re|) ^ (2 * (1 - m)) * Real.exp (C * (1 + |k.im|))) := by
          gcongr; exact hb k
      _ = (1 + |k.re|) ^ (2 * m + 2 * (1 - m)) * (Real.exp ((4 + |c|) * (1 + |k.im|)) *
          (1 + |k.im|) ^ (2 * m) * Real.exp (C * (1 + |k.im|))) := by rw [mul_pow, pow_add]; ring
      _ = (1 + |k.re|) ^ 2 * (Real.exp ((4 + |c|) * (1 + |k.im|)) *
          (1 + |k.im|) ^ (2 * m) * Real.exp (C * (1 + |k.im|))) := by
          rw [show 2 * m + 2 * (1 - m) = 2 by omega]
      _ ≤ (1 + |k.re|) ^ 2 * (Real.exp ((4 + |c|) * (1 + |k.im|)) *
          Real.exp (2 * (1 + |k.im|)) * Real.exp (C * (1 + |k.im|))) := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  exact ⟨plane_sub_sq (by positivity) hUb, integrable_calU_sub hG hS hs hm hg hi hUb⟩

end RapidDecay
