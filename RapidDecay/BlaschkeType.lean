module

public import RapidDecay.TypeCount

/-!
# The Blaschke condition implies exponential type

Under the Blaschke condition `n(r) = O(r²)`, so `w = p e^P Π` with a product of genus two and `deg P ≤ 2`.
In the quotient `w(k)/w(-k)` the quadratic terms cancel, and in the lower half-plane
`|Π(k)| ≤ |Π(-k)| exp(2|Im k| ∑ |Im λ|/|λ|²)`. Since `w(-k) = O(1+|k|)` there, `w` has exponential type.
-/

@[expose] public section

noncomputable section

open Filter Topology Complex Set
open scoped ComplexConjugate

namespace RapidDecay

variable {S : ℂ → ℕ} {V : ℝ → ℝ}

theorem primE_two_quotient {k z : ℂ} (hk : k.im ≤ 0) (hz : z.im < 0) :
    ‖primE 2 (k / z)‖ * ‖primE 2 (-conj k / z)‖ ≤
      ‖primE 2 (-k / z)‖ * ‖primE 2 (conj k / z)‖ * Real.exp (4 * (-k.im) * (-z.im / ‖z‖ ^ 2)) := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have e : ∀ v : ℂ, ‖primE 2 v‖ = ‖1 - v‖ * Real.exp (v + v ^ 2 / 2).re := fun v => by
    rw [primE, norm_mul, Complex.norm_exp]; norm_num [Finset.sum_Icc_succ_top]
  have h1 : ∀ v : ℂ, ‖1 - v / z‖ = ‖z - v‖ / ‖z‖ := fun v => by
    rw [← norm_div, sub_div, div_self hz0]
  have key : ∀ v w : ℂ, v.re = w.re → w.im ≤ 0 → v.im = -w.im → ‖z - w‖ ≤ ‖z - v‖ :=
    fun v w h2 h3 h4 => by
      rw [Complex.norm_def, Complex.norm_def]
      refine Real.sqrt_le_sqrt ?_
      simp only [normSq_apply, sub_re, sub_im, h2, h4]
      nlinarith [mul_nonneg_of_nonpos_of_nonpos h3 hz.le]
  have h2 := key (conj k) k (by simp) hk (by simp)
  have h3 := key (-k) (-conj k) (by simp) (by simpa using hk) (by simp)
  have h4 : (k / z + (k / z) ^ 2 / 2).re + (-conj k / z + (-conj k / z) ^ 2 / 2).re =
      (-k / z + (-k / z) ^ 2 / 2).re + (conj k / z + (conj k / z) ^ 2 / 2).re +
        4 * (-k.im) * (-z.im / ‖z‖ ^ 2) := by
    have h5 : k / z + (k / z) ^ 2 / 2 + (-conj k / z + (-conj k / z) ^ 2 / 2) -
        (-k / z + (-k / z) ^ 2 / 2) - (conj k / z + (conj k / z) ^ 2 / 2) =
          ((2 * (2 * k.im) : ℝ) : ℂ) * (I * z⁻¹) := by
      have h6 := sub_conj k
      push_cast at h6 ⊢
      linear_combination (2 * z⁻¹) * h6
    have h7 := congrArg Complex.re h5
    rw [re_ofReal_mul, I_mul_re, inv_im, normSq_eq_norm_sq] at h7
    simp only [sub_re, add_re] at h7 ⊢
    linear_combination h7
  rw [e, e, e, e, h1, h1, h1, h1]
  calc _ = ‖z - k‖ / ‖z‖ * (‖z - -conj k‖ / ‖z‖) * Real.exp
        ((k / z + (k / z) ^ 2 / 2).re + (-conj k / z + (-conj k / z) ^ 2 / 2).re) := by
        rw [Real.exp_add]; ring
    _ ≤ ‖z - conj k‖ / ‖z‖ * (‖z - -k‖ / ‖z‖) * Real.exp
        ((k / z + (k / z) ^ 2 / 2).re + (-conj k / z + (-conj k / z) ^ 2 / 2).re) := by gcongr
    _ = _ := by rw [h4, Real.exp_add, Real.exp_add]; ring

theorem genProd_two_quotient (h : GenSum 1 2 S) (hsymm : IsSymmetric S)
    (hS : ∀ z, S z ≠ 0 → z.im < 0) (hB : Summable fun z : ℂ => (S z : ℝ) * (-z.im / ‖z‖ ^ 2))
    {k : ℂ} (hk : k.im ≤ 0) : ‖genProd 1 2 S k‖ ≤ ‖genProd 1 2 S (-k)‖ *
      Real.exp (2 * (-k.im) * ∑' z : ℂ, (S z : ℝ) * (-z.im / ‖z‖ ^ 2)) := by
  have h1 : ‖genProd 1 2 S (-conj k)‖ = ‖genProd 1 2 S k‖ := by rw [genProd_symm hsymm, norm_conj]
  have h2 : ‖genProd 1 2 S (conj k)‖ = ‖genProd 1 2 S (-k)‖ := by
    have := genProd_symm (p := 2) hsymm (-k)
    rw [map_neg, neg_neg] at this
    rw [this, norm_conj]
  have hl := (h.multipliable k).hasProd.norm.mul (h.multipliable (-conj k)).hasProd.norm
  have hr := ((h.multipliable (-k)).hasProd.norm.mul (h.multipliable (conj k)).hasProd.norm).mul
    ((hB.hasSum.mul_left (4 * (-k.im))).rexp)
  have h3 : ‖genProd 1 2 S k‖ * ‖genProd 1 2 S (-conj k)‖ ≤ ‖genProd 1 2 S (-k)‖ *
      ‖genProd 1 2 S (conj k)‖ * Real.exp (4 * (-k.im) * ∑' z : ℂ, (S z : ℝ) * (-z.im / ‖z‖ ^ 2)) := by
    refine le_of_tendsto_of_tendsto hl hr (Eventually.of_forall fun F => ?_)
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun z _ => ?_
    simp only [genFac, norm_pow, pow_one, Function.comp_apply]
    rcases eq_or_ne (S z) 0 with h4 | h4
    · simp [h4]
    calc _ = (‖primE 2 (k / z)‖ * ‖primE 2 (-conj k / z)‖) ^ S z := by rw [mul_pow]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (primE_two_quotient hk (hS z h4)) _
      _ = _ := by rw [mul_pow, mul_pow, ← Real.exp_natCast_mul]; ring_nf
  rw [h1, h2] at h3
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, ← Real.exp_natCast_mul, sq, sq]
  convert! h3 using 3
  push_cast; ring

theorem msProd_quotient (A : Multiset ℂ) : ∃ C R : ℝ, 0 ≤ C ∧ ∀ k : ℂ, R ≤ ‖k‖ →
    msProd A (-k) ≠ 0 ∧ ‖msProd A k‖ ≤ Real.exp C * ‖msProd A (-k)‖ := by
  induction A using Multiset.induction with
  | empty => exact ⟨0, 0, le_rfl, fun k _ => by simp [msProd]⟩
  | cons a A ih =>
    obtain ⟨C, R, hC, h⟩ := ih
    refine ⟨C + 2, max R (2 * ‖a‖ + 1), by linarith, fun k hk => ?_⟩
    obtain ⟨h1, h2⟩ := h k ((le_max_left _ _).trans hk)
    have h3 := (le_max_right _ _).trans hk
    have h4 : ‖k‖ - ‖a‖ ≤ ‖-k - a‖ := by simpa using norm_sub_norm_le (-k) a
    have h5 := norm_sub_le k a
    have h6 : ‖k - a‖ ≤ Real.exp 2 * ‖-k - a‖ := by
      nlinarith [Real.add_one_le_exp (2 : ℝ), norm_nonneg a, norm_nonneg (-k - a)]
    rw [msProd_cons, msProd_cons, norm_mul, norm_mul]
    refine ⟨mul_ne_zero (norm_pos_iff.1 (by linarith [norm_nonneg a])) h1, ?_⟩
    calc _ ≤ (Real.exp 2 * ‖-k - a‖) * (Real.exp C * ‖msProd A (-k)‖) := by gcongr
      _ = _ := by rw [Real.exp_add]; ring

/-- The Blaschke condition and finite order imply exponential type. -/
theorem expType_of_blaschke (hV : EM V) (oV : entireOrder (jostFunction V) < ⊤)
    (hB : Summable fun z : ℂ => (resLow V z : ℝ) * (-z.im / ‖z‖ ^ 2)) :
    ExpGrowth (wJ (cpx V)) 1 := by
  have hD := discGrowth_two_of_blaschke hV hB
  have hs : GenSum 1 2 (resLow V) := hD.genSum zero_le_two (by norm_num)
  have hg : ExpGrowth (genProd 1 2 (resLow V)) (5 / 2) :=
    hs.expGrowth (by norm_num) (by norm_num) (by norm_num)
      (hD.summable zero_le_two (by norm_num))
  obtain ⟨A, P, hA, hw⟩ := low_factor hV oV hs hg
  have hP : P.natDegree ≤ 2 := by
    have h1 := low_factor_degree hV hg hw
    have h2 : ⌊(5 / 2 : ℝ)⌋₊ = 2 := by rw [Nat.floor_eq_iff (by norm_num)]; norm_num
    simpa [h2] using h1
  have hPe : ∀ k, P.eval k = P.eval (-k) + 2 * P.coeff 1 * k := fun k => by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP),
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
    simp [Finset.sum_range_succ]; ring
  obtain ⟨C, R, hC, h⟩ := msProd_quotient A
  obtain ⟨C', hC', h'⟩ := expGrowth_upper hV
  set β := ∑' z : ℂ, (resLow V z : ℝ) * (-z.im / ‖z‖ ^ 2)
  have hβ : 0 ≤ β := tsum_nonneg (lowTerm_nonneg V)
  refine expGrowth_of_large (differentiable_wJ hV.ofReal).continuous zero_le_one
    (C := C + C' + 2 + 2 * ‖P.coeff 1‖ + 2 * β) (R := R) fun k hk => ?_
  have h1 := log_le_self (norm_nonneg k)
  have h2 := norm_nonneg k
  rw [Real.rpow_one]
  have h9 : C + C' + 2 * ‖k‖ + (2 * ‖P.coeff 1‖ + 2 * β) * ‖k‖ ≤
      (C + C' + 2 + 2 * ‖P.coeff 1‖ + 2 * β) * (1 + ‖k‖) := by
    nlinarith [norm_nonneg (P.coeff 1), mul_nonneg hC h2, mul_nonneg hC' h2]
  rcases le_total 0 k.im with him | him
  · refine (h' k him).trans (Real.exp_le_exp.2 ((le_trans ?_ h9)))
    have := mul_nonneg (show 0 ≤ 2 * ‖P.coeff 1‖ + 2 * β by positivity) h2
    linarith
  obtain ⟨h3, h4⟩ := h k hk
  have h5 := genProd_two_quotient hs (resLow_symm hV) (fun z => resLow_im) hB him
  have h6 := h' (-k) (by simpa using him)
  rw [norm_neg] at h6
  have h7 : ‖cexp (P.eval k)‖ ≤ ‖cexp (P.eval (-k))‖ * Real.exp (2 * ‖P.coeff 1‖ * ‖k‖) := by
    rw [hPe k, Complex.exp_add, norm_mul]
    gcongr
    refine (Complex.norm_exp_le_exp_norm _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, norm_ofNat]
  have h8 : ‖wJ (cpx V) k‖ ≤ ‖wJ (cpx V) (-k)‖ *
      Real.exp (C + 2 * ‖P.coeff 1‖ * ‖k‖ + 2 * (-k.im) * β) := by
    rw [hw k, hw (-k), Real.exp_add, Real.exp_add]
    simp only [norm_mul]
    calc _ ≤ (Real.exp C * ‖msProd A (-k)‖) *
          (‖cexp (P.eval (-k))‖ * Real.exp (2 * ‖P.coeff 1‖ * ‖k‖)) *
          (‖genProd 1 2 (resLow V) (-k)‖ * Real.exp (2 * (-k.im) * β)) := by gcongr
      _ = _ := by ring
  refine h8.trans ((mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 (le_trans ?_ h9)
  have h10 : -k.im ≤ ‖k‖ := (neg_le_abs _).trans (abs_im_le_norm k)
  nlinarith [mul_le_mul_of_nonneg_right h10 hβ]

/-- Conditions (1), (2) and (4) of Theorem 1.10. -/
theorem expType_tfae' (hV : EM V) (oV : entireOrder (jostFunction V) < ⊤) :
    List.TFAE [Summable fun k : ℂ => (resLow V k : ℝ) * (|k.im| / (1 + ‖k‖ ^ 2)),
      ExpType (jostFunction V), DiscGrowth (resLow V) 1] := by
  rw [blaschke_iff hV, jostFunction_eq hV, expType_iff_expGrowth]
  tfae_have 1 → 2 := expType_of_blaschke hV oV
  tfae_have 2 → 3 := discGrowth_low hV zero_le_one
  tfae_have 3 → 1 := blaschke_of_discGrowth hV oV
  tfae_finish

end RapidDecay
