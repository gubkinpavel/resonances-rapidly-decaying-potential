module

public import RapidDecay.GenusOne
public import RapidDecay.LowFactor
public import RapidDecay.Transmission

/-!
# Growth of the Jost function and its resonances

If the Jost function has finite order and `n(r) = O(r)`, then `log|w(k)|` is bounded by a multiple of
`∑ log(1+|k|²/|λ|²)`, and the partial sums of `∑ |Im λ|/|λ|²` are bounded. The reason is the bound
`w(k) = 2ik + O(1)` at the points `k = ir`: in the genus one factorization the coefficient of `k` is
`i(τ₀ + ∑_{|λ| < 2r} |Im λ|/|λ|²)`, and it cannot be large.
-/

@[expose] public section

noncomputable section

open Filter Topology Complex Set
open scoped ComplexConjugate

namespace RapidDecay

variable {S : ℂ → ℕ} {V : ℝ → ℝ} {p : ℕ}

theorem genProd_symm (hS : IsSymmetric S) (k : ℂ) :
    genProd 1 p S (-conj k) = conj (genProd 1 p S k) := by
  have e : genProd 1 p S (-conj k) = ∏' z : ℂ, conj (genFac 1 p S z k) := by
    rw [genProd, ← ((starRingAut (R := ℂ)).toEquiv.trans (Equiv.neg ℂ)).tprod_eq]
    refine tprod_congr fun z => ?_
    change genFac 1 p S (-conj z) (-conj k) = _
    rw [genFac, genFac, hS z, map_pow, ← primE_conj, map_pow, map_div₀, neg_div_neg_eq]
  rw [e, genProd]
  exact (Function.LeftInverse.map_tprod (g := (starRingEnd ℂ)) (g' := (starRingEnd ℂ)) _
    continuous_conj continuous_conj conj_conj).symm

theorem resLow_symm (hV : EM V) : IsSymmetric (resLow V) := fun z => by
  have h : (-conj z).im = z.im := by simp
  unfold resLow; rw [h, res_symm hV z]

theorem GenSum.expGrowth (h : GenSum 1 p S) {a : ℝ} (ha : 0 < a) (h1 : p ≤ a) (h2 : a ≤ p + 1)
    (hs : Summable fun z : ℂ => (S z : ℝ) * ‖z‖ ^ (-a)) : ExpGrowth (genProd 1 p S) a := by
  obtain ⟨C, hC, h⟩ := h.norm_le ha h1 h2 (by simpa using hs)
  refine ⟨C, hC, fun k => (h k).trans (Real.exp_le_exp.2 ?_)⟩
  rw [Nat.cast_one, one_mul]
  gcongr
  linarith

theorem norm_msProd_le_log (A : Multiset ℂ) :
    ∃ C n : ℝ, 0 ≤ C ∧ 0 ≤ n ∧ ∀ k, ‖msProd A k‖ ≤ Real.exp (C + n * Real.log (1 + ‖k‖)) := by
  induction A using Multiset.induction with
  | empty => exact ⟨0, 0, le_rfl, le_rfl, fun k => by simp [msProd]⟩
  | cons a A ih =>
    obtain ⟨C, n, hC, hn, h⟩ := ih
    refine ⟨C + Real.log (1 + ‖a‖), n + 1, ?_, by linarith, fun k => ?_⟩
    · have := Real.log_nonneg (show 1 ≤ 1 + ‖a‖ by linarith [norm_nonneg a]); linarith
    · have hk : 0 < 1 + ‖k‖ := by linarith [norm_nonneg k]
      have ha : 0 < 1 + ‖a‖ := by linarith [norm_nonneg a]
      rw [msProd_cons, norm_mul]
      calc _ ≤ ((1 + ‖a‖) * (1 + ‖k‖)) * Real.exp (C + n * Real.log (1 + ‖k‖)) := by
            gcongr
            · nlinarith [norm_sub_le k a, norm_nonneg k, norm_nonneg a]
            · exact h k
        _ = _ := by
            rw [← Real.exp_log (mul_pos ha hk), ← Real.exp_add, Real.log_mul ha.ne' hk.ne']
            ring_nf

theorem one_le_norm_wJ (hV : EM V) : ∃ R : ℝ, 1 ≤ R ∧ ∀ k : ℂ, 0 ≤ k.im → R ≤ ‖k‖ →
    1 ≤ ‖wJ (cpx V) k‖ := by
  obtain ⟨C, h⟩ := wJ_asym hV.ofReal
  refine ⟨max 1 (1 + C), le_max_left _ _, fun k hk hR => ?_⟩
  have h5 := norm_sub_norm_le (2 * I * k) (2 * I * k - wJ (cpx V) k)
  rw [sub_sub_cancel, norm_sub_rev, norm_mul, norm_mul, norm_I, norm_ofNat] at h5
  linarith [h k hk, norm_nonneg k, (le_max_right _ _).trans hR, (le_max_left _ _).trans hR]

/-- The factorization of genus one with an imaginary coefficient. -/
theorem genus_one_factor (hV : EM V) (oV : entireOrder (jostFunction V) < ⊤)
    (hD : DiscGrowth (resLow V) 1) : ∃ C n τ : ℝ, 0 ≤ C ∧ 0 ≤ n ∧ ∀ k : ℂ, k ≠ 0 →
      ‖wJ (cpx V) k‖ ≤ Real.exp (C + n * Real.log (1 + ‖k‖) + 4 * logSum (resLow V) ‖k‖ -
        k.im * (τ + (invSum (resLow V) ‖k‖).im)) := by
  have h00 : resLow V 0 = 0 := Nat.le_zero.1 ((resLow_le V 0).trans (res_zero V).le)
  have hs : GenSum 1 1 (resLow V) := hD.genSum zero_le_one (by norm_num)
  have hg : ExpGrowth (genProd 1 1 (resLow V)) (3 / 2) :=
    hs.expGrowth (by norm_num) (by norm_num) (by norm_num)
      (hD.summable zero_le_one (by norm_num))
  obtain ⟨A, P, hA, hw⟩ := low_factor hV oV hs hg
  have hP : P.natDegree ≤ 1 := by
    have h1 := low_factor_degree hV hg hw
    have h2 : ⌊(3 / 2 : ℝ)⌋₊ = 1 := by rw [Nat.floor_eq_iff (by norm_num)]; norm_num
    simpa [h2] using h1
  have hPe : ∀ k, P.eval k = P.coeff 1 * k + P.coeff 0 := fun k => by
    conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hP]
    simp
  -- the coefficient of `k` is imaginary
  have hre : (P.coeff 1).re = 0 := by
    have h1 := wJ_conj V 1
    rw [hw, hw, genProd_symm (resLow_symm hV)] at h1
    have h2 : ‖msProd A (-conj 1)‖ = ‖msProd A 1‖ := by
      have key : ∀ B : Multiset ℂ, (∀ a ∈ B, a.re = 0) →
          ‖msProd B (-conj 1)‖ = ‖msProd B 1‖ := fun B => by
        induction B using Multiset.induction with
        | empty => intro _; simp [msProd]
        | cons a B ih =>
          intro h
          rw [msProd_cons, msProd_cons, norm_mul, norm_mul, ih fun b hb => h b
            (Multiset.mem_cons_of_mem hb)]
          congr 1
          have h3 := h a (Multiset.mem_cons_self a B)
          rw [Complex.norm_def, Complex.norm_def, normSq_apply, normSq_apply]
          simp [h3]
      exact key A fun a ha => (hA a ha).1
    have h3 : wJ (cpx V) 1 ≠ 0 := by exact_mod_cast wJ_ne_zero hV one_ne_zero
    rw [hw, mul_ne_zero_iff, mul_ne_zero_iff] at h3
    have h4 := congrArg norm h1
    simp only [norm_mul, map_mul, norm_conj] at h4
    rw [h2] at h4
    have h5 := mul_left_cancel₀ (norm_ne_zero_iff.2 h3.1.1)
      (mul_right_cancel₀ (norm_ne_zero_iff.2 h3.2) h4)
    rw [Complex.norm_exp, Complex.norm_exp, Real.exp_eq_exp, hPe, hPe] at h5
    simp at h5
    linarith
  obtain ⟨C, n, hC, hn, hM⟩ := norm_msProd_le_log A
  obtain ⟨c, hc, hcount⟩ := hD.linear h00
  refine ⟨C + |(P.coeff 0).re|, n, (P.coeff 1).im, by positivity, hn, fun k hk => ?_⟩
  have h1 := norm_genProd_one_le hs hk (summable_logSum hc hcount (norm_pos_iff.2 hk))
  have h2 := invSum_re (resLow_symm hV) ‖k‖
  rw [hw, norm_mul, norm_mul, Complex.norm_exp, hPe]
  calc _ ≤ Real.exp (C + n * Real.log (1 + ‖k‖)) * Real.exp (P.coeff 1 * k + P.coeff 0).re *
        Real.exp ((k * invSum (resLow V) ‖k‖).re + 4 * logSum (resLow V) ‖k‖) := by
        gcongr; exact hM k
    _ = Real.exp (C + n * Real.log (1 + ‖k‖) + (P.coeff 1 * k + P.coeff 0).re +
        ((k * invSum (resLow V) ‖k‖).re + 4 * logSum (resLow V) ‖k‖)) := by
        rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        rw [add_re, mul_re, mul_re, h2, hre]
        linarith [le_abs_self (P.coeff 0).re]

/-- The two consequences: a bound for the coefficient, and a bound for the Jost function. -/
theorem jost_type (hV : EM V) (oV : entireOrder (jostFunction V) < ⊤)
    (hD : DiscGrowth (resLow V) 1) : ∃ C n τ R : ℝ, 0 ≤ C ∧ 0 ≤ n ∧ 1 ≤ R ∧
      (∀ r : ℝ, R ≤ r → r * (τ + (invSum (resLow V) r).im) ≤
        C + n * Real.log (1 + r) + 4 * logSum (resLow V) r) ∧
      ∀ k : ℂ, R ≤ ‖k‖ → k.im ≤ 0 → ‖wJ (cpx V) k‖ ≤
        Real.exp (2 * (C + n * Real.log (1 + ‖k‖) + 4 * logSum (resLow V) ‖k‖)) := by
  obtain ⟨C, n, τ, hC, hn, h⟩ := genus_one_factor hV oV hD
  obtain ⟨R, hR, h1⟩ := one_le_norm_wJ hV
  have h2 : ∀ r : ℝ, R ≤ r → r * (τ + (invSum (resLow V) r).im) ≤
      C + n * Real.log (1 + r) + 4 * logSum (resLow V) r := fun r hr => by
    have hr0 : 0 < r := by linarith
    have hn : ‖(r : ℂ) * I‖ = r := by rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg hr0.le]
    have h3 := (h1 (r * I) (by simpa using hr0.le) (by rwa [hn])).trans
      (h (r * I) (mul_ne_zero (by exact_mod_cast hr0.ne') I_ne_zero))
    rw [Real.one_le_exp_iff, hn] at h3
    simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero] at h3
    linarith
  refine ⟨C, n, τ, R, hC, hn, hR, h2, fun k hk him => ?_⟩
  have hk0 : 0 < ‖k‖ := by linarith
  refine (h k (norm_pos_iff.1 hk0)).trans (Real.exp_le_exp.2 ?_)
  have h3 := h2 ‖k‖ hk
  have h4 : 0 ≤ C + n * Real.log (1 + ‖k‖) + 4 * logSum (resLow V) ‖k‖ := by
    have := Real.log_nonneg (show 1 ≤ 1 + ‖k‖ by linarith)
    have := logSum_nonneg (resLow V) ‖k‖
    positivity
  have h5 : -k.im ≤ ‖k‖ := (neg_le_abs _).trans (abs_im_le_norm k)
  rcases le_total 0 (τ + (invSum (resLow V) ‖k‖).im) with h6 | h6
  · nlinarith [mul_le_mul_of_nonneg_right h5 h6]
  · nlinarith [mul_nonneg_of_nonpos_of_nonpos him h6]

end RapidDecay
