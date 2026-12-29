module

public import RapidDecay.CompactType
public import RapidDecay.ConvExponent

/-!
# The Blaschke condition and compactness of the support

Theorem 1.10: in the classes `𝒲_δ` the Blaschke condition for the resonances, exponential type of the Jost
function, compactness of the support and `n(r) = O(r)` are equivalent.
-/

@[expose] public section

noncomputable section

open Filter Topology Complex Set MeasureTheory
open scoped ComplexConjugate

namespace RapidDecay

variable {V : ℝ → ℝ} {δ : ℝ}

namespace SqType

variable {F : ℂ → ℂ}

/-- The lower bound for the canonical product on one of the horizontal segments. -/
theorem prod_lower (h : SqType F) : ∃ K c : ℝ, 0 ≤ K ∧ 0 ≤ c ∧ ∀ s x : ℝ, s = 1 ∨ s = -1 → 1 ≤ x →
    ∃ t : ℝ, 1 ≤ t ∧ t ≤ 2 ∧
      Real.exp (-(K * (x + 2)) - 4 * c * (x + 2) * Real.log (1 + (x + 2))) ≤
        ‖genProd 1 1 (zer F) ((x : ℂ) + (s * t : ℝ) * I)‖ := by
  classical
  have hs : GenSum 1 1 (zer F) := h.discGrowth.genSum zero_le_one (by norm_num)
  obtain ⟨c, hc, hcount⟩ := h.discGrowth.linear (zer_zero F)
  obtain ⟨β, hβ, hb⟩ := h.invSum_bound
  set L := Real.log (8 * (2 * c + 1))
  have hL : 0 ≤ L := Real.log_nonneg (by linarith)
  refine ⟨β + 40 * c + 2 * c * L, c, by positivity, hc, fun s x hsign hx => ?_⟩
  set X := x + 2
  have hX : 1 ≤ X := by simp only [X]; linarith
  have hfin := h.discGrowth.finite (2 * X)
  set Z := hfin.toFinset
  set T := Z.image fun z => s * z.im
  obtain ⟨t, ht1, ht2, hfar⟩ := exists_far T
  refine ⟨t, ht1, ht2, ?_⟩
  set k : ℂ := (x : ℂ) + (s * t : ℝ) * I
  have hkre : k.re = x := by simp [k]
  have hkim : k.im = s * t := by simp [k]
  have hk1 : 1 ≤ ‖k‖ := hx.trans (by rw [← hkre]; exact re_le_norm k)
  have hkX : ‖k‖ ≤ X := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_I, norm_real, norm_real, Real.norm_of_nonneg (by linarith), Real.norm_eq_abs,
      abs_mul, abs_of_nonneg (show 0 ≤ t by linarith)]
    rcases hsign with rfl | rfl <;> simp [X] <;> linarith
  set N : ℝ := (T.card : ℝ)
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  set η := 1 / (4 * (N + 1))
  have hη : 0 < η := by positivity
  have hη1 : η ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hN : N ≤ 2 * c * X := by
    have h1 := (countIn_le_iff (by positivity)).1 (hcount (2 * X) (by positivity)) Z
      fun z hz => (hfin.mem_toFinset.1 hz).1
    have h0 : T.card ≤ Z.card := Finset.card_image_le
    calc N ≤ (Z.card : ℝ) := Nat.cast_le.2 h0
      _ = ∑ z ∈ Z, (1 : ℝ) := by simp
      _ ≤ ∑ z ∈ Z, (zer F z : ℝ) := Finset.sum_le_sum fun z hz => by
          exact_mod_cast Nat.one_le_iff_ne_zero.2 (hfin.mem_toFinset.1 hz).2
      _ ≤ _ := by linarith
  have h1 := le_norm_genProd_one hs hc hcount hk1 hη hη1 fun z hz hzk => by
    have h2 := hfar (s * z.im) (Finset.mem_image_of_mem _ (hfin.mem_toFinset.2 ⟨by linarith, hz⟩))
    refine h2.trans (le_trans (le_of_eq ?_) (abs_im_le_norm _))
    rw [sub_im, hkim]
    rcases hsign with rfl | rfl
    · simp
    · rw [← abs_neg]; congr 1; ring
  refine le_trans (Real.exp_le_exp.2 ?_) h1
  have h3 : -(‖k‖ * β) ≤ (k * invSum (zer F) ‖k‖).re := by
    refine (neg_le_neg ?_).trans (abs_le.1 (abs_re_le_norm _)).1
    rw [norm_mul]; gcongr; exact hb _
  have hkL : Real.log (2 * ‖k‖ / η) ≤ L + 2 * Real.log (1 + X) := by
    have h4 : 2 * ‖k‖ / η ≤ 8 * (2 * c + 1) * (1 + X) ^ 2 := by
      have : 2 * ‖k‖ / η = 8 * ‖k‖ * (N + 1) := by simp only [η]; field_simp; ring
      rw [this]
      calc _ ≤ 8 * X * (2 * c * X + 1) := by gcongr
        _ ≤ _ := by nlinarith [mul_nonneg hc (show 0 ≤ X by linarith)]
    refine (Real.log_le_log (by positivity) h4).trans (le_of_eq ?_)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; norm_num [L]
  have h5 : 0 ≤ L + 2 * Real.log (1 + X) := by
    have := Real.log_nonneg (show 1 ≤ 1 + X by linarith); positivity
  have h6 : 2 * c * ‖k‖ * Real.log (2 * ‖k‖ / η) ≤ 2 * c * X * (L + 2 * Real.log (1 + X)) := by
    refine (mul_le_mul_of_nonneg_left hkL (by positivity)).trans ?_
    gcongr
  have h7 : ‖k‖ * β ≤ X * β := by gcongr
  have h8 : 40 * c * ‖k‖ ≤ 40 * c * X := by gcongr
  nlinarith

/-- If in addition `F` is bounded in the strip `|Im k| ≤ 2` and has finite order, then it has exponential
type. -/
theorem expType (h : SqType F) {a M : ℝ} (ha : ExpGrowth F a)
    (hM : ∀ k : ℂ, |k.im| ≤ 2 → ‖F k‖ ≤ M) : ExpGrowth F 1 := by
  obtain ⟨l, P, hP, heven, hodd⟩ := h.factor ha
  have hd : P.natDegree ≤ 1 := by
    by_contra! hd
    have hc : P.coeff P.natDegree ≠ 0 := by
      rw [Polynomial.coeff_natDegree, Polynomial.leadingCoeff_ne_zero]
      rintro h; simp [h] at hd
    have ho : Odd P.natDegree := by
      by_contra h1; exact hc (heven _ hd (Nat.not_odd_iff_even.1 h1))
    have hd3 : 3 ≤ P.natDegree := by obtain ⟨n, hn⟩ := ho; omega
    obtain ⟨s, α, C, R, hs, hα, hR, hlow⟩ := re_lower_strip hd3 (fun j hj => by
      rcases Nat.even_or_odd j with h1 | h1
      · rw [heven j (by obtain ⟨n, hn⟩ := h1; omega) h1, zero_re]
      · exact hodd j h1) (heven _ (by omega) (Nat.Odd.sub_odd ho odd_one))
    obtain ⟨K, c, hK, hc0, hprod⟩ := h.prod_lower
    obtain ⟨C₁, hC₁, hlog⟩ := log_small (show 0 < α / (72 * (c + 1)) by positivity)
    -- the inequality on the segments
    have key : ∀ x : ℝ, R ≤ x → α / 2 * x ^ 2 ≤ |Real.log (max M 1)| + |C| +
        (3 * K + 12 * c * C₁) * x := fun x hx => by
      have hx1 : 1 ≤ x := hR.trans hx
      obtain ⟨t, ht1, ht2, h1⟩ := hprod s x hs hx1
      set k : ℂ := (x : ℂ) + (s * t : ℝ) * I
      have him : |k.im| ≤ 2 := by
        have : k.im = s * t := by simp [k]
        rw [this, abs_mul, abs_of_nonneg (show 0 ≤ t by linarith)]
        rcases hs with rfl | rfl <;> simp <;> linarith
      have hk1 : 1 ≤ ‖k‖ := hx1.trans (by simpa [k] using re_le_norm k)
      have h2 := hlow x t hx ht1 ht2
      have h3 : Real.exp (-(K * (x + 2)) - 4 * c * (x + 2) * Real.log (1 + (x + 2))) *
          Real.exp (α * x ^ 2 - C) ≤ max M 1 := by
        refine le_trans ?_ ((hM k him).trans (le_max_left _ _))
        rw [hP, norm_mul, norm_mul, norm_pow, Complex.norm_exp]
        gcongr
        exact h1.trans (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hk1))
      rw [← Real.exp_add, ← Real.le_log_iff_exp_le (by positivity)] at h3
      have h4 := hlog (x + 2) (by linarith)
      have h5 : 4 * c * (x + 2) * Real.log (1 + (x + 2)) ≤ 12 * c * C₁ * x + α / 2 * x ^ 2 := by
        calc _ ≤ 4 * c * (3 * x) * (C₁ + α / (72 * (c + 1)) * (3 * x)) := by
              have h6 : Real.log (1 + (x + 2)) ≤ C₁ + α / (72 * (c + 1)) * (3 * x) := by
                refine h4.trans ?_
                gcongr
                linarith
              have h7 : 0 ≤ Real.log (1 + (x + 2)) := Real.log_nonneg (by linarith)
              gcongr
              linarith
          _ = 12 * c * C₁ * x + c / (c + 1) * (α / 2 * x ^ 2) := by field_simp; ring
          _ ≤ 12 * c * C₁ * x + 1 * (α / 2 * x ^ 2) := by
              gcongr
              rw [div_le_one (by positivity)]; linarith
          _ = _ := by ring
      have h8 : K * (x + 2) ≤ 3 * K * x := by nlinarith
      linarith [le_abs_self (Real.log (max M 1)), le_abs_self C]
    set A := |Real.log (max M 1)| + |C|
    set B := 3 * K + 12 * c * C₁
    have hA : 0 ≤ A := by positivity
    have hB : 0 ≤ B := by positivity
    set x := max R (2 * (A + B) / α + 1)
    have hx1 : 1 ≤ x := hR.trans (le_max_left _ _)
    have h1 := key x (le_max_left _ _)
    have h2 : 2 * (A + B) + α ≤ α * x := by
      have : 2 * (A + B) / α + 1 ≤ x := le_max_right _ _
      calc _ = α * (2 * (A + B) / α + 1) := by field_simp
        _ ≤ _ := by gcongr
    nlinarith [mul_le_mul_of_nonneg_right h2 (show 0 ≤ x by linarith)]
  have h1 := (((expGrowth_msProd (Multiset.replicate l 0)).mul h.prod_growth).mul
    (expGrowth_exp_poly P (a := 1) (by exact_mod_cast hd)))
  obtain ⟨C, hC, h2⟩ := h1
  exact ⟨C, hC, fun k => by rw [hP]; simpa [msProd] using h2 k⟩

end SqType

theorem exp_add_exp_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.exp x + Real.exp y ≤ Real.exp (x + y + 1) := by
  have h1 : Real.exp x ≤ Real.exp (x + y) := Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp y ≤ Real.exp (x + y) := Real.exp_le_exp.2 (by linarith)
  have h3 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [Real.exp_add (x + y) 1]
  nlinarith [Real.exp_pos (x + y)]

theorem ExpGrowth.sub_sq {f : ℂ → ℂ} (h : ExpGrowth f 1) (c : ℂ) (hc : ‖c‖ ≤ 4) :
    ExpGrowth (fun k => f k - c * k ^ 2) 1 := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C + 3, by positivity, fun k => (norm_sub_le _ _).trans ?_⟩
  have h0 := norm_nonneg k
  have h1 := h k
  rw [Real.rpow_one] at h1 ⊢
  have h2 : ‖c * k ^ 2‖ ≤ Real.exp (2 * (1 + ‖k‖)) := by
    have h3 : 2 * ‖k‖ ≤ Real.exp (1 + ‖k‖) := by
      rw [Real.exp_add]
      nlinarith [Real.add_one_le_exp (1 : ℝ), Real.add_one_le_exp ‖k‖, Real.exp_pos ‖k‖]
    rw [norm_mul, norm_pow, two_mul, Real.exp_add]
    calc _ ≤ 4 * ‖k‖ ^ 2 := by gcongr
      _ = (2 * ‖k‖) * (2 * ‖k‖) := by ring
      _ ≤ _ := by gcongr
  refine (add_le_add h1 h2).trans ((exp_add_exp_le (by positivity) (by positivity)).trans
    (Real.exp_le_exp.2 ?_))
  nlinarith

/-- For compact support the Jost function has exponential type. -/
theorem expGrowth_of_compact (hV : EM V) (h : EssCompactSupport V) : ExpGrowth (wJ (cpx V)) 1 := by
  obtain ⟨B, A, hB, hA, hb⟩ := expType_of_compact hV h
  have hb' : ExpGrowth (bJ (cpx V)) 1 := expType_iff_expGrowth.1 ⟨B, A, hb⟩
  have h1 : ExpGrowth (fun k => bJ (cpx V) k * bJ (cpx V) (-k)) 1 := by
    refine hb'.mul ?_
    obtain ⟨C, hC, h2⟩ := hb'
    exact ⟨C, hC, fun k => by simpa using h2 (-k)⟩
  obtain ⟨C, hC, h2⟩ := h1.sub_sq (-4) (by simp)
  obtain ⟨R, hR, h3⟩ := one_le_norm_wJ hV
  obtain ⟨C', hC', h4⟩ := expGrowth_upper hV
  refine expGrowth_of_large (differentiable_wJ hV.ofReal).continuous zero_le_one
    (C := C + C' + 2) (R := R) fun k hk => ?_
  have h0 := norm_nonneg k
  rcases le_total 0 k.im with him | him
  · refine (h4 k him).trans (Real.exp_le_exp.2 ?_)
    rw [Real.rpow_one]
    nlinarith [log_le_self h0]
  · have h5 := h3 (-k) (by simpa using him) (by simpa using hk)
    have h6 := h2 k
    beta_reduce at h6
    rw [show bJ (cpx V) k * bJ (cpx V) (-k) - -4 * k ^ 2 = wJ (cpx V) k * wJ (cpx V) (-k) by
      linear_combination -(wJ_unit hV.ofReal k), norm_mul] at h6
    refine (le_mul_of_one_le_right (norm_nonneg _) h5).trans (h6.trans (Real.exp_le_exp.2 ?_))
    gcongr
    linarith

/-- Exponential type of the Jost function implies compact support in the class `𝒲_δ`. -/
theorem compact_of_expGrowth (hδ : 0 < δ) (h : DecayClass δ V) (hw : ExpGrowth (wJ (cpx V)) 1) :
    EssCompactSupport V := by
  have hV := h.em hδ
  have db : Differentiable ℂ (bJ (cpx V)) := differentiable_bJ hV.ofReal
  by_cases h0 : ∀ z, analyticOrderAt (bJ (cpx V)) z ≠ ⊤
  · obtain ⟨C, hC, hb⟩ := h.bJ_bound hδ
    have hρ : 0 < rho δ := by linarith [one_lt_rho hδ]
    obtain ⟨M, hM⟩ := bJ_bounded hV
    have hs : SqType (bJ (cpx V)) :=
      { dF := db
        ord := h0
        symm := bJ_conj V
        type := by
          have h1 : ExpGrowth (fun k => wJ (cpx V) k * wJ (cpx V) (-k)) 1 := by
            refine hw.mul ?_
            obtain ⟨C, hC, h2⟩ := hw
            exact ⟨C, hC, fun k => by simpa using h2 (-k)⟩
          obtain ⟨C, hC, h2⟩ := h1.sub_sq 4 (by simp)
          exact ⟨C, hC, fun k => by
            beta_reduce
            rw [show bJ (cpx V) k * bJ (cpx V) (-k) = wJ (cpx V) k * wJ (cpx V) (-k) - 4 * k ^ 2 by
              linear_combination -(wJ_unit hV.ofReal k)]
            exact h2 k⟩
        bdd := ⟨M * M, fun u => by
          rw [norm_mul]
          have := hM (-u)
          push_cast at this
          exact mul_le_mul (hM u) this (norm_nonneg _) ((norm_nonneg _).trans (hM u))⟩ }
    have h1 := hs.expType (a := rho δ) (M := Real.exp (C * 3 ^ rho δ))
      ⟨C, hC, fun k => (hb k).trans (Real.exp_le_exp.2 (by gcongr; exact abs_im_le_norm k))⟩
      fun k hk => (hb k).trans (Real.exp_le_exp.2 (by gcongr; linarith))
    obtain ⟨B, A, h2⟩ := expType_iff_expGrowth.2 h1
    exact compact_of_expType hV h2
  · push Not at h0
    obtain ⟨z, hz⟩ := h0
    have h1 : AnalyticOnNhd ℂ (bJ (cpx V)) univ := db.differentiableOn.analyticOnNhd isOpen_univ
    have h2 := h1.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ z)
      (analyticOrderAt_eq_top.1 hz)
    exact compact_of_expType hV (B := 0) (A := 0) fun k => by rw [h2 (mem_univ k)]; simp

theorem compactSupport_tfae' (hδ : 0 < δ) (hV : DecayClass δ V) :
    List.TFAE [Summable fun k : ℂ => (resLow V k : ℝ) * (|k.im| / (1 + ‖k‖ ^ 2)),
      ExpType (jostFunction V), EssCompactSupport V, DiscGrowth (resLow V) 1] := by
  have hE := hV.em hδ
  have oV : entireOrder (jostFunction V) < ⊤ :=
    (order_bounds' hδ hV).1.trans_lt (EReal.coe_lt_top _)
  have h := expType_tfae' hE oV
  tfae_have 1 ↔ 2 := h.out 1 2
  tfae_have 2 ↔ 4 := h.out 2 3
  tfae_have 2 → 3 := fun h1 => compact_of_expGrowth hδ hV (by
    rw [jostFunction_eq hE] at h1; exact expType_iff_expGrowth.1 h1)
  tfae_have 3 → 2 := fun h1 => by
    rw [jostFunction_eq hE]; exact expType_iff_expGrowth.2 (expGrowth_of_compact hE h1)
  tfae_finish

theorem backus' (hδ : 0 < δ) (hV : DecayClass δ V) :
    (Summable fun k : ℂ => (resLow V k : ℝ) * (-k.im / ‖k‖ ^ 2)) ↔ EssCompactSupport V := by
  rw [← blaschke_iff (hV.em hδ)]
  exact (compactSupport_tfae' hδ hV).out 1 3

end RapidDecay
