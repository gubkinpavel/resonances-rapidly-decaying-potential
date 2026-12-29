module

public import RapidDecay.ChangeSet
public import RapidDecay.CompactMore

/-!
# Finite changes: Theorem 1.8 and Theorem A.2
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Complex Set Topology
open scoped ComplexConjugate ENNReal

namespace RapidDecay

variable {V W : ℝ → ℝ} {A B : Multiset ℂ} {δ : ℝ} {𝒞 : (ℝ → ℝ) → Prop}

theorem IsClass.decay (h : IsClass 𝒞) : ∃ δ : ℝ, 0 < δ ∧ ∀ V, 𝒞 V → DecayClass δ V := by
  rcases h with rfl | ⟨δ, hδ, rfl⟩
  · exact ⟨1, one_pos, fun V h => h.decayClass one_pos⟩
  · exact ⟨δ, hδ, fun V h => h⟩

theorem IsClass.order (h𝒞 : IsClass 𝒞) (h : 𝒞 V) : entireOrder (jostFunction V) < ⊤ := by
  obtain ⟨δ, hδ, h1⟩ := h𝒞.decay
  exact (order_bounds' hδ (h1 V h)).1.trans_lt (EReal.coe_lt_top _)

/-- The count of a finite multiset. -/
theorem countIn_multiset_le (B : Multiset ℂ) (s : Set ℂ) :
    countIn (fun z => B.count z) s ≤ B.card := by
  calc countIn (fun z => B.count z) s ≤ ∑' z : ℂ, (B.count z : ℝ≥0∞) :=
        _root_.tsum_comp_le_tsum_of_injective (f := ((↑) : s → ℂ)) Subtype.val_injective
          fun z => (B.count z : ℝ≥0∞)
    _ = ∑ z ∈ B.toFinset, (B.count z : ℝ≥0∞) := by
        refine tsum_eq_sum fun z hz => ?_
        rw [Multiset.count_eq_zero_of_notMem (by simpa using hz), Nat.cast_zero]
    _ = B.card := by
        rw [← Nat.cast_sum, Multiset.toFinset_sum_count_eq]

theorem countIn_add (S T : ℂ → ℕ) (s : Set ℂ) :
    countIn (fun z => S z + T z) s = countIn S s + countIn T s := by
  rw [countIn, countIn, countIn, ← _root_.tsum_add]
  exact tsum_congr fun z => by push_cast; rfl

/-- The count of the new set. -/
theorem IsChange.countIn (h : IsChange V W A B) (s : Set ℂ) :
    countIn (res W) s + countIn (fun z => A.count z) s =
      countIn (res V) s + countIn (fun z => B.count z) s := by
  rw [← countIn_add, ← countIn_add]
  congr 1
  exact funext h

theorem IsChange.discGrowth (h : IsChange V W A B) (hV : DiscGrowth (res V) 1) :
    DiscGrowth (res W) 1 := by
  obtain ⟨C, hC⟩ := hV
  refine ⟨max C 0 + B.card, fun r hr => ?_⟩
  have h0 : 0 ≤ r := by linarith
  have h1 := hC r hr
  rw [Real.rpow_one] at h1 ⊢
  calc RapidDecay.countIn (res W) _ ≤ _ := le_self_add
    _ = _ := h.countIn _
    _ ≤ ENNReal.ofReal (max C 0 * r) + ENNReal.ofReal (B.card * r) := by
        refine add_le_add (h1.trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_max_left _ _) h0))) ((countIn_multiset_le _ _).trans ?_)
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right (by positivity) hr)
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]

/-- Near a point of the imaginary axis there are no other points of `A`. -/
theorem eventually_notMem (A : Multiset ℂ) (y : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[≠] y, t ≠ 0 ∧ (t : ℂ) * I ∉ A ∧ -((t : ℂ) * I) ∉ A := by
  set S : Set ℝ := {t : ℝ | t = 0 ∨ (t : ℂ) * I ∈ A ∨ -((t : ℂ) * I) ∈ A} with hS
  have hf : S.Finite := by
    have h1 : (A.toFinset : Set ℂ).Finite := A.toFinset.finite_toSet
    have h2 : ((fun t : ℝ => (t : ℂ) * I) ⁻¹' (A.toFinset : Set ℂ)).Finite :=
      h1.preimage fun a _ b _ h => by simpa using h
    have h3 : ((fun t : ℝ => -((t : ℂ) * I)) ⁻¹' (A.toFinset : Set ℂ)).Finite :=
      h1.preimage fun a _ b _ h => by simpa using h
    refine ((Set.finite_singleton (0 : ℝ)).union (h2.union h3)).subset fun t ht => ?_
    simpa [hS] using ht
  have h2 : (S \ {y})ᶜ ∈ 𝓝 y :=
    (hf.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with t h3 h4
  have h5 : ¬ (t = 0 ∨ (t : ℂ) * I ∈ A ∨ -((t : ℂ) * I) ∈ A) := fun h => h3 ⟨h, h4⟩
  tauto

/-- **Theorem 1.8**, sufficiency, with eigenvalues. -/
theorem exists_change (hδ : 0 < δ) (hV : DecayClass δ V) (hA : ∀ z, A.count z ≤ res V z)
    (hB : ∀ b ∈ B, b.im ≠ 0) (sA : SymmFin A) (sB : SymmFin B) (h : ChangeCondition V A B)
    (hg : ChangeGap V A B) : ∃ W : ℝ → ℝ, DecayClass δ W ∧ IsChange V W A B := by
  have hE := hV.em hδ
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨K, hK, hup, hint⟩ := hg
  obtain ⟨n, hc⟩ : ∃ n : ℕ, ordZero V + A.card = n + B.card := by
    rcases h1 with h1 | h1
    · exact ⟨0, by omega⟩
    · exact ⟨1, by omega⟩
  obtain ⟨g, dg, dV⟩ := exists_factor hE hA
  have hcard : (withZero A (ordZero V)).card = (withZero B n).card := by simp; omega
  have mem0 : ∀ {A : Multiset ℂ} {n : ℕ}, (∀ a ∈ A, a.im ≠ 0) →
      ∀ a ∈ withZero A n, a.im ≠ 0 ∨ a = 0 := fun h a ha => by
    rcases Multiset.mem_add.1 ha with h4 | h4
    · exact .inl (h a h4)
    · exact .inr (Multiset.eq_of_mem_replicate h4)
  have hA' : ∀ a ∈ A, a.im ≠ 0 := fun a ha => res_im_ne_of_mem hE hA ha
  have hUV : ∀ k, prodU (withZero A (ordZero V)) g k = wU V k := fun k => by
    rw [prodU, wU, dV, dV]
  have dP := differentiable_prodU (withZero B n) dg
  have hreal := prodU_real dg (symm_withZero sA (ordZero V)) (symm_withZero sB n) dV hcard
    (mem0 hA') fun x hx => by
      have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
      rw [← changeRho_mul dV hc hx0 (fun h => hA' _ h (by simp)) (fun h => hA' _ h (by simp)),
        wU_real, re_mul_ofReal]
      have := h3 x hx
      rwa [jostFunction_eq hE] at this
  obtain ⟨C, hC, hL⟩ := hV.lineL1 hδ
  obtain ⟨C', hC', hL'⟩ := lineL1_change (A := withZero A (ordZero V)) (B := withZero B n)
    (H' := fun k => prodU (withZero B n) g k - 4 * k ^ 2) (dP.sub (by fun_prop)) hC hδ
    (sq_dvd (by rwa [powerDiff_withZero _ _ _ _ two_ne_zero])) (fun k hk => by
      rw [sub_add_cancel, sub_add_cancel, ← hUV]
      exact prodU_mul hcard g hk) hL
  obtain ⟨W, hW, h4, h5⟩ := realize (K := K) hδ
    (H := fun k => prodU (withZero B n) g k - 4 * k ^ 2) (dP.sub (by fun_prop))
    (fun z => by rw [prodU_neg, neg_sq]) hreal hC' hL' hK (fun κ hκ => by
      have hκ0 := hK κ hκ
      have hk0 : (κ : ℂ) * I ≠ 0 := by simp [hκ0.ne']
      rw [add_sub_cancel]
      by_contra hne
      have h6 := hup (κ * I) (by simpa using hκ0)
      rw [ite_eq_left (by simpa using hκ)] at h6
      have h7 : msProd (withZero B n) (κ * I) * g (κ * I) ≠ 0 := left_ne_zero_of_mul hne
      have h8 := ((((differentiable_msProd (withZero B n)).mul dg).analyticAt
        ((κ : ℂ) * I)).analyticOrderAt_eq_zero (f := fun k => msProd (withZero B n) k * g k)).2 h7
      have h9 : (res V (κ * I) : ℕ∞) = A.count ((κ : ℂ) * I) + analyticOrderAt g (κ * I) := by
        rw [res_eq hE hk0, ENat.natCast_toNat (analyticOrderAt_wJ_ne_top hE _),
          show wJ (cpx V) = fun k => msProd (withZero A (ordZero V)) k * g k from funext dV,
          order_factor _ dg, count_withZero, ite_eq_right hk0, add_zero]
      rw [order_factor _ dg, count_withZero, ite_eq_right hk0, add_zero, add_eq_zero] at h8
      rw [h8.2, add_zero] at h9
      have h10 : res V (κ * I) = A.count ((κ : ℂ) * I) := by exact_mod_cast h9
      have h11 : B.count ((κ : ℂ) * I) = 0 := by exact_mod_cast h8.1
      omega) (fun a ha b hb hab hn => by
        obtain ⟨y, y1, y2, y3⟩ := hint a ha b hb hab hn
        refine ⟨y, y1, y2, tendsto_nhds_unique (f := fun t : ℝ => prodU (withZero B n) g (t * I) -
          4 * ((t : ℂ) * I) ^ 2) (l := 𝓝[≠] y) ?_ (y3.congr' ?_)⟩
        · have : Continuous fun t : ℝ => prodU (withZero B n) g (t * I) - 4 * ((t : ℂ) * I) ^ 2 := by
            have := dP.continuous
            fun_prop
          exact (this.tendsto y).mono_left nhdsWithin_le_nhds
        · filter_upwards [eventually_notMem A y] with t ht
          rw [← changeRho_mul dV hc (by simp [ht.1]) ht.2.1 ht.2.2, wU, jostFunction_eq hE,
            mul_pow, I_sq]
          ring)
  exact ⟨W, hW, isChange_of_wU hE (hW.em hδ) dg dV hA' hB hup (fun k => by rw [h4]; ring) h5⟩

theorem IsChange.zero_notMem (h : IsChange V W A B) (hB : 0 ∉ B) : 0 ∉ A := fun h0 => by
  have h1 := h 0
  rw [res_zero, res_zero, Multiset.count_eq_zero_of_notMem hB] at h1
  exact absurd (Multiset.count_pos.2 h0) (by omega)

/-- **Theorem 1.8**, the new Jost function. -/
theorem jost_change (h𝒞 : IsClass 𝒞) (hV : 𝒞 V) (hW : 𝒞 W) (hB : 0 ∉ B)
    (h : IsChange V W A B) {k : ℂ} (hk : k ≠ 0) (hkA : k ∉ A) :
    jostFunction W k = changeR A B k * jostFunction V k := by
  have hA := h.zero_notMem hB
  obtain ⟨h1, h2⟩ := quotient_formula (h𝒞.em hV) (h𝒞.em hW) (h𝒞.order hV) (h𝒞.order hW) hA hB h
  have h3 := h2 k hk
  have h4 : msProd A k ≠ 0 := fun h => hkA (msProd_eq_zero.1 h)
  have h5 := h4
  rw [msProd_eq_mul hk] at h5
  have h6 := right_ne_zero_of_mul h5
  have h7 := left_ne_zero_of_mul h5
  rw [jostFunction_eq (h𝒞.em hV), jostFunction_eq (h𝒞.em hW), changeR]
  change _ = _ * msProd B k / msProd A k * _
  have h8 : k ^ ((A.card : ℤ) - B.card) * k ^ B.card = k ^ A.card := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hk]
    congr 1; omega
  rw [msProd_eq_mul hk, msProd_eq_mul hk, ← mul_assoc, h8, mul_div_mul_left _ _ h7,
    div_mul_eq_mul_div, eq_div_iff h6, h3, mul_comm]

/-- The products `w(k) w(-k)`. -/
theorem rho_change (h𝒞 : IsClass 𝒞) (hV : 𝒞 V) (hW : 𝒞 W) (hB : 0 ∉ B)
    (h : IsChange V W A B) {k : ℂ} (hk : k ≠ 0) (hkA : k ∉ A) (hkA' : -k ∉ A) :
    wU W k = changeRho A B k * wU V k := by
  have h1 := jost_change h𝒞 hV hW hB h hk hkA
  have h2 := jost_change h𝒞 hV hW hB h (neg_ne_zero.2 hk) hkA'
  rw [jostFunction_eq (h𝒞.em hV), jostFunction_eq (h𝒞.em hW)] at h1 h2
  rw [wU, wU, h1, h2, changeRho]
  ring

/-- The points of `A` and `B` are not real. -/
theorem IsChange.im_ne (h : IsChange V W A B) (hV : EM V) (hAB : Disjoint A B) {a : ℂ}
    (ha : a ∈ A) : a.im ≠ 0 := by
  have h1 := h a
  rw [Multiset.count_eq_zero_of_notMem fun hb => Multiset.disjoint_left.1 hAB ha hb] at h1
  exact res_im_ne_zero hV (by have := Multiset.count_pos.2 ha; omega)

/-- The convex hulls of the supports have the same length. -/
theorem hullLength_change (hV : CompactClass V) (hW : CompactClass W) (h : IsChange V W A B) :
    hullLength W = hullLength V := by
  set D : ℝ → Set ℂ := fun r => {z | ‖z‖ ≤ r} with hD
  have fin : ∀ {V}, CompactClass V → ∀ r, 1 ≤ r → countIn (res V) (D r) ≠ ⊤ := fun hV r hr => by
    obtain ⟨Q, -, -, ⟨C, hC⟩, -⟩ := hV.direct
    exact ((hC r hr).trans_lt ENNReal.ofReal_lt_top).ne
  have finB : ∀ (B : Multiset ℂ) r, countIn (fun z => B.count z) (D r) ≠ ⊤ := fun B r =>
    ((countIn_multiset_le B _).trans_lt (ENNReal.natCast_lt_top _)).ne
  have small : ∀ B : Multiset ℂ, Tendsto (fun r : ℝ =>
      (countIn (fun z => B.count z) (D r)).toReal / r) atTop (𝓝 0) := fun B => by
    refine squeeze_zero' ((eventually_gt_atTop 0).mono fun r hr => by positivity) ?_
      ((tendsto_const_nhds (x := (B.card : ℝ))).div_atTop tendsto_id)
    filter_upwards [eventually_gt_atTop 0] with r hr
    refine div_le_div_of_nonneg_right ?_ hr.le
    have := ENNReal.toReal_mono (ENNReal.natCast_ne_top B.card) (countIn_multiset_le B (D r))
    simpa using this
  have h1 := hW.density.add (small A)
  have h2 := hV.density.add (small B)
  rw [add_zero] at h1 h2
  have h3 := tendsto_nhds_unique (h1.congr' ?_) h2
  · have : (2 / Real.pi) ≠ 0 := by positivity
    exact mul_left_cancel₀ this h3
  · filter_upwards [eventually_ge_atTop 1] with r hr
    have := congrArg ENNReal.toReal (h.countIn (D r))
    rw [ENNReal.toReal_add (fin hW r hr) (finB A r),
      ENNReal.toReal_add (fin hV r hr) (finB B r)] at this
    rw [← add_div, ← add_div, this]

/-- **Theorem 1.8**, second part. -/
theorem change_spec' (h𝒞 : IsClass 𝒞) (hV : 𝒞 V) (hW : 𝒞 W) (hB : 0 ∉ B) (h : IsChange V W A B) :
    (∀ k : ℂ, k ≠ 0 → k ∉ A → jostFunction W k = changeR A B k * jostFunction V k) ∧
      (𝒞 = CompactClass → hullLength W = hullLength V) :=
  ⟨fun _ hk hkA => jost_change h𝒞 hV hW hB h hk hkA, fun e => by
    subst e; exact hullLength_change hV hW h⟩

end RapidDecay
