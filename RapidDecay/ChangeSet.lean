module

public import RapidDecay.ChangeFn
public import RapidDecay.FullSet
public import RapidDecay.RigidSmooth

/-!
# Finite changes: the new potential

The multiset `A ⊂ Res(V)` is replaced by `B` under the conditions of Theorem 1.8. The product
`w'(k) w'(-k)` of `RapidDecay.ChangeFn` satisfies the assumptions of the realization theorem.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Complex Set Topology
open scoped ComplexConjugate

namespace RapidDecay

variable {V W : ℝ → ℝ} {A B : Multiset ℂ} {g : ℂ → ℂ} {δ : ℝ} {K : Finset ℝ} {m n : ℕ}

/-- `A` with `m` points at the origin. -/
def withZero (A : Multiset ℂ) (m : ℕ) : Multiset ℂ := A + Multiset.replicate m 0

@[simp] theorem card_withZero (A : Multiset ℂ) (m : ℕ) : (withZero A m).card = A.card + m := by
  simp [withZero]

theorem count_withZero (A : Multiset ℂ) (m : ℕ) (z : ℂ) :
    (withZero A m).count z = A.count z + if z = 0 then m else 0 := by
  rw [withZero, Multiset.count_add, Multiset.count_replicate]
  simp only [eq_comm]

theorem msProd_withZero (A : Multiset ℂ) (m : ℕ) (k : ℂ) :
    msProd (withZero A m) k = k ^ m * msProd A k := by
  simp [msProd, withZero, mul_comm]

theorem symm_withZero (sA : SymmFin A) (m : ℕ) : SymmFin (withZero A m) := by
  rw [SymmFin, withZero, Multiset.map_add, Multiset.map_replicate]
  congr 1
  simp

theorem powerDiff_withZero (A B : Multiset ℂ) (m n : ℕ) {j : ℕ} (hj : j ≠ 0) :
    powerDiff (withZero A m) (withZero B n) j = powerDiff A B j := by
  simp [powerDiff, withZero, hj]

theorem notMem_of_le_res (h : ∀ z, A.count z ≤ res V z) : 0 ∉ A := fun h0 => by
  have := h 0
  rw [res_zero] at this
  exact absurd (Multiset.count_pos.2 h0) (by omega)

theorem res_im_ne_of_mem (hV : EM V) (h : ∀ z, A.count z ≤ res V z) {a : ℂ} (ha : a ∈ A) :
    a.im ≠ 0 :=
  res_im_ne_zero hV (by have := h a; have := Multiset.count_pos.2 ha; omega)

/-- `w_V` is divisible by the polynomial with the roots `A` and with the root `0`. -/
theorem exists_factor (hV : EM V) (hA : ∀ z, A.count z ≤ res V z) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ k, wJ (cpx V) k = msProd (withZero A (ordZero V)) k * g k := by
  obtain ⟨K, -, s⟩ := exists_scatData hV
  refine exists_div_msProd _ s.dw fun z => ?_
  rw [count_withZero, ← ENat.natCast_toNat (analyticOrderAt_wJ_ne_top hV z)]
  rcases eq_or_ne z 0 with rfl | hz
  · rw [Multiset.count_eq_zero_of_notMem (notMem_of_le_res hA), ite_eq_left rfl, zero_add, ordZero,
      jostFunction_eq hV]
  · rw [ite_eq_right hz, add_zero, ← res_eq hV hz]
    exact_mod_cast hA z

/-- The order of `P_A g`. -/
theorem order_factor (A : Multiset ℂ) (dg : Differentiable ℂ g) (z : ℂ) :
    analyticOrderAt (fun k => msProd A k * g k) z = A.count z + analyticOrderAt g z := by
  rw [← msProd_order]
  exact analyticOrderAt_mul ((differentiable_msProd _).analyticAt z) (dg.analyticAt z)

/-- `ϱ(k) w(k) w(-k) = w'(k) w'(-k)`. -/
theorem changeRho_mul (dV : ∀ k, wJ (cpx V) k = msProd (withZero A m) k * g k)
    (hc : m + A.card = n + B.card) {k : ℂ} (hk : k ≠ 0) (h1 : k ∉ A) (h2 : -k ∉ A) :
    changeRho A B k * wU V k = prodU (withZero B n) g k := by
  have key : ∀ k : ℂ, k ≠ 0 → k ∉ A →
      changeR A B k * wJ (cpx V) k = msProd (withZero B n) k * g k := fun k hk hkA => by
    have h3 : msProd A k ≠ 0 := fun h => hkA (msProd_eq_zero.1 h)
    have h4 : (k : ℂ) ^ ((A.card : ℤ) - B.card) * k ^ m = k ^ n := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hk]
      congr 1; omega
    rw [changeR, dV, msProd_withZero, msProd_withZero, ← h4]
    change _ * msProd B k / msProd A k * _ = _
    field_simp
  rw [changeRho, wU, prodU, ← key k hk h1, ← key (-k) (neg_ne_zero.2 hk) h2]
  ring

/-- The divisibility which gives `ϱ = 1 + O(k⁻⁴)`. -/
theorem sq_dvd (h : powerDiff A B 2 = 0) : Polynomial.X ^ 2 ∣ sqPoly B - sqPoly A := by
  refine Polynomial.X_pow_dvd_iff.2 fun j hj => ?_
  rw [Polynomial.coeff_sub]
  interval_cases j
  · rw [sqPoly_coeff_zero, sqPoly_coeff_zero, sub_self]
  · rw [sqPoly_coeff_one, sqPoly_coeff_one]
    rw [powerDiff] at h
    linear_combination -h

/-- The sign conditions for the new product. -/
theorem prodU_real (dg : Differentiable ℂ g) (sA : SymmFin A) (sB : SymmFin B)
    (dV : ∀ k, wJ (cpx V) k = msProd A k * g k) (hc : A.card = B.card)
    (hA : ∀ a ∈ A, a.im ≠ 0 ∨ a = 0)
    (hp : ∀ x : ℝ, 0 < x → 4 * x ^ 2 ≤ (prodU B g x).re) (x : ℝ) :
    (prodU B g x - 4 * (x : ℂ) ^ 2).im = 0 ∧ 0 ≤ (prodU B g x - 4 * (x : ℂ) ^ 2).re := by
  have e : ∀ x : ℝ, (4 * (x : ℂ) ^ 2) = ((4 * x ^ 2 : ℝ) : ℂ) := fun x => by push_cast; ring
  have hcon : Continuous fun x : ℝ => prodU B g x :=
    (differentiable_prodU B dg).continuous.comp continuous_ofReal
  have hUV : ∀ k, prodU A g k = wU V k := fun k => by rw [prodU, wU, dV, dV]
  have him0 : ∀ x : ℝ, 0 < x → (prodU B g x).im = 0 := fun x hx => by
    have h1 := prodU_mul hc g (k := x) (by exact_mod_cast hx.ne')
    have h2 := sqPoly_ne_zero hx.ne' hA
    have eA := sqPoly_real sA ((x ^ 2)⁻¹)
    have eB := sqPoly_real sB ((x ^ 2)⁻¹)
    rw [ofReal_inv, ofReal_pow] at eA eB
    rw [hUV, wU_real] at h1
    have h3 := congrArg Complex.im h1
    rw [mul_im, mul_im, eA, eB, ofReal_im, mul_zero, mul_zero, zero_mul, zero_add, zero_add] at h3
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact h4
    · exact absurd (Complex.ext h4 eA) h2
  have him1 : ∀ x : ℝ, 0 ≤ x → (prodU B g x).im = 0 ∧ 4 * x ^ 2 ≤ (prodU B g x).re := by
    intro x hx
    have hcl : IsClosed {x : ℝ | (prodU B g x).im = 0 ∧ 4 * x ^ 2 ≤ (prodU B g x).re} :=
      (isClosed_eq (continuous_im.comp hcon) continuous_const).inter
        (isClosed_le (by fun_prop) (continuous_re.comp hcon))
    have : closure (Ioi (0 : ℝ)) ⊆ _ := hcl.closure_subset_iff.2 fun x hx => ⟨him0 x hx, hp x hx⟩
    rw [closure_Ioi] at this
    exact this hx
  have h2 : (prodU B g x).im = 0 ∧ 4 * x ^ 2 ≤ (prodU B g x).re := by
    rcases le_total 0 x with hx | hx
    · exact him1 x hx
    · have := him1 (-x) (by linarith)
      rwa [ofReal_neg, prodU_neg, neg_sq] at this
  rw [e, sub_im, ofReal_im, h2.1, sub_zero, sub_re, ofReal_re]
  exact ⟨rfl, by linarith⟩

/-- The new resonance set. -/
theorem isChange_of_wU (hV : EM V) (hW : EM W) (dg : Differentiable ℂ g)
    (dV : ∀ k, wJ (cpx V) k = msProd (withZero A m) k * g k)
    (hA' : ∀ a ∈ A, a.im ≠ 0) (hB' : ∀ b ∈ B, b.im ≠ 0)
    (hup : ∀ z : ℂ, 0 < z.im →
      res V z + B.count z = A.count z + if z.re = 0 ∧ z.im ∈ K then 1 else 0)
    (hU : ∀ k, wU W k = prodU (withZero B n) g k)
    (hw : ∀ k : ℂ, 0 < k.im → (wJ (cpx W) k = 0 ↔ ∃ κ ∈ K, k = κ * I)) : IsChange V W A B := by
  have up : ∀ z : ℂ, 0 < z.im → res W z = if z.re = 0 ∧ z.im ∈ K then 1 else 0 := fun z hz => by
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz
    split_ifs with hc
    · have e : z = (z.im : ℂ) * I := by apply Complex.ext <;> simp [hc.1]
      have h1 := analyticOrderAt_wJ_upper hW hz ((hw _ (by simpa using hz)).2 ⟨_, hc.2, rfl⟩)
      rw [← e] at h1
      rw [res_eq hW hz0, h1]; rfl
    · rw [res_eq_zero_iff hW hz0]
      intro h0
      obtain ⟨κ, hκ, rfl⟩ := (hw z hz).1 h0
      exact hc (by simpa using hκ)
  have oV : ∀ z : ℂ, z ≠ 0 → (res V z : ℕ∞) = A.count z + analyticOrderAt g z := fun z hz => by
    rw [res_eq hV hz, ENat.natCast_toNat (analyticOrderAt_wJ_ne_top hV z),
      show wJ (cpx V) = fun k => msProd (withZero A m) k * g k from funext dV, order_factor _ dg,
      count_withZero, ite_eq_right hz, add_zero]
  have og : ∀ z : ℂ, z ≠ 0 → analyticOrderAt g z ≠ ⊤ := fun z hz h => by
    have := oV z hz
    rw [h, add_top] at this
    exact ENat.natCast_ne_top _ this
  intro z
  rcases lt_trichotomy z.im 0 with hz | hz | hz
  · have hz0 : z ≠ 0 := by rintro rfl; simp at hz
    have hz1 := neg_ne_zero.2 hz0
    have h1 := wU_order hW z
    have dB : Differentiable ℂ fun k => msProd (withZero B n) k * g k :=
      (differentiable_msProd _).mul dg
    have h2 : analyticOrderAt (fun k => msProd (withZero B n) (-k) * g (-k)) z =
        analyticOrderAt (fun k => msProd (withZero B n) k * g k) (-z) :=
      analyticOrderAt_comp_neg (fun k => msProd (withZero B n) k * g k) z
    have h4 : Differentiable ℂ fun k => msProd (withZero B n) (-k) * g (-k) :=
      dB.comp differentiable_neg
    have h3 : analyticOrderAt (wU W) z = (B.count z + analyticOrderAt g z) +
        (B.count (-z) + analyticOrderAt g (-z)) := by
      rw [show wU W = (fun k => msProd (withZero B n) k * g k) *
        (fun k => msProd (withZero B n) (-k) * g (-k)) from funext hU,
        analyticOrderAt_mul (dB.analyticAt z) (h4.analyticAt z), h2,
        order_factor _ dg, order_factor _ dg, count_withZero, count_withZero, ite_eq_right hz0,
        ite_eq_right hz1, add_zero, add_zero]
    have a1 := oV z hz0
    have a2 := oV (-z) hz1
    have a3 := hup (-z) (by simpa using hz)
    rw [← up (-z) (by simpa using hz)] at a3
    rw [← res_eq hW hz0, ← res_eq hW hz1, h3] at h1
    rw [← ENat.natCast_toNat (og z hz0)] at a1 h1
    rw [← ENat.natCast_toNat (og (-z) hz1)] at a2 h1
    norm_cast at a1 a2 h1
    omega
  · have hn : ∀ {A : Multiset ℂ}, (∀ a ∈ A, a.im ≠ 0) → A.count z = 0 := fun h =>
      Multiset.count_eq_zero_of_notMem fun h1 => h z h1 hz
    rw [hn hA', hn hB', not_ne_iff.1 fun h1 => res_im_ne_zero hV h1 hz,
      not_ne_iff.1 fun h1 => res_im_ne_zero hW h1 hz]
  · rw [up z hz, hup z hz, add_comm]

end RapidDecay
