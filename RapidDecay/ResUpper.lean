module

public import RapidDecay.Classes
public import RapidDecay.OfPotential

/-!
# Zeros of the Jost function in the closed upper half-plane

The zeros in the open upper half-plane are simple and correspond to the eigenvalues. On the real
axis only the origin can be a zero, and this zero is simple.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

variable {V : ℝ → ℝ}

/-- `|w(u)|² ≥ 4u²` on the real axis. -/
theorem four_sq_le_norm_wJ (hV : EM V) (u : ℝ) : 4 * u ^ 2 ≤ ‖wJ (cpx V) u‖ ^ 2 := by
  obtain ⟨K, -, h⟩ := exists_scatData hV
  rw [h.norm_sq u]
  linarith [sq_nonneg ‖bJ (cpx V) u‖]

/-- The order of the zero of `w` at the origin is at most one. -/
theorem ordZero_le_one (hV : EM V) : ordZero V ≤ 1 := by
  by_contra! h
  have hw := (differentiable_wJ hV.ofReal).analyticAt 0
  rw [ordZero, jostFunction_eq hV] at h
  have h2 : ((2 : ℕ) : ℕ∞) ≤ analyticOrderAt (wJ (cpx V)) 0 :=
    (Nat.cast_le.2 h).trans (ENat.natCast_toNat_le_self _)
  obtain ⟨g, hg, hgw⟩ := (natCast_le_analyticOrderAt hw).1 h2
  have h3 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖wJ (cpx V) z‖ ≤ ‖z‖ ^ 2 * (‖g 0‖ + 1) := by
    filter_upwards [hgw, hg.continuousAt.norm.eventually_lt_const (lt_add_one ‖g 0‖)] with z h4 h5
    rw [h4, sub_zero, smul_eq_mul, norm_mul, norm_pow]
    gcongr
  have ht : Tendsto (fun u : ℝ => (u : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have h6 : Tendsto (fun u : ℝ => u ^ 2 * (‖g 0‖ + 1) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun u : ℝ => u ^ 2 * (‖g 0‖ + 1) ^ 2 := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨u, hu1, hu2, hu3⟩ := ((ht.eventually h3).and ((h6.eventually_lt_const
    (show (0 : ℝ) < 4 by norm_num)).and self_mem_nhdsWithin)).exists
  have hu : 0 < u := hu3
  have h7 := four_sq_le_norm_wJ hV u
  rw [norm_real, Real.norm_eq_abs, sq_abs] at hu1
  have h8 : ‖wJ (cpx V) u‖ ^ 2 ≤ (u ^ 2 * (‖g 0‖ + 1)) ^ 2 := by gcongr
  have h9 : 0 < u ^ 2 := by positivity
  nlinarith

/-- The zeros of `w` in the open upper half-plane are simple. -/
theorem analyticOrderAt_wJ_upper (hV : EM V) {κ : ℝ} (hκ : 0 < κ)
    (h0 : wJ (cpx V) (κ * I) = 0) : analyticOrderAt (wJ (cpx V)) (κ * I) = 1 := by
  refine ((differentiable_wJ hV.ofReal).analyticAt _).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    h0 fun hd => ?_
  obtain ⟨N, -, hN⟩ := norming hV hκ h0
  have hb : bJ (cpx V) (κ * I) = 0 := by
    rw [hd, mul_zero] at hN
    exact (mul_eq_zero.1 hN.symm).resolve_left I_ne_zero
  have h1 := wJ_unit hV.ofReal (κ * I)
  rw [h0, hb, mul_pow, I_sq] at h1
  have h2 : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  apply pow_ne_zero 2 h2
  linear_combination h1 / 4

theorem res_eq (hV : EM V) {k : ℂ} (hk : k ≠ 0) :
    res V k = (analyticOrderAt (wJ (cpx V)) k).toNat := by
  rw [res, ite_eq_right hk, jostFunction_eq hV]

theorem res_eq_zero_iff (hV : EM V) {k : ℂ} (hk : k ≠ 0) : res V k = 0 ↔ wJ (cpx V) k ≠ 0 := by
  rw [res_eq hV hk, ENat.toNat_eq_zero, or_iff_left (analyticOrderAt_wJ_ne_top hV k),
    ((differentiable_wJ hV.ofReal).analyticAt k).analyticOrderAt_eq_zero]

theorem res_upper' (hV : EM V) :
    ∃ K : Finset ℝ, (∀ κ ∈ K, 0 < κ) ∧ (∀ E : ℝ, IsEigenvalue V E ↔ ∃ κ ∈ K, E = -κ ^ 2) ∧
      res V = addEigen (resLow V) K := by
  obtain ⟨K, hK, h⟩ := exists_scatData hV
  refine ⟨K, h.pos, fun E => ?_, funext fun z => ?_⟩
  · rw [isEigenvalue_iff' hV, jostFunction_eq hV]
    exact ⟨fun ⟨κ, h1, h2, h3⟩ => ⟨κ, (hK κ).2 ⟨h1, h3⟩, h2⟩,
      fun ⟨κ, h1, h2⟩ => ⟨κ, h.pos κ h1, h2, ((hK κ).1 h1).2⟩⟩
  · unfold addEigen resLow
    rcases lt_trichotomy z.im 0 with hz | hz | hz
    · have : ¬ (z.re = 0 ∧ z.im ∈ K) := fun h1 => by linarith [h.pos _ h1.2]
      simp [hz, this]
    · have h1 : ¬ (z.re = 0 ∧ z.im ∈ K) := fun h1 => by linarith [h.pos _ h1.2]
      have h2 : res V z = 0 := by
        rcases eq_or_ne z 0 with rfl | h0
        · simp [res]
        · have e : z = (z.re : ℂ) := Complex.ext rfl (by simp [hz])
          rw [res_eq_zero_iff hV h0, e]
          exact wJ_ne_zero hV fun h3 => h0 (by rw [e, h3]; simp)
      simp [h1, h2]
    · have hz0 : z ≠ 0 := by rintro rfl; simp at hz
      have hz1 : ¬ z.im < 0 := not_lt.2 hz.le
      rw [ite_eq_right hz1, zero_add]
      split_ifs with h1
      · have e : z = (z.im : ℂ) * I := Complex.ext (by simp [h1.1]) (by simp)
        have h2 := ((hK _).1 h1.2).2
        rw [res_eq hV hz0, e, analyticOrderAt_wJ_upper hV hz h2]; rfl
      · rw [res_eq_zero_iff hV hz0]
        intro h2
        obtain ⟨κ, hκ, rfl⟩ := h.zeros z hz h2
        exact h1 ⟨by simp, by simpa using hκ⟩

theorem jostFunction_spec'' (hV : EM V) :
    IsJostFunction V (jostFunction V) ∧ (∀ w, IsJostFunction V w → w = jostFunction V) ∧
      (∀ k : ℂ, analyticOrderAt (jostFunction V) k ≠ ⊤) ∧
      (∀ x : ℝ, x ≠ 0 → jostFunction V x ≠ 0) ∧ ordZero V ≤ 1 := by
  obtain ⟨h1, h2, h3⟩ := jostFunction_spec' hV
  exact ⟨h1, h2, h3, fun x hx => by rw [jostFunction_eq hV]; exact wJ_ne_zero hV hx,
    ordZero_le_one hV⟩

end RapidDecay
