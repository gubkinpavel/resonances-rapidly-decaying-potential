module

public import RapidDecay.BalanceBound
public import RapidDecay.BalanceCircle
public import RapidDecay.Divide
public import RapidDecay.Pairing
public import RapidDecay.Necessity

/-!
# The factor in a disc

For an even entire function `H ≥ 0` on the real line and a disc about the origin we split the zeros
of `H` in the disc between `Z(z)` and `Z(-z)` by balanced signs.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open Set Metric Filter Topology Complex

namespace RapidDecay

theorem exists_sqrt_ball {g : ℂ → ℂ} (dg : Differentiable ℂ g) {R : ℝ} (hR : 0 < R)
    (h : ∀ k ∈ ball (0 : ℂ) R, g k ≠ 0) :
    ∃ e : ℂ → ℂ, DifferentiableOn ℂ e (ball 0 R) ∧ ∀ k ∈ ball (0 : ℂ) R, e k ^ 2 = g k := by
  obtain ⟨u, hu⟩ := (show DifferentiableOn ℂ (fun k => deriv g k / g k) (ball 0 R) from
    dg.deriv.differentiableOn.div dg.differentiableOn h).isExactOn_ball
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hR
  have hc : ∀ k ∈ ball (0 : ℂ) R, HasDerivAt (fun k => g k * cexp (-u k)) 0 k := fun k hk => by
    refine ((dg k).hasDerivAt.mul (hu k hk).fun_neg.cexp).congr_deriv ?_
    have := h k hk; field_simp; ring
  have h1 : ∀ k ∈ ball (0 : ℂ) R, g k * cexp (-u k) = g 0 * cexp (-u 0) := fun k hk =>
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
      (fun x hx => (hc x hx).differentiableAt.differentiableWithinAt) (fun x hx => (hc x hx).deriv) hk h0
  have hc0 : g 0 * cexp (-u 0) ≠ 0 := mul_ne_zero (h 0 h0) (Complex.exp_ne_zero _)
  refine ⟨fun k => cexp ((u k + Complex.log (g 0 * cexp (-u 0))) / 2), fun k hk =>
    ((((hu k hk).differentiableAt.add_const _).div_const 2).cexp).differentiableWithinAt,
    fun k hk => ?_⟩
  rw [← Complex.exp_natCast_mul]
  have : ((2 : ℕ) : ℂ) * ((u k + Complex.log (g 0 * cexp (-u 0))) / 2) =
      u k + Complex.log (g 0 * cexp (-u 0)) := by push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_log hc0, ← h1 k hk, mul_left_comm, ← Complex.exp_add]
  simp

variable {H : ℂ → ℂ}

/-- The multiplicity of a zero. -/
def ordn (H : ℂ → ℂ) (z : ℂ) : ℕ := (analyticOrderAt H z).toNat

/-- The assumptions on `H`. -/
structure EvenPos (H : ℂ → ℂ) : Prop where
  d : Differentiable ℂ H
  even : ∀ z, H (-z) = H z
  real : ∀ x : ℝ, (H x).im = 0 ∧ 0 ≤ (H x).re
  ne : ∃ w, H w ≠ 0

namespace EvenPos

theorem top (h : EvenPos H) (z : ℂ) : analyticOrderAt H z ≠ ⊤ := by
  obtain ⟨w, hw⟩ := h.ne
  intro h1
  have h2 := (h.d.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ z) (analyticOrderAt_eq_top.1 h1)
  exact hw (h2 (mem_univ w))

theorem ordn_eq_zero (h : EvenPos H) {z : ℂ} : ordn H z = 0 ↔ H z ≠ 0 := by
  rw [ordn, ENat.toNat_eq_zero, (h.d.analyticAt z).analyticOrderAt_eq_zero]
  simp [h.top z]

theorem symm (h : EvenPos H) (z : ℂ) : H (-conj z) = conj (H z) := by
  have d2 : Differentiable ℂ fun z => conj (H (-conj z)) := fun z => by
    have h1 : DifferentiableAt ℂ (fun w => H (-w)) (conj z) :=
      (h.d.comp differentiable_neg) (conj z)
    simpa [Function.comp_def] using h1.hasDerivAt.conj_conj.differentiableAt
  have := congrFun (eq_of_eq_real d2 h.d fun u _ => by
    rw [conj_ofReal, h.even]; exact conj_eq_iff_im.2 (h.real u).1) z
  simpa using congrArg conj this

theorem ordn_neg (h : EvenPos H) (z : ℂ) : ordn H (-z) = ordn H z := by
  have h1 := analyticOrderAt_comp_of_deriv_ne_zero (f := H) (g := fun w : ℂ => -w) (z₀ := z)
    (by fun_prop) (by simp)
  have e : H ∘ (fun w : ℂ => -w) = H := funext h.even
  rw [e] at h1
  rw [ordn, ordn, h1]

theorem ordn_symm (h : EvenPos H) (z : ℂ) : ordn H (-conj z) = ordn H z := by
  rw [ordn, ordn, analyticOrderAt_symm h.d h.symm]

theorem ordn_conj (h : EvenPos H) (z : ℂ) : ordn H (conj z) = ordn H z := by
  rw [← h.ordn_neg (conj z), h.ordn_symm]

/-- The real zeros have even multiplicities. -/
theorem odd_im (h : EvenPos H) {z : ℂ} (hz : Odd (ordn H z)) : z.im ≠ 0 := by
  intro h0
  obtain ⟨g, dg, hg, he⟩ := exists_div_pow h.d (h.top z)
  have ez : z = (z.re : ℂ) := Complex.ext rfl (by simp [h0])
  set x := z.re
  have val : ∀ t : ℝ, H t = (((t - x) ^ ordn H z : ℝ) : ℂ) * g t := fun t => by
    have h1 := he t
    have h2 : ((t : ℂ) - z) = ((t - x : ℝ) : ℂ) := by rw [ofReal_sub, ← ez]
    rw [h2] at h1
    rw [h1, ofReal_pow]; rfl
  have him : ∀ t : ℝ, t ≠ x → (g t).im = 0 := fun t ht => by
    have h1 := (h.real t).1
    rw [val, im_ofReal_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ (sub_ne_zero.2 ht))
  have cg : Continuous fun t : ℝ => g t := dg.continuous.comp continuous_ofReal
  have lim : ∀ s : Set ℝ, Tendsto (fun t : ℝ => g t) (𝓝[s] x) (𝓝 (g z)) := fun s => by
    have := (cg.tendsto x).mono_left (nhdsWithin_le_nhds (s := s))
    rwa [← ez] at this
  have i0 : (g z).im = 0 := tendsto_nhds_unique ((continuous_im.tendsto _).comp (lim (Ioi x)))
    (tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with t ht using (him t (ne_of_gt ht)).symm))
  have r1 : 0 ≤ (g z).re := ge_of_tendsto ((continuous_re.tendsto _).comp (lim (Ioi x))) (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h1 := (h.real t).2
    rw [val, re_ofReal_mul] at h1
    have ht' : 0 < t - x := sub_pos.2 ht
    exact nonneg_of_mul_nonneg_right h1 (by positivity))
  have r2 : (g z).re ≤ 0 := le_of_tendsto ((continuous_re.tendsto _).comp (lim (Iio x))) (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h1 := (h.real t).2
    rw [val, re_ofReal_mul] at h1
    have ht' : t - x < 0 := sub_neg.2 ht
    exact nonpos_of_mul_nonneg_right h1 (hz.pow_neg ht'))
  exact hg (Complex.ext (le_antisymm r2 r1) i0)

theorem finite_zeros (h : EvenPos H) {K : Set ℂ} (hK : IsCompact K) :
    (K ∩ {w | H w = 0}).Finite := by
  obtain ⟨w, hw⟩ := h.ne
  have h1 : H ⁻¹' {0}ᶜ ∈ codiscrete ℂ := by
    have := (h.d.differentiableOn.analyticOnNhd isOpen_univ).preimage_zero_mem_codiscreteWithin hw
      (mem_univ w) isConnected_univ
    exact this
  have := hK.finite_sdiff_of_mem_codiscreteWithin (codiscreteWithin_mono (subset_univ K) h1)
  refine this.subset fun z hz => ⟨hz.1, fun h2 => h2 hz.2⟩

end EvenPos

end RapidDecay
