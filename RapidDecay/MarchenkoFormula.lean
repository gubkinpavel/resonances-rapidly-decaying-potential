module

public import RapidDecay.OfPotential
public import RapidDecay.RightSolution

/-!
# The potential in terms of the data on a horizontal line

For a continuous potential whose function `b` is `O(|k|^{-3})` in strips,
`V(x) = 2i ∫ m(k') e^{2ik'x} (2ik' - J(k', x)) dk'` over `Im k' = Y`, where `m = (i/2π) b/w` and
`J(k, x) = ∫_x^∞ V a₊`. The first term is the Fourier transform of a square integrable function.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

variable {V : ℝ → ℝ} {K : Finset ℝ}

theorem marchenko_formula (hV : EM V) (hc : Continuous V)
    (h : ScatData (wJ (cpx V)) (bJ (cpx V)) K) (hb : StripDecay (bJ (cpx V))) {Y : ℝ}
    (hY1 : 1 ≤ Y) (hK : ∀ κ ∈ K, κ < Y) (x : ℝ) :
    (V x : ℂ) = 2 * I * ∫ u, mrc (wJ (cpx V)) (bJ (cpx V)) x (ln Y u) *
      (2 * I * ln Y u - jostJ (cpx V) (ln Y u) x) := by
  have hY : 0 < Y := by linarith
  obtain ⟨S, hS⟩ := h.exists_lineBound hb hY hK
  obtain ⟨U, A, A1, hU, hd, hfp, hf, -⟩ := h.line_solution hb hY1 hK hS
  have hq : Continuous (cpx V) := continuous_ofReal.comp hc
  have eA : ∀ k : ℂ, -Y < k.im → ∀ x, A x k = jostA (cpx V) k x := fun k hk x => by
    obtain ⟨α, γ, h1, h2⟩ := hfp x
    rw [← h2 k hk, (FP.unique h h1 (fp_jostA hV.ofReal x)).1]
  have dJ : ∀ (k : ℂ) (x : ℝ), HasDerivAt (jostA (cpx V) k)
      (-(2 * I * k) * (jostA (cpx V) k x - 1) - jostJ (cpx V) k x) x := fun k x =>
    (isPrim_jostA hV.ofReal k).hasDerivAt (by
      have h1 := continuous_jostA hV.ofReal k
      have h2 := (isPrim_jostJ hV.ofReal k).continuous
      fun_prop) x
  have eA1 : ∀ k : ℂ, -Y < k.im → ∀ x, A1 x k =
      -(2 * I * k) * (jostA (cpx V) k x - 1) - jostJ (cpx V) k x := fun k hk x => by
    have h1 := (hd x k hk).1
    rw [show (fun x => A x k) = jostA (cpx V) k from funext (eA k hk)] at h1
    exact h1.unique (dJ k x)
  have eU : (V x : ℂ) = U x := by
    obtain ⟨α, γ, h1, h2⟩ := hfp x
    obtain ⟨u, -, hu, -⟩ := h1.exists_ne_zero
    have hk : -Y < (u : ℂ).im := by simpa using hY
    rw [h2 _ hk, eA _ hk] at hu
    refine eq_of_ode (A := jostA (cpx V) u) (A' := fun x => A x u) (c := 2 * I * u)
      (fun x => (eA _ hk x).symm) (dJ u) (fun x => (hd x u hk).1) ?_ (hd x u hk).2 hu
    have h3 := (isPrim_jostJ hV.ofReal u).hasDerivAt
      ((hq.mul (continuous_jostA hV.ofReal u)).neg) x
    refine ((((dJ u x).sub_const 1).const_mul (-(2 * I * (u : ℂ)))).sub h3).congr_deriv ?_
    ring
  rw [eU, hf]
  congr 2; ext u
  have hk : -Y < (ln Y u).im := by rw [ln_im]; linarith
  rw [eA _ hk, eA1 _ hk]; ring

end RapidDecay
