module

public import RapidDecay.StripRate
public import RapidDecay.StripLim
public import RapidDecay.PotentialB

/-!
# Sharpness of the resonance-free region

The potential of the numerator `b(k) = (sin k/k)^N P(k) (2ik - 1)`, where `P` is the sparse series of
`RowSeries`. Here `4k² + b(k) b(-k) = 4k² + (1+4k²)((sin k/k)^N P(k))²`.
-/

@[expose] public section

noncomputable section

open Filter Complex Set Topology
open scoped ComplexConjugate

namespace RapidDecay

/-- The numerator. -/
def bS (δ : ℝ) (g : ℂ → ℂ) (N : ℕ) (k : ℂ) : ℂ := g k ^ N * Ps δ k * (2 * I * k - 1)

variable {δ B : ℝ} {g : ℂ → ℂ} {N : ℕ}

theorem Ub_bS (eg : ∀ k, g (-k) = g k) (k : ℂ) : Ub (bS δ g N) k = Urow δ g N k := by
  simp only [Ub, bS, Urow, eg, Ps_neg]
  linear_combination (-(4 * k ^ 2) * (g k ^ N * Ps δ k) ^ 2) * I_sq

theorem bS_bound (hδ : 0 < δ) (hB : ∀ k, ‖g k‖ * (1 + ‖k‖) ≤ B * Real.exp |k.im|)
    (hN : 4 ≤ N) (k : ℂ) : ‖bS δ g N k‖ ≤ 10 * B ^ N *
      Real.exp (dd δ * |k.im| ^ rho δ + (N + 2 * Real.pi) * |k.im|) * ((1 + ‖k‖) ^ 3)⁻¹ := by
  set y := |k.im|
  have p : 1 ≤ 1 + ‖k‖ := by linarith [norm_nonneg k]
  have h1 := pow_le_pow_left₀ (by positivity) (hB k) N
  rw [mul_pow, mul_pow, ← Real.exp_natCast_mul] at h1
  have h2 : ‖2 * I * k - 1‖ ≤ 2 * (1 + ‖k‖) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_I, norm_ofNat, norm_one]; linarith
  have h3 := norm_Ps_le hδ k
  rw [bS, norm_mul, norm_mul, norm_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc _ ≤ ‖g k‖ ^ N * (5 * Real.exp (dd δ * y ^ rho δ + 2 * Real.pi * y)) * (2 * (1 + ‖k‖)) *
        (1 + ‖k‖) ^ 3 := by gcongr
    _ = 10 * Real.exp (dd δ * y ^ rho δ + 2 * Real.pi * y) * (‖g k‖ ^ N * (1 + ‖k‖) ^ 4) := by ring
    _ ≤ 10 * Real.exp (dd δ * y ^ rho δ + 2 * Real.pi * y) * (‖g k‖ ^ N * (1 + ‖k‖) ^ N) := by
        gcongr
    _ ≤ 10 * Real.exp (dd δ * y ^ rho δ + 2 * Real.pi * y) * (B ^ N * Real.exp (N * y)) := by gcongr
    _ = _ := by
        rw [show dd δ * y ^ rho δ + (N + 2 * Real.pi) * y =
          (dd δ * y ^ rho δ + 2 * Real.pi * y) + N * y by ring, Real.exp_add _ (N * y)]; ring

/-- **Proposition 6.1.** -/
theorem strip_sharp' (hδ : 0 < δ) (hN : 4 ≤ N) :
    ∃ V : ℝ → ℝ, Continuous V ∧ DecayClass δ V ∧ NoEigenvalues V ∧
      (∀ ν : ℝ, ν < 2 ^ (1 + δ) / ((1 + δ) * (2 * Real.pi) ^ δ) →
        ∃ C : ℝ, ∀ x : ℝ, |V x| ≤ C * Real.exp (-ν * |x| ^ (1 + δ))) ∧
      liminf (fun z : ℂ => ((|z.im| / Real.log ‖z‖ ^ (1 / rho δ) : ℝ) : EReal))
        (Bornology.cobounded ℂ ⊓ 𝓟 {z | res V z ≠ 0}) =
          (((N / (2 * Real.pi / rho δ)) ^ (1 / rho δ) : ℝ) : EReal) := by
  obtain ⟨g, B, dg, B0, hg, eg, sg, g0, hB⟩ := exists_sinc
  have hd := dd_pos hδ
  have hρ := one_lt_rho hδ
  have hpi := Real.pi_pos
  have dP := differentiable_Ps hδ
  have bb := bS_bound (g := g) hδ hB hN
  have db : Differentiable ℂ (bS δ g N) := by unfold bS; fun_prop
  have sb : ∀ k, bS δ g N (-conj k) = conj (bS δ g N k) := fun k => by
    simp only [bS, eg, sg, Ps_neg, Ps_conj, map_mul, map_pow, map_sub, map_one, conj_I, map_ofNat]
    ring
  have b0 : (bS δ g N 0).re < 0 := by
    have : bS δ g N 0 = -Ps δ 0 := by simp [bS, g0]
    rw [this, neg_re]; linarith [one_le_Ps_zero hδ]
  have strip : StripDecay (bS δ g N) := fun Y =>
    ⟨10 * B ^ N * Real.exp (dd δ * |Y| ^ rho δ + (N + 2 * Real.pi) * |Y|), fun k hk =>
      (bb k).trans (by
        have : |k.im| ≤ |Y| := hk.trans (le_abs_self Y)
        gcongr)⟩
  obtain ⟨V, cV, eV, nV, hU, hne, -, hl⟩ := exists_line_potential db sb strip b0
  have rate := fun ν h0 h1 => rate_of_lines (V := V) (ν := ν) (D := 10 * B ^ N)
    (A := N + 2 * Real.pi) hδ cV (by positivity) (by positivity) (fun Y S hY hS e x hx => by
      have l1 : ∀ u, ‖bS δ g N (ln Y u)‖ ≤ S * ((1 + ‖ln Y u‖) ^ 3)⁻¹ := fun u => by
        have := bb (ln Y u); rwa [ln_im, abs_of_pos (by linarith), ← e] at this
      have l2 : ∀ u, ‖bS δ g N (-ln Y u)‖ ≤ S * ((1 + ‖ln Y u‖) ^ 3)⁻¹ := fun u => by
        have := bb (-ln Y u)
        rwa [neg_im, abs_neg, norm_neg, ln_im, abs_of_pos (by linarith), ← e] at this
      exact hl Y S hY hS l1 l2 x hx) h0 h1
  have hν := nuS_pos hδ
  refine ⟨V, cV, ?_, nV, fun ν h1 => ?_, ?_⟩
  · obtain ⟨C, C0, hC⟩ := rate (nuS δ / 2) (by linarith) (by linarith)
    exact PointwiseDecay.decayClass hδ ⟨C, nuS δ / 2, 0, by linarith, fun x _ => hC x⟩ cV
  · have h1 : ν < nuS δ := h1
    obtain ⟨C, C0, hC⟩ := rate (max ν (nuS δ / 2)) (lt_max_of_lt_right (by linarith))
      (max_lt h1 (by linarith))
    refine ⟨C, fun x => (hC x).trans ?_⟩
    gcongr
    exact le_max_left _ _
  · have hres : ∀ z, res V z ≠ 0 ↔ Urow δ g N z = 0 ∧ z.im < 0 := fun z => by
      have e : wU V z = Urow δ g N z := by rw [hU, Ub_bS eg]
      have hlow := (noEigenvalues_iff_res eV).1 nV
      constructor
      · intro hz
        have h1 := hlow z hz
        have hz0 : z ≠ 0 := by rintro rfl; simp at h1
        rw [Ne, res_eq_zero_iff eV hz0, not_not] at hz
        exact ⟨by rw [← e, wU, hz, zero_mul], h1⟩
      · rintro ⟨h1, h2⟩
        have hz0 : z ≠ 0 := by rintro rfl; simp at h2
        rw [Ne, res_eq_zero_iff eV hz0, not_not]
        rw [← e, wU] at h1
        exact (mul_eq_zero.1 h1).resolve_right (hne _ (by simpa using h2))
    exact le_antisymm
      (liminf_le_rows hδ dg B0 hg hB (by omega) fun z h1 h2 => (hres z).2 ⟨h1, h2⟩)
      (le_liminf_rows hδ B0 hB fun z hz => ((hres z).1 hz).1)

end RapidDecay
