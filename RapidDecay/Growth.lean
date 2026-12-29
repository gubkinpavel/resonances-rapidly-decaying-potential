module

public import RapidDecay.Classes
public import RapidDecay.OfPotential
public import RapidDecay.Order

/-!
# Growth of the scattering coefficients in the classes `𝒲_δ`

The exponential moments of `V ∈ 𝒲_δ` satisfy (2.7), `M(v) ≤ C exp(C v^ρ)` with `ρ = 1 + 1/δ`. Hence
`w(k) - 2ik` and `k B(k)` are bounded by `exp(C (1 + |Im k|)^ρ)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

variable {V : ℝ → ℝ} {δ : ℝ}

theorem one_lt_rho (hδ : 0 < δ) : 1 < rho δ := by unfold rho; linarith [one_div_pos.2 hδ]

/-- `a t ≤ c t^{1+δ} + c^{-1/δ} a^ρ`. -/
theorem linear_le_rpow' (hδ : 0 < δ) {a c t : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (ht : 0 ≤ t) :
    a * t ≤ c * t ^ (1 + δ) + (c ^ (1 / δ))⁻¹ * a ^ rho δ := by
  have e : (c ^ (1 / δ))⁻¹ * a ^ rho δ = a * (a / c) ^ (1 / δ) := by
    rw [rho, Real.rpow_add_of_nonneg ha zero_le_one (by positivity), Real.rpow_one,
      Real.div_rpow ha hc.le]
    ring
  rw [e]
  set t₀ := (a / c) ^ (1 / δ)
  have h0 : 0 ≤ t₀ := by positivity
  rcases le_total t t₀ with h | h
  · have : a * t ≤ a * t₀ := by gcongr
    have : 0 ≤ c * t ^ (1 + δ) := by positivity
    linarith
  · have h1 : a / c ≤ t ^ δ := by
      calc a / c = t₀ ^ δ := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ.ne', Real.rpow_one]
        _ ≤ _ := by gcongr
    have h2 : t ^ (1 + δ) = t * t ^ δ := by
      rw [Real.rpow_add_of_nonneg ht zero_le_one hδ.le, Real.rpow_one]
    rw [div_le_iff₀ hc] at h1
    have h3 := mul_le_mul_of_nonneg_left h1 ht
    rw [h2]
    have : 0 ≤ a * t₀ := by positivity
    linarith

/-- (2.7), a bound for the exponential moments. -/
theorem DecayClass.moment_le (hδ : 0 < δ) (h : DecayClass δ V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ℝ, 0 ≤ v →
      ∫ t, |V t| * Real.exp (v * |t|) ≤ Real.exp (C * (1 + v) ^ rho δ) := by
  have hem := h.em hδ
  obtain ⟨hV, c, hc, hi⟩ := h
  have hρ := one_lt_rho hδ
  set K := (c ^ (1 / δ))⁻¹ * 2 ^ rho δ
  have hK : 0 ≤ K := by positivity
  set N := ∫ t, V t ^ 2 * Real.exp (c * |t| ^ (1 + δ))
  set N' := ∫ t : ℝ, Real.exp (-|t|)
  have hN : 0 ≤ N := integral_nonneg fun t => by positivity
  have hN' : 0 ≤ N' := integral_nonneg fun t => by positivity
  refine ⟨N + N' + K, by positivity, fun v hv => ?_⟩
  have h1 : 1 ≤ (1 + v) ^ rho δ := Real.one_le_rpow (by linarith) (by linarith)
  have hp : ∀ t : ℝ, |V t| * Real.exp (v * |t|) ≤ V t ^ 2 * Real.exp (c * |t| ^ (1 + δ)) +
      Real.exp (K * (1 + v) ^ rho δ) * Real.exp (-|t|) := fun t => by
    have h2 := linear_le_rpow' hδ (a := 2 * v + 1) (t := |t|) (by positivity) hc (abs_nonneg t)
    have h3 : (c ^ (1 / δ))⁻¹ * (2 * v + 1) ^ rho δ ≤ K * (1 + v) ^ rho δ := by
      rw [mul_assoc, ← Real.mul_rpow (by norm_num) (by positivity)]
      gcongr
      linarith
    set E := Real.exp (c * |t| ^ (1 + δ) / 2)
    have hE : 0 < E := Real.exp_pos _
    have e1 : Real.exp (c * |t| ^ (1 + δ)) = E ^ 2 := by
      rw [← Real.exp_natCast_mul]; push_cast; ring_nf
    have e2 : (Real.exp (v * |t|) / E) ^ 2 ≤ Real.exp (K * (1 + v) ^ rho δ) * Real.exp (-|t|) := by
      rw [div_pow, ← e1, ← Real.exp_natCast_mul, ← Real.exp_sub, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      push_cast
      linarith
    have e3 : |V t| * Real.exp (v * |t|) = (|V t| * E) * (Real.exp (v * |t|) / E) := by field_simp
    have e4 := two_mul_le_add_sq (|V t| * E) (Real.exp (v * |t|) / E)
    have e5 : 0 ≤ (|V t| * E) * (Real.exp (v * |t|) / E) := by positivity
    rw [e1, e3]
    rw [mul_pow, sq_abs] at e4
    linarith
  calc ∫ t, |V t| * Real.exp (v * |t|)
      ≤ ∫ t, (V t ^ 2 * Real.exp (c * |t| ^ (1 + δ)) +
        Real.exp (K * (1 + v) ^ rho δ) * Real.exp (-|t|)) :=
        integral_mono (by simpa using hem.2 v) (hi.add (integrable_exp_neg_abs'.const_mul _)) hp
    _ = N + Real.exp (K * (1 + v) ^ rho δ) * N' := by
        rw [integral_add hi (integrable_exp_neg_abs'.const_mul _), integral_const_mul]
    _ ≤ (N + N' + 1) * Real.exp (K * (1 + v) ^ rho δ) := by
        have : 1 ≤ Real.exp (K * (1 + v) ^ rho δ) := Real.one_le_exp (by positivity)
        nlinarith
    _ ≤ Real.exp (N + N') * Real.exp (K * (1 + v) ^ rho δ) := by
        gcongr; exact Real.add_one_le_exp _
    _ ≤ _ := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        nlinarith [mul_le_mul_of_nonneg_left h1 (add_nonneg hN hN')]

theorem wtail_cpx_le (hV : EM V) {c : ℝ} (hc : 0 ≤ c) :
    wtail (cpx V) c 0 ≤ ∫ t, |V t| * Real.exp (c * |t|) := by
  have := wtail_le hV.ofReal c 0
  rw [abs_of_nonneg hc] at this
  simpa using this

theorem wtail_refl_le (hV : EM V) {c : ℝ} (hc : 0 ≤ c) :
    wtail (refl (cpx V)) c 0 ≤ ∫ t, |V t| * Real.exp (c * |t|) := by
  have := wtail_le (em_refl hV.ofReal) c 0
  rw [abs_of_nonneg hc] at this
  refine this.trans (le_of_eq ?_)
  rw [← integral_neg_eq_self]
  simp [refl]

/-- A bound outside the unit disc extends to the whole plane. -/
theorem extend_bound {f : ℂ → ℂ} (hf : Continuous f) {g : ℂ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ k, 1 ≤ g k) (h : ∀ k : ℂ, 1 ≤ ‖k‖ → ‖f k‖ ≤ Real.exp (C * g k)) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ k : ℂ, ‖f k‖ ≤ Real.exp (C' * g k) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hf.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  refine ⟨C + M, by positivity, fun k => ?_⟩
  have h0 := hg k
  rcases le_total ‖k‖ 1 with hk | hk
  · calc ‖f k‖ ≤ M := hM k (by simpa using hk)
      _ ≤ Real.exp M := by linarith [Real.add_one_le_exp M]
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  · exact (h k hk).trans (Real.exp_le_exp.2 (by nlinarith))

theorem poly_le_exp {A X : ℝ} (hA : 0 ≤ A) (hX : 0 ≤ X) {C : ℝ} (hC : 0 ≤ C) :
    A * (1 + Real.exp (C * X)) ^ 2 ≤ Real.exp (4 * A + 2 * C * X) := by
  have h1 : 1 ≤ Real.exp (C * X) := Real.one_le_exp (by positivity)
  calc _ ≤ A * (2 * Real.exp (C * X)) ^ 2 := by gcongr; linarith
    _ = (4 * A) * Real.exp (2 * C * X) := by
        rw [mul_pow, ← Real.exp_natCast_mul]; push_cast; ring_nf
    _ ≤ Real.exp (4 * A) * Real.exp (2 * C * X) := by
        gcongr; linarith [Real.add_one_le_exp (4 * A)]
    _ = _ := by rw [← Real.exp_add]

/-- Growth of the Jost function. -/
theorem DecayClass.wJ_bound (hδ : 0 < δ) (h : DecayClass δ V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℂ,
      ‖wJ (cpx V) k - 2 * I * k‖ ≤ Real.exp (C * (1 + max 0 (-k.im)) ^ rho δ) := by
  have hem := h.em hδ
  have hρ := one_lt_rho hδ
  obtain ⟨C, hC, hM⟩ := h.moment_le hδ
  set A := 10 * cst (cpx V) ^ 3
  have hA : 0 ≤ A := by have := (cst_bounds (cpx V)).1; positivity
  refine extend_bound (g := fun k => (1 + max 0 (-k.im)) ^ rho δ)
    ((differentiable_wJ hem.ofReal).continuous.sub (by fun_prop))
    (C := 4 * A + 2 * (C * 2 ^ rho δ)) (by positivity)
    (fun k => Real.one_le_rpow (by linarith [le_max_left 0 (-k.im)]) (by linarith)) fun k hk => ?_
  set X := (1 + max 0 (-k.im)) ^ rho δ
  have hX : 1 ≤ X := Real.one_le_rpow (by linarith [le_max_left 0 (-k.im)]) (by linarith)
  have hs : (1 + sig k) ^ rho δ ≤ 2 ^ rho δ * X := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    have h1 := sig_nonneg k
    gcongr
    unfold sig
    rcases le_total 0 (-k.im) with h2 | h2
    · rw [max_eq_right h2, max_eq_right (by linarith)]; linarith
    · rw [max_eq_left h2, max_eq_left (by linarith)]; norm_num
  have h1 : ∫ t, |V t| * Real.exp (sig k * |t|) ≤ Real.exp (C * 2 ^ rho δ * X) :=
    (hM _ (sig_nonneg k)).trans (Real.exp_le_exp.2 (by rw [mul_assoc]; gcongr))
  refine (norm_wJ_sub_le hem.ofReal hk ((wtail_cpx_le hem (sig_nonneg k)).trans h1)
    ((wtail_refl_le hem (sig_nonneg k)).trans h1)).trans ?_
  refine (poly_le_exp hA (by positivity) (by positivity)).trans (Real.exp_le_exp.2 ?_)
  nlinarith

/-- Growth of `kB(k)`. -/
theorem DecayClass.bJ_bound (hδ : 0 < δ) (h : DecayClass δ V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℂ, ‖bJ (cpx V) k‖ ≤ Real.exp (C * (1 + |k.im|) ^ rho δ) := by
  have hem := h.em hδ
  have hρ := one_lt_rho hδ
  obtain ⟨C, hC, hM⟩ := h.moment_le hδ
  set A := 12 * cst (cpx V) ^ 3
  have hA : 0 ≤ A := by have := (cst_bounds (cpx V)).1; positivity
  refine extend_bound (g := fun k => (1 + |k.im|) ^ rho δ)
    (differentiable_bJ hem.ofReal).continuous
    (C := 4 * A + 2 * (C * 2 ^ rho δ)) (by positivity)
    (fun k => Real.one_le_rpow (by linarith [abs_nonneg k.im]) (by linarith)) fun k hk => ?_
  set X := (1 + |k.im|) ^ rho δ
  have hX : 1 ≤ X := Real.one_le_rpow (by linarith [abs_nonneg k.im]) (by linarith)
  have hs : ∀ s : ℝ, 0 ≤ s → s ≤ 2 * |k.im| → (1 + s) ^ rho δ ≤ 2 ^ rho δ * X := fun s h1 h2 => by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    gcongr
    linarith
  have h1 : ∀ s : ℝ, 0 ≤ s → s ≤ 2 * |k.im| →
      ∫ t, |V t| * Real.exp (s * |t|) ≤ Real.exp (C * 2 ^ rho δ * X) := fun s h1 h2 =>
    (hM _ h1).trans (Real.exp_le_exp.2 (by rw [mul_assoc]; gcongr; exact hs s h1 h2))
  have s1 : sig k ≤ 2 * |k.im| := max_le (by positivity) (by linarith [neg_abs_le k.im])
  have s2 : sig (-k) ≤ 2 * |k.im| :=
    max_le (by positivity) (by rw [neg_im]; linarith [le_abs_self k.im])
  refine (norm_bJ_le hem.ofReal hk ((wtail_cpx_le hem (sig_nonneg _)).trans (h1 _ (sig_nonneg _) s2))
    ((wtail_refl_le hem (sig_nonneg k)).trans (h1 _ (sig_nonneg _) s1))).trans ?_
  rw [← sq]
  refine (poly_le_exp hA (by positivity) (by positivity)).trans (Real.exp_le_exp.2 ?_)
  nlinarith

theorem DecayClass.expGrowth_wJ (hδ : 0 < δ) (h : DecayClass δ V) :
    ExpGrowth (wJ (cpx V)) (rho δ) := by
  obtain ⟨C, hC, hb⟩ := h.wJ_bound hδ
  have hρ := one_lt_rho hδ
  refine ⟨C + 2, by positivity, fun k => ?_⟩
  have h1 : 1 ≤ 1 + ‖k‖ := by linarith [norm_nonneg k]
  have h2 : 1 + ‖k‖ ≤ (1 + ‖k‖) ^ rho δ := Real.self_le_rpow_of_one_le h1 hρ.le
  have h3 : (1 + max 0 (-k.im)) ^ rho δ ≤ (1 + ‖k‖) ^ rho δ := by
    gcongr
    exact max_le (norm_nonneg k) ((neg_le_abs _).trans (abs_im_le_norm k))
  have h4 : ‖wJ (cpx V) k‖ ≤ ‖wJ (cpx V) k - 2 * I * k‖ + 2 * ‖k‖ := by
    have := norm_add_le (wJ (cpx V) k - 2 * I * k) (2 * I * k)
    simpa using this
  have h5 : Real.exp (C * (1 + max 0 (-k.im)) ^ rho δ) ≤ Real.exp (C * (1 + ‖k‖) ^ rho δ) := by
    gcongr
  have h6 : 1 ≤ Real.exp (C * (1 + ‖k‖) ^ rho δ) := Real.one_le_exp (by positivity)
  calc ‖wJ (cpx V) k‖ ≤ (1 + 2 * ‖k‖) * Real.exp (C * (1 + ‖k‖) ^ rho δ) := by
        nlinarith [hb k, norm_nonneg k]
    _ ≤ Real.exp (2 * (1 + ‖k‖) ^ rho δ) * Real.exp (C * (1 + ‖k‖) ^ rho δ) := by
        gcongr
        linarith [Real.add_one_le_exp (2 * (1 + ‖k‖) ^ rho δ)]
    _ = _ := by rw [← Real.exp_add]; ring_nf

end RapidDecay
