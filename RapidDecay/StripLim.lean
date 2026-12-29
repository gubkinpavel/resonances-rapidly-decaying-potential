module

public import RapidDecay.RowRes

/-!
# The lower limit of `|Im z| / (log |z|)^{1/ρ}` over the zeros
-/

@[expose] public section

noncomputable section

open Filter Complex Set Topology

namespace RapidDecay

variable {δ B : ℝ} {g : ℂ → ℂ} {N : ℕ} {Z : Set ℂ}

/-- The quantity in the lower limit. -/
def ratS (δ : ℝ) (z : ℂ) : ℝ := |z.im| / Real.log ‖z‖ ^ (1 / rho δ)

/-- Upper bound of the lower limit. -/
theorem liminf_le_rows (hδ : 0 < δ) (dg : Differentiable ℂ g) (B0 : 0 ≤ B)
    (hg : ∀ k, Complex.sin k = k * g k) (hB : ∀ k, ‖g k‖ * (1 + ‖k‖) ≤ B * Real.exp |k.im|)
    (hN : 0 < N) (hZ : ∀ z, Urow δ g N z = 0 → z.im < 0 → z ∈ Z) :
    liminf (fun z => ((ratS δ z : ℝ) : EReal)) (Bornology.cobounded ℂ ⊓ 𝓟 Z) ≤
      (((N / dd δ) ^ (1 / rho δ) : ℝ) : EReal) := by
  have hρ := one_lt_rho hδ
  have hd := dd_pos hδ
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  refine EReal.le_of_forall_lt_iff_le.1 fun c hc => ?_
  have hc : (N / dd δ) ^ (1 / rho δ) < c := by exact_mod_cast hc
  have c0 : 0 < c := lt_of_le_of_lt (by positivity) hc
  have h1 : N < c ^ rho δ * dd δ := by
    rw [← div_lt_iff₀ hd]
    have := Real.rpow_lt_rpow (by positivity) hc (by linarith : 0 < rho δ)
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one] at this
  have cρ : 0 < c ^ rho δ := by positivity
  obtain ⟨ε, e0, e1, e2⟩ : ∃ ε : ℝ, 0 < ε ∧ 4 * ε ≤ dd δ ∧ N < c ^ rho δ * (dd δ - 2 * ε) := by
    refine ⟨min (dd δ / 4) ((c ^ rho δ * dd δ - N) / (4 * c ^ rho δ)),
      lt_min (by positivity) (div_pos (by linarith) (by positivity)), ?_, ?_⟩
    · linarith [min_le_left (dd δ / 4) ((c ^ rho δ * dd δ - N) / (4 * c ^ rho δ))]
    · have h2 := min_le_right (dd δ / 4) ((c ^ rho δ * dd δ - N) / (4 * c ^ rho δ))
      rw [le_div_iff₀ (by positivity)] at h2
      nlinarith
  set a := c ^ rho δ * (dd δ - 2 * ε) / N with ha
  have a1 : 1 < a := by rwa [ha, one_lt_div N0]
  set θ := ((1 + a) / 2) ^ (1 / rho δ)
  have θ1 : 1 < θ := Real.one_lt_rpow (by linarith) (by positivity)
  have θρ : θ ^ rho δ = (1 + a) / 2 := by
    rw [← Real.rpow_mul (by linarith), one_div_mul_cancel (by linarith), Real.rpow_one]
  obtain ⟨z, hz⟩ := Filter.skolem.1 (row_zero hδ dg B0 hg hB hN e0 e1)
  have tt : Tendsto (fun j => nj j ^ (1 + δ)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_nj
  have tH : Tendsto (fun j => nj j ^ δ) atTop atTop := (tendsto_rpow_atTop hδ).comp tendsto_nj
  have tz : Tendsto z atTop (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    have h2 : Tendsto (fun j => (dd δ - 2 * ε) / N / 4 * nj j ^ (1 + δ)) atTop atTop :=
      tt.const_mul_atTop (div_pos (div_pos (by linarith) N0) (by norm_num))
    refine tendsto_atTop_mono' _ (hz.mono fun j hj => ?_) h2
    refine le_trans ?_ hj.2.2.2
    have := Real.add_one_le_exp ((dd δ - 2 * ε) * nj j ^ (1 + δ) / N)
    calc _ = (dd δ - 2 * ε) * nj j ^ (1 + δ) / N / 4 := by ring
      _ ≤ _ := by gcongr; linarith
  have tz' : Tendsto z atTop (Bornology.cobounded ℂ ⊓ 𝓟 Z) :=
    tendsto_inf.2 ⟨tz, tendsto_principal.2 (hz.mono fun j hj => hZ _ hj.1 hj.2.1)⟩
  refine liminf_le_of_frequently_le' (tz'.frequently (Eventually.frequently ?_))
  filter_upwards [hz, tH.eventually_ge_atTop (1 / 4 / (θ - 1)),
    tt.eventually_ge_atTop (c ^ rho δ * Real.log 4 / ((a - 1) / 2))] with j hj b1 b2
  obtain ⟨-, -, z1, z2⟩ := hj
  have n1 := one_le_nj j
  set t := nj j ^ (1 + δ)
  set H := nj j ^ δ
  have H0 : 0 < H := by positivity
  have eH : H ^ rho δ = t := by
    simp only [H, t]
    rw [← Real.rpow_mul (by linarith)]; congr 1; unfold rho; field_simp; ring
  rw [div_le_iff₀ (by linarith)] at b1 b2
  have L1 : (dd δ - 2 * ε) * t / N - Real.log 4 ≤ Real.log ‖z j‖ := by
    have := Real.log_le_log (by positivity) z2
    rwa [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at this
  have L2 : (θ * H) ^ rho δ ≤ c ^ rho δ * Real.log ‖z j‖ := by
    rw [Real.mul_rpow (by linarith) H0.le, θρ, eH]
    calc (1 + a) / 2 * t ≤ a * t - c ^ rho δ * Real.log 4 := by linarith
      _ = c ^ rho δ * ((dd δ - 2 * ε) * t / N - Real.log 4) := by rw [ha]; ring
      _ ≤ _ := by gcongr
  have L0 : 0 < Real.log ‖z j‖ := by
    have : 0 < (θ * H) ^ rho δ := by positivity
    exact pos_of_mul_pos_right (this.trans_le L2) cρ.le
  have L3 : θ * H ≤ c * Real.log ‖z j‖ ^ (1 / rho δ) := by
    have h3 := Real.rpow_le_rpow (by positivity) L2 (by positivity : 0 ≤ 1 / rho δ)
    rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel (by linarith), Real.rpow_one,
      Real.mul_rpow cρ.le L0.le, ← Real.rpow_mul c0.le, mul_one_div_cancel (by linarith),
      Real.rpow_one] at h3
  have : ratS δ (z j) ≤ c := by
    rw [ratS, div_le_iff₀ (by positivity)]
    linarith
  exact_mod_cast this

/-- Lower bound of the lower limit. -/
theorem le_liminf_rows (hδ : 0 < δ) (B0 : 0 ≤ B)
    (hB : ∀ k, ‖g k‖ * (1 + ‖k‖) ≤ B * Real.exp |k.im|)
    (hZ : ∀ z ∈ Z, Urow δ g N z = 0) :
    (((N / dd δ) ^ (1 / rho δ) : ℝ) : EReal) ≤
      liminf (fun z => ((ratS δ z : ℝ) : EReal)) (Bornology.cobounded ℂ ⊓ 𝓟 Z) := by
  have hρ := one_lt_rho hδ
  have hd := dd_pos hδ
  have hpi := Real.pi_pos
  refine EReal.ge_of_forall_gt_iff_ge.1 fun c hc => ?_
  have hc : c < (N / dd δ) ^ (1 / rho δ) := by exact_mod_cast hc
  have big : ∀ R : ℝ, ∀ᶠ z in Bornology.cobounded ℂ ⊓ 𝓟 Z, R ≤ ‖z‖ := fun R =>
    (tendsto_norm_cobounded_atTop.eventually_ge_atTop R).filter_mono inf_le_left
  refine le_liminf_of_le (by isBoundedDefault) ?_
  rcases le_or_gt c 0 with c0 | c0
  · filter_upwards [big 1] with z hz
    have := Real.log_nonneg hz
    have : 0 ≤ ratS δ z := by unfold ratS; positivity
    exact_mod_cast c0.trans this
  have h1 : c ^ rho δ * dd δ < N := by
    rw [← lt_div_iff₀ hd]
    have := Real.rpow_lt_rpow c0.le hc (by linarith : 0 < rho δ)
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one] at this
  set C₀ := Real.log (10 * (B + 1) ^ N)
  set C₁ := ((N : ℝ) + 2 * Real.pi) * c
  have C1 : 0 < C₁ := by positivity
  have ev : ∀ᶠ L : ℝ in atTop, C₀ + C₁ * L ^ (1 / rho δ) < (N - c ^ rho δ * dd δ) * L := by
    set η := N - c ^ rho δ * dd δ with hη
    have η0 : 0 < η := by linarith
    have p : 0 < 1 - 1 / rho δ := by
      rw [sub_pos, div_lt_one (by linarith)]; exact hρ
    filter_upwards [(tendsto_rpow_atTop p).eventually_ge_atTop (2 * C₁ / η),
      eventually_gt_atTop (2 * C₀ / η), eventually_gt_atTop 0] with L a b L0
    rw [div_le_iff₀ η0] at a
    rw [div_lt_iff₀ η0] at b
    have e : L = L ^ (1 - 1 / rho δ) * L ^ (1 / rho δ) := by
      rw [← Real.rpow_add L0]; simp
    have : 2 * C₁ * L ^ (1 / rho δ) ≤ η * L := by
      calc _ ≤ L ^ (1 - 1 / rho δ) * η * L ^ (1 / rho δ) := by gcongr
        _ = η * L := by nth_rw 3 [e]; ring
    linarith
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 ev
  filter_upwards [big (max 2 (Real.exp L₀)), mem_inf_of_right (mem_principal_self Z)] with z hz hzZ
  have z2 : 2 ≤ ‖z‖ := (le_max_left _ _).trans hz
  have z0 : 0 < ‖z‖ := by linarith
  set L := Real.log ‖z‖
  have Lb : L₀ ≤ L := (Real.le_log_iff_exp_le z0).2 ((le_max_right _ _).trans hz)
  have L0 : 0 < L := Real.log_pos (by linarith)
  have hL := hL₀ L Lb
  set y := |z.im|
  have y0 : 0 ≤ y := abs_nonneg _
  have key : ‖z‖ ^ N ≤ 10 * (B + 1) ^ N * Real.exp (N * y + (dd δ * y ^ rho δ + 2 * Real.pi * y)) := by
    have hU := hZ z hzZ
    have q : 1 / 2 ≤ ‖g z ^ N * Ps δ z‖ := by
      set q := ‖g z ^ N * Ps δ z‖
      have e : 4 * z ^ 2 = -((1 + 4 * z ^ 2) * (g z ^ N * Ps δ z) ^ 2) := by
        unfold Urow at hU; linear_combination hU
      have e2 := congrArg norm e
      rw [norm_neg, norm_mul, norm_mul, norm_pow, norm_pow (g z ^ N * Ps δ z), norm_ofNat] at e2
      have e3 : ‖1 + 4 * z ^ 2‖ ≤ 1 + 4 * ‖z‖ ^ 2 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_one, norm_mul, norm_pow, norm_ofNat]
      by_contra hq
      have hq : q < 1 / 2 := not_le.1 hq
      have q0 : 0 ≤ q := norm_nonneg _
      have q2 : q ^ 2 ≤ 1 / 4 := by nlinarith
      have : 4 * ‖z‖ ^ 2 ≤ (1 + 4 * ‖z‖ ^ 2) * (1 / 4) :=
        e2.trans_le (mul_le_mul e3 q2 (sq_nonneg _) (by positivity))
      nlinarith
    have g1 : ‖g z‖ * ‖z‖ ≤ (B + 1) * Real.exp y := by
      calc _ ≤ ‖g z‖ * (1 + ‖z‖) := by gcongr; linarith
        _ ≤ B * Real.exp y := hB z
        _ ≤ _ := by gcongr; linarith
    have g2 := pow_le_pow_left₀ (by positivity) g1 N
    rw [mul_pow, mul_pow, ← Real.exp_natCast_mul] at g2
    have g3 := norm_Ps_le hδ z
    rw [norm_mul, norm_pow] at q
    calc ‖z‖ ^ N ≤ 2 * (‖g z‖ ^ N * ‖Ps δ z‖) * ‖z‖ ^ N := le_mul_of_one_le_left (by positivity)
          (by linarith)
      _ = 2 * (‖g z‖ ^ N * ‖z‖ ^ N) * ‖Ps δ z‖ := by ring
      _ ≤ 2 * ((B + 1) ^ N * Real.exp (N * y)) *
            (5 * Real.exp (dd δ * y ^ rho δ + 2 * Real.pi * y)) := by gcongr
      _ = _ := by rw [Real.exp_add (N * y)]; ring
  have key2 : N * L ≤ C₀ + (N * y + (dd δ * y ^ rho δ + 2 * Real.pi * y)) := by
    have := Real.log_le_log (by positivity) key
    rwa [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_pow] at this
  have : c ≤ ratS δ z := by
    rw [ratS, le_div_iff₀ (by positivity)]
    by_contra hn
    have hn : y < c * L ^ (1 / rho δ) := not_le.1 hn
    have h3 : y ^ rho δ ≤ c ^ rho δ * L := by
      have := Real.rpow_le_rpow y0 hn.le (by linarith : 0 ≤ rho δ)
      rwa [Real.mul_rpow c0.le (by positivity), ← Real.rpow_mul L0.le,
        one_div_mul_cancel (by linarith), Real.rpow_one] at this
    have h4 : ((N : ℝ) + 2 * Real.pi) * y ≤ C₁ * L ^ (1 / rho δ) := by
      calc _ ≤ ((N : ℝ) + 2 * Real.pi) * (c * L ^ (1 / rho δ)) := by gcongr
        _ = _ := by simp only [C₁]; ring
    have h5 : dd δ * y ^ rho δ ≤ dd δ * (c ^ rho δ * L) := by gcongr
    linarith
  exact_mod_cast this

end RapidDecay
