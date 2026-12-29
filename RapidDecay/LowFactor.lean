module

public import RapidDecay.HadamardFactor
public import RapidDecay.OrderBounds
public import RapidDecay.RigidQuotient
public import RapidDecay.Necessity

/-!
# Factorization of the Jost function by its resonances

If the Jost function has finite order, then `w = p e^P Π`, where `Π` is the canonical product over the
zeros in the open lower half-plane, `p` is a polynomial with zeros at the origin and at the points `iκ`,
and `P` is a polynomial. Since `w(k) = 2ik + O(1)` in the upper half-plane, the degree of `P` is at most
one unless this is forced by the growth of `Π`.
-/

@[expose] public section

noncomputable section

open Filter Topology Complex Set

namespace RapidDecay

variable {S : ℂ → ℕ} {V : ℝ → ℝ} {p : ℕ}

theorem genProd_one_order (h : GenSum 1 p S) (h0 : S 0 = 0) (z : ℂ) :
    analyticOrderAt (genProd 1 p S) z = S z := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [h0, (h.differentiable.analyticAt 0).analyticOrderAt_eq_zero.2 (by
      rw [genProd_zero one_ne_zero]; exact one_ne_zero), Nat.cast_zero]
  · rw [h.order one_ne_zero z {z} (by simp [hz]) (fun y _ hy => by
      have hy0 : y ≠ 0 := by rintro rfl; simp at hy
      rw [pow_one, div_eq_one_iff_eq hy0] at hy
      simp [hy]), Finset.sum_singleton]

/-- Two entire functions of finite order with the same zeros differ by a factor `e^P`. -/
theorem exp_poly_of_orders {f G : ℂ → ℂ} (hf : Differentiable ℂ f) (dG : Differentiable ℂ G)
    (h0 : ∀ z, analyticOrderAt G z ≠ ⊤) (he : ∀ z, analyticOrderAt f z = analyticOrderAt G z)
    {b : ℝ} (hb : 0 ≤ b) (gf : ExpGrowth f b) (gG : ExpGrowth G b) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ ⌊b⌋₊ ∧ ∀ k, f k = G k * cexp (P.eval k) := by
  obtain ⟨g, dg, hg0, hfg⟩ := exists_quotient hf dG h0 he
  obtain ⟨φ, dφ, hφ⟩ := exists_entire_log dg hg0
  obtain ⟨C₁, hC₁, h1⟩ := gf
  obtain ⟨C₂, hC₂, h2⟩ := gG
  obtain ⟨P, hP, hPφ⟩ := log_quotient_poly_rpow hf dG dφ h0 (fun k => by rw [hfg, hφ]) hb
    (C := C₁ + C₂) (by positivity) (fun k => (h1 k).trans (Real.exp_le_exp.2 (by
      gcongr; linarith))) fun k => (h2 k).trans (Real.exp_le_exp.2 (by gcongr; linarith))
  exact ⟨P, hP, fun k => by rw [hfg, hφ, hPφ]⟩

theorem ExpGrowth.mul {f g : ℂ → ℂ} {b : ℝ} (hf : ExpGrowth f b) (hg : ExpGrowth g b) :
    ExpGrowth (fun k => f k * g k) b := by
  obtain ⟨C₁, hC₁, h1⟩ := hf
  obtain ⟨C₂, hC₂, h2⟩ := hg
  refine ⟨C₁ + C₂, by positivity, fun k => ?_⟩
  rw [norm_mul, add_mul, Real.exp_add]
  exact mul_le_mul (h1 k) (h2 k) (norm_nonneg _) (Real.exp_pos _).le

theorem expGrowth_msProd (A : Multiset ℂ) : ExpGrowth (msProd A) 1 := by
  obtain ⟨C, hC, h⟩ := norm_msProd_le A
  exact ⟨C, hC, fun k => by rw [Real.rpow_one]; exact h k⟩

/-- `w = p e^P Π`. -/
theorem low_factor (hV : EM V) (oV : entireOrder (jostFunction V) < ⊤)
    (hs : GenSum 1 p (resLow V)) {b : ℝ} (hb : ExpGrowth (genProd 1 p (resLow V)) b) :
    ∃ (A : Multiset ℂ) (P : Polynomial ℂ), (∀ a ∈ A, a.re = 0 ∧ 0 ≤ a.im) ∧
      ∀ k, wJ (cpx V) k = msProd A k * cexp (P.eval k) * genProd 1 p (resLow V) k := by
  have dw : Differentiable ℂ (wJ (cpx V)) := differentiable_wJ hV.ofReal
  rw [jostFunction_eq hV] at oV
  obtain ⟨N, C, hC, hN⟩ := expGrowth_nat dw.continuous oV
  have gw : ExpGrowth (wJ (cpx V)) N := ⟨C, hC, fun k => by rw [Real.rpow_natCast]; exact hN k⟩
  obtain ⟨K, hK, -, hres⟩ := res_upper' hV
  set A : Multiset ℂ := Multiset.replicate (ordZero V) 0 + K.val.map fun κ : ℝ => (κ : ℂ) * I
  have h00 : resLow V 0 = 0 := Nat.le_zero.1 ((resLow_le V 0).trans (res_zero V).le)
  have hcount : ∀ z : ℂ, z ≠ 0 → A.count z = if z.re = 0 ∧ z.im ∈ K then 1 else 0 := fun z hz => by
    have hn : (K.val.map fun κ : ℝ => (κ : ℂ) * I).Nodup := K.nodup.map fun x y hxy => by
      simpa using hxy
    rw [Multiset.count_add, Multiset.count_replicate, ite_eq_right hz.symm, zero_add,
      Multiset.count_eq_of_nodup hn]
    refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
    rw [Multiset.mem_map]
    constructor
    · rintro ⟨κ, hκ, rfl⟩; simpa using hκ
    · rintro ⟨h1, h2⟩; exact ⟨z.im, h2, Complex.ext (by simp [h1]) (by simp)⟩
  set G : ℂ → ℂ := fun k => msProd A k * genProd 1 p (resLow V) k
  have dG : Differentiable ℂ G := (differentiable_msProd A).mul hs.differentiable
  have hG : ∀ z, analyticOrderAt G z = (A.count z + resLow V z : ℕ) := fun z => by
    have e : G = msProd A * genProd 1 p (resLow V) := rfl
    rw [e, analyticOrderAt_mul ((differentiable_msProd A).analyticAt z)
      (hs.differentiable.analyticAt z), msProd_order, genProd_one_order hs h00, Nat.cast_add]
  have he : ∀ z, analyticOrderAt (wJ (cpx V)) z = analyticOrderAt G z := fun z => by
    rw [hG, ← ENat.natCast_toNat (analyticOrderAt_wJ_ne_top hV z)]
    congr 1
    rcases eq_or_ne z 0 with rfl | hz
    · have h1 : (K.val.map fun κ : ℝ => (κ : ℂ) * I).count 0 = 0 := by
        refine Multiset.count_eq_zero.2 fun h2 => ?_
        obtain ⟨κ, hκ, h3⟩ := Multiset.mem_map.1 h2
        have h4 : κ = 0 := by simpa using h3
        exact (hK κ hκ).ne' h4
      rw [Multiset.count_add, Multiset.count_replicate_self, h1, h00, ordZero, jostFunction_eq hV,
        add_zero, add_zero]
    · rw [← res_eq hV hz, hres, hcount z hz, addEigen, add_comm]
  set B := max (N : ℝ) (max b 1)
  obtain ⟨P, -, hP⟩ := exp_poly_of_orders dw dG (fun z => by rw [hG]; exact ENat.natCast_ne_top _)
    he (b := B) (by positivity) (gw.mono (le_max_left _ _))
    (((expGrowth_msProd A).mono ((le_max_right _ _).trans (le_max_right _ _))).mul
      (hb.mono ((le_max_left _ _).trans (le_max_right _ _))))
  refine ⟨A, P, fun a ha => ?_, fun k => by rw [hP]; ring⟩
  rcases Multiset.mem_add.1 ha with h1 | h1
  · rw [Multiset.eq_of_mem_replicate h1]; simp
  · obtain ⟨κ, hκ, rfl⟩ := Multiset.mem_map.1 h1
    simpa using (hK κ hκ).le

/-- A polynomial whose real part is bounded from below by `-C(1+|k|)^a` in the upper half-plane. -/
theorem natDegree_le_of_re_lower {P : Polynomial ℂ} {C R a : ℝ} (hC : 0 ≤ C)
    (h : ∀ k : ℂ, 0 ≤ k.im → R ≤ ‖k‖ → -(C * (1 + ‖k‖) ^ a) ≤ (P.eval k).re) (ha : 0 ≤ a) :
    P.natDegree ≤ max 1 ⌊a⌋₊ := by
  by_contra! hD
  set D := P.natDegree
  have hD1 : 2 ≤ D := (le_max_left _ _).trans_lt hD
  have hDa : a < D := by
    have := (le_max_right 1 ⌊a⌋₊).trans_lt hD
    exact (Nat.floor_lt ha).1 this
  have hc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 fun h0 => by
    simp [D, h0] at hD1
  set c := P.leadingCoeff
  set θ : ℝ := (Real.pi - arg c) / D
  have hD0 : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith [arg_le_pi c]) hD0.le
  have hθ1 : θ ≤ Real.pi := by
    rw [div_le_iff₀ hD0]
    have : (2 : ℝ) ≤ D := by exact_mod_cast hD1
    nlinarith [neg_pi_lt_arg c, Real.pi_pos]
  set u : ℂ := cexp (θ * I)
  have hu : ‖u‖ = 1 := norm_exp_ofReal_mul_I θ
  have hu1 : 0 ≤ u.im := by
    rw [show u.im = Real.sin θ from exp_ofReal_mul_I_im θ]
    exact Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθ1
  have hcu : c * u ^ D = -(‖c‖ : ℂ) := by
    rw [← norm_mul_exp_arg_mul_I c, ← Complex.exp_natCast_mul, mul_assoc, ← Complex.exp_add]
    have e : (arg c : ℂ) * I + D * (θ * I) = Real.pi * I := by
      have : (D : ℂ) * (θ : ℂ) = Real.pi - arg c := by
        have h1 : (D : ℝ) * θ = Real.pi - arg c := mul_div_cancel₀ _ hD0.ne'
        exact_mod_cast h1
      linear_combination I * this
    rw [e, Complex.exp_pi_mul_I, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, norm_norm]
    ring
  -- along the ray the polynomial is asymptotic to `-|c| r^D`
  have ht : Tendsto (fun r : ℝ => ((r : ℂ) ^ D)⁻¹ * P.eval (r * u)) atTop (𝓝 (-(‖c‖ : ℂ))) := by
    have h1 : ∀ i ∈ Finset.range (D + 1), Tendsto (fun r : ℝ => ((r : ℂ) ^ D)⁻¹ *
        (P.coeff i * (r * u) ^ i)) atTop (𝓝 (if i = D then -(‖c‖ : ℂ) else 0)) := fun i hi => by
      split_ifs with h2
      · subst h2
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with r hr
        have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
        rw [← hcu, mul_pow]
        change c * u ^ D = _
        have : P.coeff D = c := rfl
        rw [this]; field_simp
      · have h3 : i < D := lt_of_le_of_ne (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) h2
        have h4 : Tendsto (fun r : ℝ => (((r ^ (D - i))⁻¹ : ℝ) : ℂ) * (P.coeff i * u ^ i)) atTop
            (𝓝 (((0 : ℝ) : ℂ) * (P.coeff i * u ^ i))) :=
          ((continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp
            (tendsto_pow_atTop (by omega : D - i ≠ 0)))).mul_const _
        rw [ofReal_zero, zero_mul] at h4
        refine h4.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with r hr
        have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
        have h5 : (r : ℂ) ^ D = r ^ (D - i) * r ^ i := by rw [← pow_add]; congr 1; omega
        rw [h5, mul_pow]; push_cast; field_simp
    have h2 := tendsto_finsetSum _ h1
    rw [Finset.sum_ite_eq' , ite_eq_left (Finset.self_mem_range_succ D)] at h2
    refine h2.congr fun r => ?_
    rw [← Finset.mul_sum, Polynomial.eval_eq_sum_range]
  have h1 := (continuous_re.tendsto _).comp ht
  have h2 : Tendsto (fun r : ℝ => -(C * 2 ^ a * r ^ (a - D))) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (show 0 < (D : ℝ) - a by linarith)).const_mul (C * 2 ^ a)).neg
    simpa [neg_sub] using this
  have h3 := le_of_tendsto_of_tendsto h2 h1 (by
    filter_upwards [eventually_ge_atTop (max 1 R)] with r hr
    have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
    have hr0 : 0 < r := by linarith
    have hn : ‖(r : ℂ) * u‖ = r := by rw [norm_mul, hu, mul_one, norm_real, Real.norm_of_nonneg hr0.le]
    have h4 := h (r * u) (by rw [im_ofReal_mul]; positivity)
      (by rw [hn]; exact (le_max_right _ _).trans hr)
    rw [hn] at h4
    have e : ((r : ℂ) ^ D)⁻¹ * P.eval (r * u) = ((r ^ D)⁻¹ : ℝ) * P.eval (r * u) := by push_cast; rfl
    simp only [Function.comp_apply]
    rw [e, re_ofReal_mul, Real.rpow_sub hr0, Real.rpow_natCast]
    have h5 : (1 + r) ^ a ≤ 2 ^ a * r ^ a := by
      rw [← Real.mul_rpow zero_le_two hr0.le]; gcongr; linarith
    calc -(C * 2 ^ a * (r ^ a / r ^ D)) = (r ^ D)⁻¹ * -(C * (2 ^ a * r ^ a)) := by ring
      _ ≤ (r ^ D)⁻¹ * -(C * (1 + r) ^ a) := by gcongr
      _ ≤ _ := by gcongr)
  have h4 : 0 < ‖c‖ := norm_pos_iff.2 hc
  simp only [neg_re, ofReal_re] at h3
  linarith

/-- The degree of `P` in the factorization of the Jost function. -/
theorem low_factor_degree (hV : EM V) {A : Multiset ℂ} {P : Polynomial ℂ} {a : ℝ}
    (hb : ExpGrowth (genProd 1 p (resLow V)) a)
    (hw : ∀ k, wJ (cpx V) k = msProd A k * cexp (P.eval k) * genProd 1 p (resLow V) k) :
    P.natDegree ≤ max 1 ⌊a⌋₊ := by
  have h1 : ∀ b : ℝ, max 1 a ≤ b → P.natDegree ≤ max 1 ⌊b⌋₊ := fun b hb1 => by
    obtain ⟨C₁, hC₁, h1⟩ := (expGrowth_msProd A).mono ((le_max_left _ _).trans hb1)
    obtain ⟨C₂, hC₂, h2⟩ := hb.mono ((le_max_right _ _).trans hb1)
    obtain ⟨C₃, h3⟩ := wJ_asym hV.ofReal
    refine natDegree_le_of_re_lower (C := C₁ + C₂) (R := 1 + C₃) (by positivity) (fun k hk hR => ?_)
      (by linarith [(le_max_left _ _).trans hb1])
    have h4 : 1 ≤ ‖wJ (cpx V) k‖ := by
      have h5 := norm_sub_norm_le (2 * I * k) (2 * I * k - wJ (cpx V) k)
      rw [sub_sub_cancel, norm_sub_rev, norm_mul, norm_mul, norm_I, norm_ofNat] at h5
      linarith [h3 k hk, norm_nonneg k, (norm_nonneg _).trans (h3 k hk)]
    have h6 : ‖wJ (cpx V) k‖ ≤ Real.exp ((C₁ + C₂) * (1 + ‖k‖) ^ b + (P.eval k).re) := by
      rw [hw, norm_mul, norm_mul, Complex.norm_exp, add_mul, Real.exp_add, Real.exp_add,
        mul_right_comm]
      gcongr
      · exact h1 k
      · exact h2 k
    have h7 := h4.trans h6
    rw [Real.one_le_exp_iff] at h7
    linarith
  rcases le_total 1 a with h2 | h2
  · exact h1 a (max_le h2 le_rfl)
  · have := h1 1 (max_le le_rfl h2)
    rw [Nat.floor_one, max_self] at this
    exact this.trans (le_max_left _ _)

end RapidDecay
