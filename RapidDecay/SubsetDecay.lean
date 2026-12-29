module

public import RapidDecay.WeightDecayB
public import RapidDecay.PotentialDecay
public import RapidDecay.InterpNum
public import RapidDecay.Change

/-!
# Potentials of the class `𝒲_δ` with prescribed resonances
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Complex Set Topology Metric
open scoped ComplexConjugate

namespace RapidDecay

variable {η a r σ C A δ : ℝ} {S : ℂ → ℕ}

/-- The weights for the multisets with rectangular growth. -/
theorem exists_weight_decay (hη : 0 < η) (hη4 : η ≤ 1 / 4) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hr : 0 < r)
    (hrη : 4 * r ≤ η) (hσ : 1 < σ) (haσ : a * σ = 1) (hN : RectGrowth S σ)
    (hd : ∀ z, S z ≠ 0 → hgt η a z.re ≤ |z.im|) :
    ∃ (A C : ℝ) (φ : ℕ → ℂ → ℝ), 0 ≤ A ∧ IsWeight η a r σ C A S φ := by
  have hd' : ∀ z, S z ≠ 0 → η ≤ |z.im| := fun z hz => (le_hgt hη.le ha _).trans (hd z hz)
  have hi : ∀ z, S z ≠ 0 → z.im ≠ 0 := fun z hz => abs_pos.1 (hη.trans_le (hd' z hz))
  have fin : ∀ n : ℕ, ∃ G : Finset ℂ, ∀ ζ, ζ ∈ G ↔ ‖ζ‖ ≤ n ∧ S ζ ≠ 0 := fun n =>
    ⟨(hN.disc.finite n).toFinset, fun ζ => by simp⟩
  choose F hF using fin
  have hG : ∀ n, ∀ ζ ∈ F n, ζ.im ≠ 0 := fun n ζ hζ => hi ζ ((hF n ζ).1 hζ).2
  obtain ⟨C0, C00, hC0⟩ := lapl_locW_ge
  obtain ⟨C1, C10, hC1⟩ := sum_near_le hη hN hd' C00
  obtain ⟨A2, C2, A20, C20, h2⟩ := log_le_on_support (a := a) hη hσ.le haσ r
  set m := min 1 (σ - 1) with hm
  have m0 : 0 < m := lt_min one_pos (by linarith)
  set A := max A2 ((2 * C1 + 2 * (C0 / r ^ 2) + 17) / m) with hA
  have A0 : 0 ≤ A := A20.trans (le_max_left _ _)
  have hAm : 2 * C1 + 2 * (C0 / r ^ 2) + 17 ≤ A * m := (div_le_iff₀ m0).1 (le_max_right _ _)
  have r1 : r ≤ 1 := by linarith
  have cP : ContDiff ℝ 2 fun k : ℂ => A * (1 + k.im ^ 2) ^ (σ / 2) :=
    contDiff_const.mul (pow_contDiff σ)
  have cL : ContDiff ℝ 2 fun k : ℂ => -4 * Real.log (1 + ‖k‖ ^ 2) := contDiff_const.mul log_contDiff
  have cO := fun n => locW_contDiff (epsN_pos n) (by positivity : 0 < r ^ 2) 0
  have cN := fun n => nodeW_contDiff (S := S) (hG n) (epsN_pos n)
  have nodes := decayW_node hF hi hr A0 (show 0 ≤ σ by linarith)
  refine ⟨A, C2, decayW S F r σ A, A0, fun n => (cN n).add ((cO n).add (cP.add cL)),
    fun n k => ?_, fun n k => ?_, fun n k hk => ?_, nodes.1, nodes.2⟩
  · have e : lapl (decayW S F r σ A n) k = lapl (nodeW S (F n) (epsN n)) k +
        (lapl (locW (epsN n) (r ^ 2) 0) k + (A * lapl (fun k => (1 + k.im ^ 2) ^ (σ / 2)) k +
          -4 * (4 * ((1 + ‖k‖ ^ 2) ^ 2)⁻¹))) := by
      rw [← lapl_log, ← lapl_const_mul, ← lapl_const_mul, ← lapl_add cP cL,
        ← lapl_add (cO n) (cP.add cL), ← lapl_add (cN n) ((cO n).add (cP.add cL))]
      rfl
    have h3 := lapl_nodeW (S := S) (hG n) (epsN_pos n) hC0 k
    have h4 := hC1 (F n) k
    have h5 := hC1 (F n) (-k)
    rw [neg_im, neg_sq] at h5
    set X := (1 + k.im ^ 2) ^ (σ / 2 - 1) with hX
    have X0 : 0 ≤ X := by positivity
    have h6 : A * (m * X) ≤ A * lapl (fun k => (1 + k.im ^ 2) ^ (σ / 2)) k :=
      mul_le_mul_of_nonneg_left (lapl_pow_ge hσ k) A0
    have x1 : 1 ≤ 1 + k.im ^ 2 := by nlinarith [sq_nonneg k.im]
    have h7 : (1 + k.im ^ 2)⁻¹ ≤ X := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le x1 (by linarith)
    have h8 : k.im ^ 2 ≤ ‖k‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_im_le_norm k) 2
    have h9 : ((1 + ‖k‖ ^ 2) ^ 2)⁻¹ ≤ X := by
      refine le_trans ?_ h7
      refine inv_anti₀ (by positivity) ?_
      nlinarith [sq_nonneg ‖k‖]
    have h10 : -(2 * (C0 / r ^ 2) * X) ≤ lapl (locW (epsN n) (r ^ 2) 0) k := by
      have q0 : 0 ≤ C0 / r ^ 2 := by positivity
      have h := hC0 (epsN n) (r ^ 2) 0 k (epsN_pos n) (by positivity)
      rcases le_or_gt (‖k - 0‖ ^ 2) (r ^ 2) with h' | h'
      · refine le_trans ?_ (h.1 h')
        rw [sub_zero] at h'
        have : 1 / 2 ≤ X := by
          refine le_trans ?_ h7
          rw [one_div]
          exact inv_anti₀ (by positivity) (by nlinarith)
        nlinarith
      · exact le_trans (by rw [neg_nonpos]; positivity) (h.2 h')
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_right hAm X0]
  · have h3 := nodeW_nonpos (S := S) (hG n) (epsN_pos n) k
    have h4 := locW_nonpos (ζ := 0) (k := k) (epsN_pos n) (by positivity : 0 < r ^ 2)
    rw [decayW]; linarith
  · have h3 : nodeW S (F n) (epsN n) k = 0 := Finset.sum_eq_zero fun ζ hζ => by
      have d1 := hd ζ ((hF n ζ).1 hζ).2
      rw [locW_zero (sqr_pos (hG n ζ hζ)) (sqr_le hη hη4 ha ha1 hrη d1 hk),
        locW_zero (sqr_pos (hG n ζ hζ)), add_zero, mul_zero]
      rw [← sqr_neg]
      exact sqr_le hη hη4 ha ha1 hrη (by rwa [neg_re, neg_im, abs_neg, hgt_neg]) hk
    have h4 : r ≤ ‖k‖ := by
      rcases hk with hk | hk
      · linarith [le_hgt hη.le ha k.re, abs_im_le_norm k, hk.1]
      · exact hk.1
    have h5 : locW (epsN n) (r ^ 2) 0 k = 0 := locW_zero (by positivity)
      (by rw [sub_zero]; exact pow_le_pow_left₀ hr.le h4 2)
    have h6 := h2 k hk
    have h7 : A2 * (1 + k.im ^ 2) ^ (σ / 2) ≤ A * (1 + k.im ^ 2) ^ (σ / 2) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    rw [decayW, h3, h5]; linarith

/-! ### Symmetric multisets -/

/-- The symmetric multiset which contains `S`. -/
def symS (S : ℂ → ℕ) (z : ℂ) : ℕ := S z + S (-conj z)

theorem symS_symm (S : ℂ → ℕ) : IsSymmetric (symS S) := fun z => by
  simp only [symS, map_neg, conj_conj, neg_neg]; exact Nat.add_comm _ _

theorem le_symS (S : ℂ → ℕ) : S ≤ symS S := fun _ => Nat.le_add_right _ _

theorem symS_ne {S : ℂ → ℕ} {z : ℂ} (h : symS S z ≠ 0) : S z ≠ 0 ∨ S (-conj z) ≠ 0 := by
  by_contra! h'; exact h (by rw [symS, h'.1, h'.2])

/-- The reflection `z ↦ -z̄`. -/
def reflE : ℂ ≃ ℂ where
  toFun z := -conj z
  invFun z := -conj z
  left_inv z := by simp
  right_inv z := by simp

theorem countIn_refl (S : ℂ → ℕ) (B : Set ℂ) :
    countIn (fun z => S (-conj z)) B = countIn S {z | -conj z ∈ B} := by
  rw [countIn_eq_tsum, countIn_eq_tsum, ← reflE.tsum_eq]
  refine tsum_congr fun z => ?_
  by_cases h : -conj z ∈ B
  · rw [indicator_of_mem (show reflE z ∈ B from h), indicator_of_mem (show z ∈ {z | -conj z ∈ B} from h)]
    simp [reflE]
  · rw [indicator_of_notMem (show reflE z ∉ B from h),
      indicator_of_notMem (show z ∉ {z | -conj z ∈ B} from h)]

theorem RectGrowth.symS (h : RectGrowth S σ) : RectGrowth (symS S) σ := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 0 + max C 0, fun Y hY x => ?_⟩
  have h1 : ∀ x, countIn S {z | |z.re - x| ≤ Y ∧ |z.im| ≤ Y} ≤ ENNReal.ofReal (max C 0 * Y ^ σ) :=
    fun x => (hC Y hY x).trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _))
  have e : countIn (RapidDecay.symS S) {z | |z.re - x| ≤ Y ∧ |z.im| ≤ Y} =
      countIn S {z | |z.re - x| ≤ Y ∧ |z.im| ≤ Y} +
        countIn S {z | |z.re - -x| ≤ Y ∧ |z.im| ≤ Y} := by
    rw [show RapidDecay.symS S = fun z => S z + S (-conj z) from rfl, countIn_add S fun z => S (-conj z),
      countIn_refl]
    congr 2
    ext z
    simp only [mem_ofPred_eq, neg_re, conj_re, neg_im, conj_im, neg_neg]
    rw [show -z.re - x = -(z.re - -x) by ring, abs_neg]
  rw [e, add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add (h1 x) (h1 (-x))

theorem LogDepth.symS (h : LogDepth S a) : LogDepth (symS S) a := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, fun z hz => ?_⟩
  rcases symS_ne hz with h1 | h1
  · exact h z h1
  · simpa using h _ h1

/-- **Theorem 1.4**, sufficiency and the last assertion. -/
theorem subset_decay_continuous' (hδ : 0 < δ) (hS : InLowerHalfPlane S)
    (h1 : LogDepth S (1 / rho δ)) (h2 : RectGrowth S (rho δ)) :
    ∃ V : ℝ → ℝ, Continuous V ∧ DecayClass δ V ∧ PointwiseDecay δ V ∧ NoEigenvalues V ∧
      S ≤ res V := by
  have hρ := one_lt_rho hδ
  have a0 : 0 ≤ 1 / rho δ := by positivity
  have a1 : 1 / rho δ ≤ 1 := (div_le_one (by linarith)).2 hρ.le
  have aσ : 1 / rho δ * rho δ = 1 := by field_simp
  have hS' : InLowerHalfPlane (symS S) := fun z hz => by
    rcases symS_ne hz with h | h
    · exact hS z h
    · simpa using hS _ h
  obtain ⟨c, hc, hd⟩ := h1.symS
  set η := min (c / 2) (1 / 4) with hη
  have η0 : 0 < η := by positivity
  have hd1 : ∀ z, symS S z ≠ 0 → hgt η (1 / rho δ) z.re ≤ |z.im| := fun z hz => by
    refine (hgt_le η0.le a0 a1 z).trans (le_trans ?_ (hd z hz))
    refine mul_le_mul_of_nonneg_right (by linarith [min_le_left (c / 2) (1 / 4)]) ?_
    exact Real.rpow_nonneg (Real.log_nonneg (by linarith [Real.one_le_exp zero_le_one, norm_nonneg z])) _
  obtain ⟨A, C, φ, A0, hφ⟩ := exists_weight_decay η0 (min_le_right _ _) a0 a1
    (show 0 < η / 4 by positivity) (by linarith) hρ aσ h2.symS hd1
  obtain ⟨b, db, sb, b0, ⟨D, E, D0, E0, hb⟩, ho⟩ := hφ.exists_num η0 a0 a1 (by positivity)
    (by linarith) hρ.le aσ A0 (symS_symm S) fun z hz => by
      rw [← abs_of_neg (hS' z hz)]; exact hd1 z hz
  have nb : NumBound b (rho δ) D E := hb
  obtain ⟨V, cV, eV, nV, hU, hne, -, hl⟩ := exists_line_potential db sb
    (nb.strip (by linarith) D0 E0) (by rw [b0]; simp)
  have pV : PointwiseDecay δ V := pointwise_of_lines hδ D0 E0 fun Y T hY hT e x hx => by
    obtain ⟨l1, l2⟩ := nb.line D0 Y hY
    exact hl Y T hY hT (by rw [e]; exact l1) (by rw [e]; exact l2) x hx
  exact ⟨V, cV, pV.decayClass hδ cV, pV, nV, (le_symS S).trans (le_res_of_order eV hU hne hS' ho)⟩

end RapidDecay
