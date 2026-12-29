module

public import RapidDecay.Divide
public import RapidDecay.CountSum
public import Mathlib.Analysis.Complex.PhragmenLindelof

/-!
# The Blaschke condition in a half-plane

The zeros in the upper half-plane of an entire function of exponential type that is bounded on the real
axis satisfy the Blaschke condition.
-/

@[expose] public section

noncomputable section

open Filter Topology Complex Set Asymptotics
open scoped ComplexConjugate

namespace RapidDecay

variable {S : ℂ → ℕ} {f : ℂ → ℂ}

/-- The Phragmén–Lindelöf principle in the upper half-plane with the sharp constant. -/
theorem halfPlane_bound_sharp (hf : Differentiable ℂ f) {A B M : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hg : ∀ k, 0 ≤ k.im → ‖f k‖ ≤ B * Real.exp (A * ‖k‖))
    (hr : ∀ u : ℝ, ‖f u‖ ≤ M) (k : ℂ) (hk : 0 ≤ k.im) : ‖f k‖ ≤ M * Real.exp (A * k.im) := by
  set g : ℂ → ℂ := fun z => f (I * z) * cexp (-A * z)
  have dg : Differentiable ℂ g := (hf.comp (by fun_prop)).mul (by fun_prop)
  have hn : ∀ z : ℂ, ‖g z‖ = ‖f (I * z)‖ * Real.exp (-(A * z.re)) := fun z => by
    simp only [g, norm_mul, Complex.norm_exp]; congr 2; simp
  have h1 : ∀ z : ℂ, 0 ≤ z.re → ‖g z‖ ≤ B * Real.exp (A * ‖z‖) := fun z hz => by
    rw [hn]
    calc _ ≤ B * Real.exp (A * ‖z‖) * 1 := by
          gcongr
          · simpa using hg (I * z) (by simpa using hz)
          · exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hA hz))
      _ = _ := mul_one _
  have key : ‖g (-I * k)‖ ≤ M := by
    refine PhragmenLindelof.right_half_plane_of_bounded_on_real dg.diffContOnCl
      ⟨1, by norm_num, A, ?_⟩ ?_ (fun x => ?_) (by simpa using hk)
    · refine IsBigO.of_bound B ?_
      filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_one]
      exact h1 z (le_of_lt hz)
    · refine isBoundedUnder_of_eventually_le (a := B) ?_
      filter_upwards [eventually_ge_atTop 0] with x hx
      rw [hn]
      have h2 := hg (I * x) (by simpa using hx)
      rw [norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg hx] at h2
      calc _ ≤ B * Real.exp (A * x) * Real.exp (-(A * x)) := by rw [ofReal_re]; gcongr
        _ = B := by rw [mul_assoc, ← Real.exp_add]; simp
    · rw [hn]
      have : I * ((x : ℂ) * I) = ((-x : ℝ) : ℂ) := by push_cast; linear_combination (x : ℂ) * I_sq
      rw [this]
      simpa using hr (-x)
  rw [hn, ← mul_assoc, show I * -I = 1 by simp, one_mul, Real.exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)] at key
  simpa using key

/-- Division by a finite Blaschke product. -/
theorem blaschke_div (hf : Differentiable ℂ f) (h0 : ∀ z, analyticOrderAt f z ≠ ⊤) {A B M : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hg : ∀ k, 0 ≤ k.im → ‖f k‖ ≤ B * Real.exp (A * ‖k‖))
    (hr : ∀ u : ℝ, ‖f u‖ ≤ M) (F : Finset ℂ) {k : ℂ} (hk : 0 ≤ k.im) :
    ‖f k‖ * ∏ z ∈ F, ‖k - conj z‖ ^ (analyticOrderAt f z).toNat ≤
      M * Real.exp (A * k.im) * ∏ z ∈ F, ‖k - z‖ ^ (analyticOrderAt f z).toNat := by
  obtain ⟨g, dg, -, hfg⟩ := exists_divide hf F h0
  set n : ℂ → ℕ := fun z => (analyticOrderAt f z).toNat
  set h : ℂ → ℂ := fun k => (∏ z ∈ F, (k - conj z) ^ n z) * g k
  have dh : Differentiable ℂ h := by
    refine Differentiable.mul ?_ dg
    exact Differentiable.fun_finsetProd fun z _ => by fun_prop
  have hM : ∀ u : ℝ, ‖h u‖ ≤ M := fun u => by
    have h1 : ‖h u‖ = ‖f u‖ := by
      rw [hfg, norm_mul, norm_mul, norm_prod, norm_prod]
      congr 1
      refine Finset.prod_congr rfl fun z _ => ?_
      rw [norm_pow, norm_pow]
      congr 1
      rw [← norm_conj, map_sub, conj_ofReal, conj_conj]
    rw [h1]; exact hr u
  -- growth of the quotient
  have hgr : ∃ B', 0 ≤ B' ∧ ∀ k, 0 ≤ k.im → ‖h k‖ ≤ B' * Real.exp (A * ‖k‖) := by
    set R := ∑ z ∈ F, 3 * ‖z‖ + 1
    obtain ⟨M', hM'⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
      dh.continuous.continuousOn
    refine ⟨|M'| + B * ∏ z ∈ F, 2 ^ n z, by positivity, fun k hk => ?_⟩
    have he : 1 ≤ Real.exp (A * ‖k‖) := Real.one_le_exp (by positivity)
    have hP : (0 : ℝ) ≤ B * ∏ z ∈ F, 2 ^ n z := by positivity
    rcases le_total ‖k‖ R with h1 | h1
    · refine (hM' k (by simpa using h1)).trans ((le_abs_self M').trans ?_)
      nlinarith [abs_nonneg M']
    · have h2 : ∏ z ∈ F, ‖k - conj z‖ ^ n z ≤ (∏ z ∈ F, 2 ^ n z) * ∏ z ∈ F, ‖k - z‖ ^ n z := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun z hz => ?_
        rw [← mul_pow]
        gcongr
        have h3 : 3 * ‖z‖ ≤ ∑ z ∈ F, 3 * ‖z‖ := Finset.single_le_sum (f := fun z : ℂ => 3 * ‖z‖)
          (fun _ _ => by positivity) hz
        have h4 := norm_sub_le k (conj z)
        have h5 := norm_sub_norm_le k z
        rw [norm_conj] at h4
        linarith
      calc ‖h k‖ = (∏ z ∈ F, ‖k - conj z‖ ^ n z) * ‖g k‖ := by simp only [h, norm_mul, norm_prod, norm_pow]
        _ ≤ ((∏ z ∈ F, 2 ^ n z) * ∏ z ∈ F, ‖k - z‖ ^ n z) * ‖g k‖ := by gcongr
        _ = (∏ z ∈ F, 2 ^ n z) * ‖f k‖ := by
          rw [hfg, norm_mul, norm_prod]; simp only [norm_pow]; ring
        _ ≤ (∏ z ∈ F, 2 ^ n z) * (B * Real.exp (A * ‖k‖)) := by gcongr; exact hg k hk
        _ ≤ _ := by nlinarith [mul_nonneg (abs_nonneg M') (Real.exp_pos (A * ‖k‖)).le]
  obtain ⟨B', hB', hgr⟩ := hgr
  have h1 := halfPlane_bound_sharp dh hA hB' hgr hM k hk
  calc _ = ‖h k‖ * ∏ z ∈ F, ‖k - z‖ ^ n z := by
        rw [hfg]; simp only [h, norm_mul, norm_prod, norm_pow]; ring
    _ ≤ _ := by gcongr

theorem exists_ne_zero_imag (hf : Differentiable ℂ f) (h0 : ∀ z, analyticOrderAt f z ≠ ⊤) :
    ∃ y : ℝ, 0 < y ∧ f (y * I) ≠ 0 := by
  by_contra! h
  have h1 : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f z = 0 := by
    have ht : Tendsto (fun y : ℝ => (y : ℂ) * I) (𝓝[>] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun y : ℝ => (y : ℂ) * I) (𝓝 0) (𝓝 (((0 : ℝ) : ℂ) * I)) :=
          (continuous_ofReal.mul continuous_const).tendsto 0
        rw [ofReal_zero, zero_mul] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact mul_ne_zero (ofReal_ne_zero.2 (ne_of_gt hy)) I_ne_zero
    refine ht.frequently (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with y hy using h y hy
  exact h0 0 (analyticOrderAt_eq_top.2
    ((hf.analyticAt 0).frequently_zero_iff_eventually_zero.1 h1))

theorem one_add_sum_le_prod' {ι : Type*} (F : Finset ι) {x : ι → ℝ} (hx : ∀ i ∈ F, 0 ≤ x i) :
    1 + ∑ i ∈ F, x i ≤ ∏ i ∈ F, (1 + x i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a F ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h1 := ih fun i hi => hx i (Finset.mem_insert_of_mem hi)
    have h2 := hx a (Finset.mem_insert_self a F)
    have h3 : 0 ≤ ∑ i ∈ F, x i := Finset.sum_nonneg fun i hi => hx i (Finset.mem_insert_of_mem hi)
    nlinarith

/-- **The Blaschke condition** for the zeros in the upper half-plane. -/
theorem summable_upper_zeros (hf : Differentiable ℂ f) (h0 : ∀ z, analyticOrderAt f z ≠ ⊤) {A B M : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hg : ∀ k, 0 ≤ k.im → ‖f k‖ ≤ B * Real.exp (A * ‖k‖))
    (hr : ∀ u : ℝ, ‖f u‖ ≤ M) (hS : ∀ z, S z ≤ (analyticOrderAt f z).toNat)
    (hS' : ∀ z, S z ≠ 0 → 0 < z.im) (hfin : {z : ℂ | ‖z‖ ≤ 1 ∧ S z ≠ 0}.Finite) :
    Summable fun z : ℂ => (S z : ℝ) * (z.im / ‖z‖ ^ 2) := by
  obtain ⟨y, hy, hfy⟩ := exists_ne_zero_imag hf h0
  have hc : 0 < ‖f (y * I)‖ := norm_pos_iff.2 hfy
  have him : ((y : ℂ) * I).im = y := by simp
  set L := M * Real.exp (A * y) / ‖f (y * I)‖
  have hz1 : ∀ z : ℂ, normSq (y * I - conj z) = normSq (y * I - z) + 4 * y * z.im := fun z => by
    simp [normSq_apply]; ring
  have hterm : ∀ z, 0 ≤ (S z : ℝ) * (4 * y * z.im / normSq (y * I - z)) := fun z => by
    rcases eq_or_ne (S z) 0 with h | h
    · simp [h]
    · have := (hS' z h).le
      have := normSq_nonneg (y * I - z)
      positivity
  have h1 : Summable fun z : ℂ => (S z : ℝ) * (4 * y * z.im / normSq (y * I - z)) := by
    refine summable_of_sum_le (c := L ^ 2) hterm fun F => ?_
    set F' := F.filter fun z => S z ≠ 0
    have h2 := blaschke_div hf h0 hA hB hg hr F'
      (k := y * I) (by rw [him]; exact hy.le)
    rw [him] at h2
    -- points of `F'` are different from `iy` or contribute a zero of `f`
    have hne : ∀ z ∈ F', y * I - z ≠ 0 := fun z hz h3 => by
      have h4 : analyticOrderAt f z ≠ 0 := fun h4 => by
        have := hS z
        rw [h4] at this
        exact (Finset.mem_filter.1 hz).2 (Nat.le_zero.1 this)
      rw [sub_eq_zero.1 h3] at hfy
      exact hfy ((hf.analyticAt z).analyticOrderAt_ne_zero.1 h4)
    have hpos : 0 < ∏ z ∈ F', ‖y * I - z‖ ^ (analyticOrderAt f z).toNat :=
      Finset.prod_pos fun z hz => pow_pos (norm_pos_iff.2 (hne z hz)) _
    have h3 : ∏ z ∈ F', (‖y * I - conj z‖ / ‖y * I - z‖) ^ (analyticOrderAt f z).toNat ≤ L := by
      simp_rw [div_pow, Finset.prod_div_distrib]
      rw [div_le_iff₀ hpos, div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm]
      exact h2
    have h4 : ∀ z ∈ F', 1 + (S z : ℝ) * (4 * y * z.im / normSq (y * I - z)) ≤
        ((‖y * I - conj z‖ / ‖y * I - z‖) ^ (analyticOrderAt f z).toNat) ^ 2 := fun z hz => by
      have h5 : 0 < normSq (y * I - z) := normSq_pos.2 (hne z hz)
      have h6 : 0 ≤ 4 * y * z.im / normSq (y * I - z) := by
        have := (hS' z (Finset.mem_filter.1 hz).2).le; positivity
      have h7 : (‖y * I - conj z‖ / ‖y * I - z‖) ^ 2 = 1 + 4 * y * z.im / normSq (y * I - z) := by
        rw [div_pow, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, hz1]; field_simp
      rw [← pow_mul, mul_comm _ 2, pow_mul, h7]
      calc _ ≤ (1 + 4 * y * z.im / normSq (y * I - z)) ^ S z := one_add_mul_le_pow (by linarith) _
        _ ≤ _ := pow_le_pow_right₀ (by linarith) (hS z)
    calc _ = ∑ z ∈ F', (S z : ℝ) * (4 * y * z.im / normSq (y * I - z)) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun z _ => ?_
          split_ifs with h
          · rfl
          · rw [not_not.1 h]; simp
      _ ≤ ∏ z ∈ F', (1 + (S z : ℝ) * (4 * y * z.im / normSq (y * I - z))) :=
          (le_add_of_nonneg_left zero_le_one).trans
            (one_add_sum_le_prod' F' fun z _ => hterm z)
      _ ≤ ∏ z ∈ F', ((‖y * I - conj z‖ / ‖y * I - z‖) ^ (analyticOrderAt f z).toNat) ^ 2 :=
          Finset.prod_le_prod₀ (fun z _ => by linarith [hterm z]) h4
      _ ≤ L ^ 2 := by
          rw [Finset.prod_pow]
          gcongr
  refine Summable.of_norm_bounded_eventually (h1.mul_left ((y + 1) ^ 2 / (4 * y))) ?_
  refine eventually_cofinite.2 (hfin.subset fun z hz => ?_)
  rw [mem_ofPred_eq, not_le] at hz
  have hSz : S z ≠ 0 := fun h => by simp [h] at hz
  refine ⟨?_, hSz⟩
  by_contra! h2
  have hz0 := hS' z hSz
  refine absurd hz (not_lt.2 ?_)
  rw [Real.norm_of_nonneg (by positivity), mul_left_comm]
  gcongr
  rcases eq_or_ne ((y : ℂ) * I - z) 0 with h3 | h3
  · exfalso
    have h4 : analyticOrderAt f z ≠ 0 := fun h4 => by
      have := hS z
      rw [h4] at this
      exact hSz (Nat.le_zero.1 this)
    rw [sub_eq_zero.1 h3] at hfy
    exact hfy ((hf.analyticAt z).analyticOrderAt_ne_zero.1 h4)
  have h5 : 0 < normSq (y * I - z) := normSq_pos.2 h3
  have h6 : normSq (y * I - z) ≤ (y + 1) ^ 2 * ‖z‖ ^ 2 := by
    rw [normSq_eq_norm_sq, ← mul_pow]
    gcongr
    have h7 := norm_sub_le ((y : ℂ) * I) z
    rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg hy.le] at h7
    nlinarith
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  calc _ = 4 * y * z.im * normSq (y * I - z) := by ring
    _ ≤ 4 * y * z.im * ((y + 1) ^ 2 * ‖z‖ ^ 2) := by gcongr
    _ = _ := by ring

end RapidDecay
