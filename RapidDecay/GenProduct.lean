module

public import RapidDecay.PrimaryFactor
public import Mathlib

/-!
# Canonical products of genus `p`

`genProd d p S k = ∏ E_p((k/z)^d)^{S z}` for a multiplicity function `S` with
`∑ S(z) |z|^{-d(p+1)} < ∞`. The case `d = 1` is the usual canonical product, the case `d = 2` is the
product in (8.1).
-/

@[expose] public section

noncomputable section

open Filter Topology Complex Set

namespace RapidDecay

variable {d p : ℕ} {S : ℂ → ℕ}

/-- One factor of the canonical product. -/
def genFac (d p : ℕ) (S : ℂ → ℕ) (z k : ℂ) : ℂ := primE p ((k / z) ^ d) ^ S z

/-- The canonical product. -/
def genProd (d p : ℕ) (S : ℂ → ℕ) (k : ℂ) : ℂ := ∏' z, genFac d p S z k

/-- `∑ S(z) |z|^{-d(p+1)} < ∞`. -/
def GenSum (d p : ℕ) (S : ℂ → ℕ) : Prop :=
  Summable fun z : ℂ => (S z : ℝ) * (‖z‖ ^ (d * (p + 1)))⁻¹

theorem differentiable_genFac (d p : ℕ) (S : ℂ → ℕ) (z : ℂ) : Differentiable ℂ (genFac d p S z) :=
  ((differentiable_primE p).comp (by fun_prop : Differentiable ℂ fun k : ℂ => (k / z) ^ d)).pow _

theorem genFac_eq_one {z : ℂ} (h : S z = 0) (k : ℂ) : genFac d p S z k = 1 := by simp [genFac, h]

/-- All but finitely many factors are close to one on a disc. -/
theorem GenSum.tail (h : GenSum d p S) (R : ℝ) : ∀ᶠ z in cofinite, ∀ k : ℂ, ‖k‖ ≤ R →
    ∃ r : ℂ, genFac d p S z k = cexp r ∧
      ‖r‖ ≤ 2 * ‖k‖ ^ (d * (p + 1)) * (S z * (‖z‖ ^ (d * (p + 1)))⁻¹) ∧ ‖r‖ ≤ 1 := by
  set D := d * (p + 1)
  have h1 := (h.mul_left (|R| ^ D)).tendsto_cofinite_zero
  filter_upwards [h1.eventually_lt_const (show (0 : ℝ) < (1 / 2) ^ (p + 1) by positivity)]
    with z hz k hk
  rcases Nat.eq_zero_or_pos (S z) with h0 | h0
  · exact ⟨0, by simp [genFac, h0], by simp [h0], by simp⟩
  have hS : (1 : ℝ) ≤ S z := by exact_mod_cast h0
  have hkR : ‖k‖ ≤ |R| := hk.trans (le_abs_self R)
  have e1 : ‖(k / z) ^ d‖ ^ (p + 1) = ‖k‖ ^ D * (‖z‖ ^ D)⁻¹ := by
    rw [norm_pow, norm_div, ← pow_mul, div_pow, div_eq_mul_inv]
  have h2 : ‖k‖ ^ D * (S z * (‖z‖ ^ D)⁻¹) < (1 / 2) ^ (p + 1) := by
    refine lt_of_le_of_lt ?_ hz
    gcongr
  have h3 : ‖(k / z) ^ d‖ ^ (p + 1) ≤ ‖k‖ ^ D * (S z * (‖z‖ ^ D)⁻¹) := by
    rw [e1, ← mul_assoc, mul_right_comm]
    exact le_mul_of_one_le_right (by positivity) hS
  have h4 : ‖(k / z) ^ d‖ ≤ 1 / 2 :=
    (pow_lt_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by omega)).1 (h3.trans_lt h2) |>.le
  obtain ⟨r, hr1, hr2⟩ := primE_eq_exp p h4
  have h5 : ‖(S z : ℂ) * r‖ ≤ 2 * ‖k‖ ^ D * (S z * (‖z‖ ^ D)⁻¹) := by
    rw [norm_mul, Complex.norm_natCast]
    calc _ ≤ (S z : ℝ) * (2 * ‖(k / z) ^ d‖ ^ (p + 1)) := by gcongr
      _ = _ := by rw [e1]; ring
  refine ⟨S z * r, by rw [genFac, hr1, ← Complex.exp_natCast_mul], h5, h5.trans ?_⟩
  have h6 : ((1 : ℝ) / 2) ^ (p + 1) ≤ 1 / 2 := by
    calc _ ≤ ((1 : ℝ) / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = _ := pow_one _
  nlinarith

theorem GenSum.norm_sub_one (h : GenSum d p S) (R : ℝ) : ∀ᶠ z in cofinite, ∀ k : ℂ, ‖k‖ ≤ R →
    ‖genFac d p S z k - 1‖ ≤ 4 * |R| ^ (d * (p + 1)) * (S z * (‖z‖ ^ (d * (p + 1)))⁻¹) := by
  filter_upwards [h.tail R] with z hz k hk
  obtain ⟨r, h1, h2, h3⟩ := hz k hk
  have hkR : ‖k‖ ≤ |R| := hk.trans (le_abs_self R)
  rw [h1]
  calc _ ≤ 2 * ‖r‖ := norm_exp_sub_one_le h3
    _ ≤ 2 * (2 * ‖k‖ ^ (d * (p + 1)) * (S z * (‖z‖ ^ (d * (p + 1)))⁻¹)) := by gcongr
    _ ≤ 2 * (2 * |R| ^ (d * (p + 1)) * (S z * (‖z‖ ^ (d * (p + 1)))⁻¹)) := by gcongr
    _ = _ := by ring

theorem GenSum.summable_sub_one (h : GenSum d p S) (k : ℂ) :
    Summable fun z => ‖genFac d p S z k - 1‖ := by
  refine Summable.of_norm_bounded_eventually (h.mul_left (4 * |‖k‖| ^ (d * (p + 1)))) ?_
  filter_upwards [h.norm_sub_one ‖k‖] with z hz
  rw [norm_norm]
  exact hz k le_rfl

theorem GenSum.multipliable (h : GenSum d p S) (k : ℂ) : Multipliable fun z => genFac d p S z k := by
  simpa using multipliable_one_add_of_summable (h.summable_sub_one k)

theorem GenSum.hasProdLocallyUniformlyOn (h : GenSum d p S) (R : ℝ) :
    HasProdLocallyUniformlyOn (genFac d p S) (genProd d p S) (Metric.ball 0 R) := by
  have h1 := Summable.hasProdLocallyUniformlyOn_one_add (R := ℂ)
    (f := fun (z : ℂ) (k : ℂ) => genFac d p S z k - 1) (K := Metric.ball 0 R) Metric.isOpen_ball
    (h.mul_left (4 * |R| ^ (d * (p + 1)))) ((h.norm_sub_one R).mono fun z hz k hk =>
      hz k (mem_ball_zero_iff.1 hk).le) fun z =>
        ((differentiable_genFac d p S z).continuous.sub continuous_const).continuousOn
  simp only [add_sub_cancel] at h1
  exact h1

theorem GenSum.differentiable (h : GenSum d p S) : Differentiable ℂ (genProd d p S) := by
  intro z
  have h2 : DifferentiableOn ℂ (genProd d p S) (Metric.ball 0 (‖z‖ + 1)) :=
    (h.hasProdLocallyUniformlyOn _).differentiableOn (Eventually.of_forall fun s => by
      have : (fun k => ∏ z ∈ s, genFac d p S z k) = ∏ z ∈ s, genFac d p S z := by
        funext k; simp
      simpa [this] using (Differentiable.finsetProd fun z _ =>
        differentiable_genFac d p S z).differentiableOn)
      Metric.isOpen_ball
  exact h2.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp))

theorem GenSum.mono {T : ℂ → ℕ} (h : GenSum d p S) (hT : T ≤ S) : GenSum d p T :=
  Summable.of_nonneg_of_le (fun _ => by positivity) (fun z => by
    have : (T z : ℝ) ≤ S z := by exact_mod_cast hT z
    gcongr) h

/-- The multiset without the points of `F`. -/
def offSet (S : ℂ → ℕ) (F : Finset ℂ) (z : ℂ) : ℕ := open Classical in if z ∈ F then 0 else S z

theorem offSet_le (S : ℂ → ℕ) (F : Finset ℂ) : offSet S F ≤ S := fun z => by
  unfold offSet; split_ifs <;> simp

/-- Splitting off finitely many factors. -/
theorem GenSum.split (h : GenSum d p S) (F : Finset ℂ) (k : ℂ) :
    genProd d p S k = (∏ z ∈ F, genFac d p S z k) * genProd d p (offSet S F) k := by
  classical
  have e : ∀ z, genFac d p S z k = (if z ∈ F then genFac d p S z k else 1) *
      genFac d p (offSet S F) z k := fun z => by
    by_cases hz : z ∈ F
    · simp [hz, genFac_eq_one (S := offSet S F) (z := z) (by simp [offSet, hz])]
    · simp [hz, genFac, offSet]
  have e2 : ∏' z, (if z ∈ F then genFac d p S z k else 1) = ∏ z ∈ F, genFac d p S z k := by
    rw [tprod_eq_prod (s := F) fun z hz => by simp [hz]]
    exact Finset.prod_congr rfl fun z hz => by simp [hz]
  rw [genProd, tprod_congr e, Multipliable.tprod_mul _ ((h.mono (offSet_le S F)).multipliable k), e2,
    genProd]
  exact multipliable_of_ne_finset_one (s := F) fun z hz => by simp [hz]

theorem genFac_ne_zero {z k : ℂ} (h : S z ≠ 0 → (k / z) ^ d ≠ 1) : genFac d p S z k ≠ 0 := by
  by_cases h0 : S z = 0
  · simp [genFac, h0]
  · exact pow_ne_zero _ fun h1 => h h0 (primE_eq_zero.1 h1)

theorem GenSum.ne_zero (h : GenSum d p S) {k : ℂ} (hk : ∀ z, S z ≠ 0 → (k / z) ^ d ≠ 1) :
    genProd d p S k ≠ 0 := by
  have := tprod_one_add_ne_zero_of_summable (f := fun z => genFac d p S z k - 1)
    (fun z => by simpa using genFac_ne_zero (hk z)) (h.summable_sub_one k)
  simpa [genProd] using this

theorem genFac_zero (hd : d ≠ 0) (z : ℂ) : genFac d p S z 0 = 1 := by
  simp [genFac, hd, primE_zero]

theorem genProd_zero (hd : d ≠ 0) : genProd d p S 0 = 1 := by
  simp [genProd, genFac_zero hd]

/-- The order of one factor at its zero. -/
theorem genFac_order (hd : d ≠ 0) {z k : ℂ} (hk : (k / z) ^ d = 1) :
    analyticOrderAt (genFac d p S z) k = S z := by
  have hkz : k / z ≠ 0 := fun h => by rw [h, zero_pow hd] at hk; exact zero_ne_one hk
  have hz : z ≠ 0 := by rintro rfl; simp at hkz
  set f : ℂ → ℂ := fun k => primE p ((k / z) ^ d) with hf
  have df : Differentiable ℂ f :=
    (differentiable_primE p).comp (by fun_prop : Differentiable ℂ fun k : ℂ => (k / z) ^ d)
  have h1 : analyticOrderAt f k = 1 := by
    refine (df.analyticAt k).analyticOrderAt_eq_one_of_zero_deriv_ne_zero (primE_eq_zero.2 hk) ?_
    have h2 : HasDerivAt (fun k : ℂ => (k / z) ^ d) (d * (k / z) ^ (d - 1) * (1 / z)) k :=
      ((hasDerivAt_id k).div_const z).pow d
    have h3 : HasDerivAt (fun k : ℂ => 1 - (k / z) ^ d) (-(d * (k / z) ^ (d - 1) * (1 / z))) k :=
      h2.const_sub 1
    set e : ℂ → ℂ := fun k => cexp (∑ j ∈ Finset.Icc 1 p, ((k / z) ^ d) ^ j / j)
    have he : DifferentiableAt ℂ e k := by fun_prop
    have h4 := h3.mul he.hasDerivAt
    rw [hk, sub_self, zero_mul, add_zero] at h4
    have h5 : f = (fun k : ℂ => 1 - (k / z) ^ d) * e := rfl
    rw [h5, h4.deriv]
    refine mul_ne_zero (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (by exact_mod_cast hd)
      (pow_ne_zero _ hkz)) (by simpa using hz))) (Complex.exp_ne_zero _)
  have h2 : genFac d p S z = f ^ S z := rfl
  rw [h2, analyticOrderAt_pow (df.analyticAt k), h1]
  simp

/-- The order of the product at a point. -/
theorem GenSum.order (h : GenSum d p S) (hd : d ≠ 0) (k : ℂ) (F : Finset ℂ)
    (hF : ∀ z ∈ F, (k / z) ^ d = 1) (hF' : ∀ z, S z ≠ 0 → (k / z) ^ d = 1 → z ∈ F) :
    analyticOrderAt (genProd d p S) k = ∑ z ∈ F, (S z : ℕ∞) := by
  classical
  have h' := h.mono (offSet_le S F)
  have h1 : genProd d p (offSet S F) k ≠ 0 := h'.ne_zero fun z hz hk => by
    by_cases hzF : z ∈ F
    · exact hz (by simp [offSet, hzF])
    · exact hzF (hF' z (by simpa [offSet, hzF] using hz) hk)
  have e : genProd d p S = (∏ z ∈ F, genFac d p S z) * genProd d p (offSet S F) := by
    funext k; rw [h.split F k]; simp
  have hp : ∀ G : Finset ℂ, AnalyticAt ℂ (∏ z ∈ G, genFac d p S z) k := fun G =>
    (Differentiable.finsetProd fun z _ => differentiable_genFac d p S z).analyticAt k
  rw [e, analyticOrderAt_mul (hp F) (h'.differentiable.analyticAt k),
    (h'.differentiable.analyticAt k).analyticOrderAt_eq_zero.2 h1, add_zero]
  clear hF' h1 e h'
  induction F using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact (analyticAt_const (v := (1 : ℂ))).analyticOrderAt_eq_zero.2 one_ne_zero
  | insert a F ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      analyticOrderAt_mul ((differentiable_genFac d p S a).analyticAt k) (hp F),
      genFac_order hd (hF a (Finset.mem_insert_self a F)),
      ih fun z hz => hF z (Finset.mem_insert_of_mem hz)]

/-- Growth of the product. -/
theorem GenSum.norm_le (h : GenSum d p S) {a : ℝ} (ha : 0 < a) (h1 : p ≤ a) (h2 : a ≤ p + 1)
    (hs : Summable fun z : ℂ => (S z : ℝ) * ‖z‖ ^ (-(d * a))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℂ, ‖genProd d p S k‖ ≤ Real.exp (C * ‖k‖ ^ (d * a)) := by
  obtain ⟨C, hC, hb⟩ := norm_primE_le p ha h1 h2
  refine ⟨C * ∑' z : ℂ, (S z : ℝ) * ‖z‖ ^ (-(d * a)),
    mul_nonneg hC (tsum_nonneg fun z => by positivity), fun k => ?_⟩
  refine le_of_tendsto (h.multipliable k).hasProd.norm (Eventually.of_forall fun s => ?_)
  calc _ ≤ ∏ z ∈ s, Real.exp (C * ‖k‖ ^ (d * a) * (S z * ‖z‖ ^ (-(d * a)))) := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun z _ => ?_
        rw [genFac, norm_pow]
        calc _ ≤ Real.exp (C * ‖(k / z) ^ d‖ ^ a) ^ S z := by gcongr; exact hb _
          _ = _ := by
            rw [← Real.exp_natCast_mul, norm_pow, norm_div, ← Real.rpow_natCast,
              ← Real.rpow_mul (by positivity), Real.div_rpow (norm_nonneg _) (norm_nonneg _),
              Real.rpow_neg (norm_nonneg _)]
            congr 1; ring
    _ = Real.exp (C * ‖k‖ ^ (d * a) * ∑ z ∈ s, (S z * ‖z‖ ^ (-(d * a)) : ℝ)) := by
        rw [← Real.exp_sum, Finset.mul_sum]
    _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        rw [mul_right_comm C]
        gcongr
        exact hs.sum_le_tsum s fun _ _ => by positivity

end RapidDecay
