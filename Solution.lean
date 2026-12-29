module

public import RapidDecay.StripSharp
public import RapidDecay.WeightSharp
public import RapidDecay.ExampleOrder
public import RapidDecay.ExampleOneB
public import RapidDecay.SubsetDecay
public import RapidDecay.SubsetNec
public import RapidDecay.ChangeSobolev
public import RapidDecay.ChangePair
public import RapidDecay.Change
public import RapidDecay.ChangeIff
public import RapidDecay.CompactMore
public import RapidDecay.FullCompact
public import RapidDecay.FullDecay
public import RapidDecay.FullSmooth
public import RapidDecay.Balance
public import RapidDecay.FullDeriv
public import RapidDecay.CompactSupport
public import RapidDecay.ConvExponent
public import RapidDecay.BlaschkeType
public import RapidDecay.Transmission
public import RapidDecay.OrderBounds
public import RapidDecay.RigidSmooth
public import RapidDecay.Rigid
public import RapidDecay.LogPotUnique
public import RapidDecay.ResUpper
public import RapidDecay.Defs

/-!
# Solution

This file is generated from `scripts/Statements.lean.in` by `scripts/generate-statements.py`.
Every theorem has the statement of `Challenge.lean` and is proved from the library `RapidDecay`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal ComplexConjugate
open MeasureTheory Filter Topology Complex

namespace RapidDecay


/-! ### The direct problem -/

/-- `𝒦 ⊂ 𝒲_δ`, and potentials of the class `𝒲_δ` satisfy (1.5). -/
theorem class_inclusions (δ : ℝ) (hδ : 0 < δ) (V : ℝ → ℝ) :
    (CompactClass V → DecayClass δ V) ∧ (DecayClass δ V → ExpMoments V) := by
  exact ⟨fun h => h.decayClass hδ, fun h => h.expMoments hδ⟩

/-- For `Im k ≥ 0` each of the two Jost solutions exists and is determined by its asymptotics. -/
theorem existsUnique_jost (V : ℝ → ℝ) (hV : ExpMoments V) (k : ℂ) (hk : 0 ≤ k.im) :
    (∃! f : ℝ → ℂ, IsJostMinus V k f) ∧ ∃! f : ℝ → ℂ, IsJostPlus V k f := by
  exact existsUnique_jost' (expMoments_iff.1 hV) k hk

/-- The Jost function is well defined, its zeros have finite multiplicities, its only possible real
zero is the origin, and this zero is simple. -/
theorem jostFunction_spec (V : ℝ → ℝ) (hV : ExpMoments V) :
    IsJostFunction V (jostFunction V) ∧ (∀ w, IsJostFunction V w → w = jostFunction V) ∧
      (∀ k : ℂ, analyticOrderAt (jostFunction V) k ≠ ⊤) ∧
      (∀ x : ℝ, x ≠ 0 → jostFunction V x ≠ 0) ∧ ordZero V ≤ 1 := by
  exact jostFunction_spec'' (expMoments_iff.1 hV)

/-- The eigenvalues are the numbers `-κ²`, where `iκ`, `κ > 0`, is a zero of the Jost function; these
are finitely many simple zeros, and there are no other zeros in the open upper half-plane. -/
theorem res_upper (V : ℝ → ℝ) (hV : ExpMoments V) :
    ∃ K : Finset ℝ, (∀ κ ∈ K, 0 < κ) ∧ (∀ E : ℝ, IsEigenvalue V E ↔ ∃ κ ∈ K, E = -κ ^ 2) ∧
      res V = addEigen (resLow V) K := by
  exact res_upper' (expMoments_iff.1 hV)

/-- The function `g` of a resonance set is `-2 log|T|`, where `T(x) = 2ix/w_V(x)` is the transmission
coefficient: `e^{g(x)} = |w_V(x)|² / (4x²)`, with `m = ord₀ w_V` and a suitable `Q`. -/
theorem logPot_transmission (δ : ℝ) (hδ : 0 < δ) (V : ℝ → ℝ) (hV : DecayClass δ V) :
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ ⌊rho δ / 2⌋₊ ∧ ∀ x : ℝ, 0 < x →
      Real.exp (logPot (res V) ⌊rho δ / 2⌋₊ (ordZero V) Q x) =
        ‖jostFunction V x‖ ^ 2 / (4 * x ^ 2) := by
  exact logPot_transmission' hδ hV

/-- For a given multiset there is at most one admissible pair `(m,Q)`. -/
theorem logPot_unique (S : ℂ → ℕ) (q m m' : ℕ) (Q Q' : Polynomial ℝ)
    (h : IntegrableOn (fun x => x ^ 2 * logPot S q m Q x) (Set.Ioi 1))
    (h' : IntegrableOn (fun x => x ^ 2 * logPot S q m' Q' x) (Set.Ioi 1)) : m = m' ∧ Q = Q' := by
  exact logPot_unique' h h'

/-! ### Compactly supported potentials -/

/-- **Theorem 1.1**. A multiset in the open lower half-plane is contained in the resonance set of a
compactly supported potential if and only if (1.6) and (1.7) hold. -/
theorem subset_compact_iff (S : ℂ → ℕ) (hS : InLowerHalfPlane S) :
    (∃ V : ℝ → ℝ, CompactClass V ∧ NoEigenvalues V ∧ S ≤ res V) ↔
      PoissonBounded S ∧ LogDepth S 1 := by
  exact subset_compact_iff' hS

/-- **Theorem 1.2**. The full resonance sets of compactly supported potentials. -/
theorem full_compact_iff (S : ℂ → ℕ) (hS : InLowerHalfPlane S) (hsymm : IsSymmetric S) :
    (∃ V : ℝ → ℝ, CompactClass V ∧ NoEigenvalues V ∧ res V = S) ↔
      DiscGrowth S 1 ∧ ∃ m Q, Admissible S 0 m Q fun x => x ^ 2 := by
  exact full_compact_iff' hS hsymm

/-- **Proposition 10.5**. For a compactly supported potential, possibly with eigenvalues, the
admissible pair is given by the Jost function, the resonances determine the length of the convex
hull of the support, and `V ∈ H^ε(ℝ)` is a property of `g`. -/
theorem compact_more (V : ℝ → ℝ) (hV : CompactClass V) (m : ℕ) (Q : Polynomial ℝ)
    (h : Admissible (res V) 0 m Q fun x => x ^ 2) :
    m = ordZero V ∧
    (∀ x : ℝ, 0 < x → Real.exp (logPot (res V) 0 m Q x) = ‖jostFunction V x‖ ^ 2 / (4 * x ^ 2)) ∧
    (res V = 0 → ∀ᵐ x : ℝ, V x = 0) ∧
    (res V ≠ 0 → 0 < hullLength V) ∧
    Tendsto (fun r : ℝ => (countIn (res V) {z | ‖z‖ ≤ r}).toReal / r) atTop
      (𝓝 (2 / Real.pi * hullLength V)) ∧
    ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → (InSobolev ε V ↔
      IntegrableOn (fun x : ℝ => x ^ (2 + 2 * ε) * logPot (res V) 0 m Q x) (Set.Ioi 1)) := by
  exact compact_more' hV h

/-! ### Growth of the Jost function -/

/-- **Theorem 1.3**, with eigenvalues allowed as in **Theorem A.1**. -/
theorem order_bounds (δ : ℝ) (hδ : 0 < δ) (V : ℝ → ℝ) (hV : DecayClass δ V) :
    entireOrder (jostFunction V) ≤ (rho δ : ℝ) ∧ DiscGrowth (resLow V) (rho δ) ∧
      ∃ c C : ℝ, 0 < c ∧ ∀ z : ℂ, resLow V z ≠ 0 → 1 ≤ ‖z‖ →
        c * Real.log ‖z‖ ^ (1 / rho δ) - C ≤ |z.im| := by
  exact order_bounds' hδ hV

/-- **Proposition 4.2**, with eigenvalues allowed. If `V ≠ 0` and the Jost function has finite order
`ρ`, then the convergence exponent of the resonances is `ρ ≥ 1`, and `limsup n(r)/r > 0`. -/
theorem convExponent_eq_order (V : ℝ → ℝ) (hV : ExpMoments V) (h0 : ¬ ∀ᵐ x : ℝ, V x = 0)
    (hord : entireOrder (jostFunction V) < ⊤) :
    convExponent (resLow V) = entireOrder (jostFunction V) ∧
      1 ≤ entireOrder (jostFunction V) ∧
      0 < limsup (fun r : ℝ => countIn (resLow V) {z | ‖z‖ ≤ r} / ENNReal.ofReal r) atTop := by
  exact convExponent_eq_order' (expMoments_iff.1 hV) h0 hord

/-- **Section 6.1**. Every order in `[1, ρ_δ]` occurs for continuous potentials of unbounded support
satisfying (1.4). -/
theorem exists_order (δ : ℝ) (hδ : 0 < δ) (ρ : ℝ) (h1 : 1 ≤ ρ) (h2 : ρ ≤ rho δ) :
    ∃ V : ℝ → ℝ, Continuous V ∧ DecayClass δ V ∧ PointwiseDecay δ V ∧ NoEigenvalues V ∧
      ¬ EssCompactSupport V ∧ entireOrder (jostFunction V) = (ρ : ℝ) := by
  exact exists_order' hδ h1 h2

/-- **Section 6.1**. There is a continuous potential of unbounded support, `O(exp(-c e^{2|x|}))`, whose
Jost function has order one and infinite type; its resonances have convergence exponent one and
`limsup n(r)/r = ∞`. -/
theorem exists_order_one :
    ∃ V : ℝ → ℝ, Continuous V ∧ NoEigenvalues V ∧ ¬ EssCompactSupport V ∧
      (∃ C c : ℝ, 0 < c ∧ ∀ x : ℝ, |V x| ≤ C * Real.exp (-c * Real.exp (2 * |x|))) ∧
      entireOrder (jostFunction V) = 1 ∧ ¬ ExpType (jostFunction V) ∧ convExponent (res V) = 1 ∧
      limsup (fun r : ℝ => countIn (res V) {z | ‖z‖ ≤ r} / ENNReal.ofReal r) atTop = ⊤ := by
  exact exists_order_one'

/-- **Proposition 6.1**. The exponent `1/ρ_δ` in Theorem 1.3 is sharp: formula (6.4), with
`d_δ = 2π/ρ_δ`. -/
theorem strip_sharp (δ : ℝ) (hδ : 0 < δ) (N : ℕ) (hN : 4 ≤ N) :
    ∃ V : ℝ → ℝ, Continuous V ∧ DecayClass δ V ∧ NoEigenvalues V ∧
      (∀ ν : ℝ, ν < 2 ^ (1 + δ) / ((1 + δ) * (2 * Real.pi) ^ δ) →
        ∃ C : ℝ, ∀ x : ℝ, |V x| ≤ C * Real.exp (-ν * |x| ^ (1 + δ))) ∧
      liminf (fun z : ℂ => ((|z.im| / Real.log ‖z‖ ^ (1 / rho δ) : ℝ) : EReal))
        (Bornology.cobounded ℂ ⊓ 𝓟 {z | res V z ≠ 0}) =
          (((N / (2 * Real.pi / rho δ)) ^ (1 / rho δ) : ℝ) : EReal) := by
  exact strip_sharp' hδ hN

/-! ### Potentials with prescribed decay -/

/-- **Theorem 1.4**. A multiset in the open lower half-plane is contained in the resonance set of a
potential of the class `𝒲_δ` if and only if (1.11) and (1.12) hold. -/
theorem subset_decay_iff (δ : ℝ) (hδ : 0 < δ) (S : ℂ → ℕ) (hS : InLowerHalfPlane S) :
    (∃ V : ℝ → ℝ, DecayClass δ V ∧ NoEigenvalues V ∧ S ≤ res V) ↔
      LogDepth S (1 / rho δ) ∧ RectGrowth S (rho δ) := by
  exact subset_decay_iff' hδ hS

/-- **Theorem 1.4**, last assertion: the potential can be chosen continuous and satisfying (1.4). -/
theorem subset_decay_continuous (δ : ℝ) (hδ : 0 < δ) (S : ℂ → ℕ) (hS : InLowerHalfPlane S)
    (h1 : LogDepth S (1 / rho δ)) (h2 : RectGrowth S (rho δ)) :
    ∃ V : ℝ → ℝ, Continuous V ∧ DecayClass δ V ∧ PointwiseDecay δ V ∧ NoEigenvalues V ∧
      S ≤ res V := by
  exact subset_decay_continuous' hδ hS h1 h2

/-- **Theorem 1.5**. The full resonance sets of the class `𝒲_δ`. -/
theorem full_decay_iff (δ : ℝ) (hδ : 0 < δ) (S : ℂ → ℕ) (hS : InLowerHalfPlane S)
    (hsymm : IsSymmetric S) :
    (∃ V : ℝ → ℝ, DecayClass δ V ∧ NoEigenvalues V ∧ res V = S) ↔
      RectGrowth S (rho δ) ∧ (∃ m Q, Admissible S ⌊rho δ / 2⌋₊ m Q fun x => x ^ 2) ∧
        PowerSumBounds δ S := by
  exact full_decay_iff' hδ hS hsymm

/-- **Proposition 9.4**. A criterion in terms of the derivatives of one entire function. -/
theorem full_decay_iff_deriv (δ : ℝ) (hδ : 0 < δ) (S : ℂ → ℕ) (hS : InLowerHalfPlane S)
    (hsymm : IsSymmetric S) :
    (∃ V : ℝ → ℝ, DecayClass δ V ∧ NoEigenvalues V ∧ res V = S) ↔
      DiscGrowth S (rho δ) ∧ ∃ m Q, m ≤ 1 ∧ Q.natDegree ≤ ⌊rho δ / 2⌋₊ ∧
        (∀ x : ℝ, 0 < x → 0 ≤ logPot S ⌊rho δ / 2⌋₊ m Q x) ∧
        DerivBounds δ S ⌊rho δ / 2⌋₊ m Q := by
  exact full_decay_iff_deriv' hδ hS hsymm

/-- **Theorem 1.6**, criterion for potentials of the class `𝒲_δ ∩ H^ε(ℝ)`, `0 < ε ≤ 1`. -/
theorem full_smooth_iff (δ : ℝ) (hδ : 0 < δ) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) (S : ℂ → ℕ)
    (hS : InLowerHalfPlane S) (hsymm : IsSymmetric S) :
    (∃ V : ℝ → ℝ, DecayClass δ V ∧ InSobolev ε V ∧ NoEigenvalues V ∧ res V = S) ↔
      RectGrowth S (rho δ) ∧
        ∃ m Q, Admissible S ⌊rho δ / 2⌋₊ m Q fun x => x ^ (2 + 2 * ε) := by
  exact full_smooth_iff' hδ hε hε' hS hsymm

/-- **Theorem 1.6**, second part: the weights `x² exp(log^γ(2+x))`, `0 ≤ γ < 1`, do not suffice even
for realization in `𝒲_δ`. -/
theorem weight_sharp (δ : ℝ) (hδ : 0 < δ) (γ : ℝ) (hγ : 0 ≤ γ) (hγ' : γ < 1) :
    ∃ S : ℂ → ℕ, InLowerHalfPlane S ∧ IsSymmetric S ∧ RectGrowth S (rho δ) ∧
      (∃ m Q, Admissible S ⌊rho δ / 2⌋₊ m Q
        fun x => x ^ 2 * Real.exp (Real.log (2 + x) ^ γ)) ∧
      ¬ ∃ V : ℝ → ℝ, DecayClass δ V ∧ res V = S := by
  exact weight_sharp' hδ hγ hγ'

/-- **Lemma 8.2**. A symmetric factorization of even entire functions that are nonnegative on `ℝ`,
with an absolute constant. -/
theorem symmetric_factorization :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℂ → ℂ, Differentiable ℂ H → (∀ z, H (-z) = H z) →
      (∀ x : ℝ, (H x).im = 0 ∧ 0 ≤ (H x).re) →
      ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧ (∀ z, Z (-conj z) = conj (Z z)) ∧
        (∀ z, Z z * Z (-z) = H z) ∧
        ∀ z : ℂ, ‖Z z‖ ^ 2 ≤ C * (2 + |z.im|) ^ C *
          sSup ((fun ζ => ‖H ζ‖) '' Metric.closedBall z 1) := by
  exact symmetric_factorization'

/-! ### Finite changes of the resonance set -/

/-- **Theorem 1.7**, with eigenvalues allowed as in **Theorem A.1**. The quotient formula (1.19) is
multiplied by the denominators. In particular, one cannot add or remove a nonempty finite
multiset. -/
theorem rigid (V W : ℝ → ℝ) (hV : ExpMoments V) (hW : ExpMoments W)
    (oV : entireOrder (jostFunction V) < ⊤) (oW : entireOrder (jostFunction W) < ⊤)
    (A B : Multiset ℂ) (hA : 0 ∉ A) (hB : 0 ∉ B) (h : IsChange V W A B) :
    (∀ k : ℂ, k ≠ 0 → jostFunction W k * (A.map fun a => 1 - a / k).prod =
      jostFunction V k * (B.map fun b => 1 - b / k).prod) ∧
    powerDiff A B 2 = 0 ∧ (A = 0 ↔ B = 0) := by
  exact rigid' (expMoments_iff.1 hV) (expMoments_iff.1 hW) oV oW hA hB h

/-- **Theorem 1.7**, last assertion: no finite changes are possible for smooth potentials with
integrable derivatives. -/
theorem rigid_smooth (V W : ℝ → ℝ) (hV : ExpMoments V) (hW : ExpMoments W)
    (oV : entireOrder (jostFunction V) < ⊤) (oW : entireOrder (jostFunction W) < ⊤)
    (sV : ContDiff ℝ (⊤ : ℕ∞) V ∧ ∀ j : ℕ, Integrable (iteratedDeriv j V))
    (sW : ContDiff ℝ (⊤ : ℕ∞) W ∧ ∀ j : ℕ, Integrable (iteratedDeriv j W))
    (eV : NoEigenvalues V) (eW : NoEigenvalues W)
    (A B : Multiset ℂ) (hA : 0 ∉ A) (hB : 0 ∉ B) (h : IsChange V W A B) : A = B := by
  exact rigid_smooth' (expMoments_iff.1 hV) (expMoments_iff.1 hW) oV oW (smoothInt_cpx sV.1 sV.2)
    (smoothInt_cpx sW.1 sW.2) eV eW hA hB h

/-- **Theorem 1.8**, criterion. The new potential has no eigenvalues, since its resonance set lies
in the lower half-plane. -/
theorem change_iff (𝒞 : (ℝ → ℝ) → Prop) (h𝒞 : IsClass 𝒞) (V : ℝ → ℝ) (hV : 𝒞 V)
    (eV : NoEigenvalues V) (A B : Multiset ℂ) (hA : ∀ z, A.count z ≤ res V z)
    (hB : ∀ b ∈ B, b.im < 0) (sA : SymmFin A) (sB : SymmFin B) (hAB : Disjoint A B) :
    (∃ W : ℝ → ℝ, 𝒞 W ∧ IsChange V W A B) ↔ ChangeCondition V A B := by
  exact change_iff' h𝒞 hV eV hA hB sA sB

/-- **Theorem 1.8**, the new Jost function and, for compact support, the convex hull of the support.
Eigenvalues are allowed. -/
theorem change_spec (𝒞 : (ℝ → ℝ) → Prop) (h𝒞 : IsClass 𝒞) (V W : ℝ → ℝ) (hV : 𝒞 V) (hW : 𝒞 W)
    (A B : Multiset ℂ) (hAB : Disjoint A B) (hB : 0 ∉ B) (h : IsChange V W A B) :
    (∀ k : ℂ, k ≠ 0 → k ∉ A → jostFunction W k = changeR A B k * jostFunction V k) ∧
      (𝒞 = CompactClass → hullLength W = hullLength V) := by
  exact change_spec' h𝒞 hV hW hB h

/-- **Corollary 1.9**, with eigenvalues allowed in (1) and (2) as in **Theorem A.2**. A pair
`{a, -ā}` off the imaginary axis can be moved only along the curve `Re k² = const`, outwards always
and inwards if and only if (1.23) holds. -/
theorem change_pair (𝒞 : (ℝ → ℝ) → Prop) (h𝒞 : IsClass 𝒞) (V : ℝ → ℝ) (hV : 𝒞 V) (a b : ℂ)
    (ha : resLow V a ≠ 0) (ha' : a.re ≠ 0) (hb : b.im < 0) (hb' : b.re ≠ 0) (hab : b ≠ a)
    (hab' : b ≠ -conj a) :
    ((∃ W : ℝ → ℝ, 𝒞 W ∧ IsChange V W {a, -conj a} {b, -conj b}) → (b ^ 2).re = (a ^ 2).re) ∧
    ((b ^ 2).re = (a ^ 2).re → ‖a‖ < ‖b‖ →
      ∃ W : ℝ → ℝ, 𝒞 W ∧ IsChange V W {a, -conj a} {b, -conj b}) ∧
    (NoEigenvalues V → (b ^ 2).re = (a ^ 2).re → ‖b‖ < ‖a‖ →
      ((∃ W : ℝ → ℝ, 𝒞 W ∧ IsChange V W {a, -conj a} {b, -conj b}) ↔
        ∀ x : ℝ, 0 < x → ‖a‖ ^ 4 - ‖b‖ ^ 4 ≤
          ‖(x : ℂ) ^ 2 - a ^ 2‖ ^ 2 * (1 - 4 * x ^ 2 / ‖jostFunction V x‖ ^ 2))) := by
  exact change_pair' h𝒞 hV ha ha' hb

/-- **Theorem 11.1**, parts (1) and (2), with eigenvalues allowed as in **Theorem A.2**. Here
`τ₄ = ∑ b⁴ - ∑ a⁴`, which is real. -/
theorem sobolev_change (𝒞 : (ℝ → ℝ) → Prop) (h𝒞 : IsClass 𝒞) (V W : ℝ → ℝ) (hV : 𝒞 V) (hW : 𝒞 W)
    (A B : Multiset ℂ) (hAB : Disjoint A B) (hB : 0 ∉ B) (h : IsChange V W A B) :
    (powerDiff A B 4).im = 0 ∧
    ((powerDiff A B 4).re < 0 → ¬ InSobolev (1 / 2) W) ∧
    (0 < (powerDiff A B 4).re → ¬ InSobolev (1 / 2) V) ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → InSobolev ε V → InSobolev ε W := by
  exact sobolev_change' h𝒞 hV hW hAB hB h

/-- **Theorem 11.1**, part (1), conclusion, with eigenvalues allowed as in **Theorem A.2**: inside
`𝒞 ∩ H^{1/2}(ℝ)` one cannot replace two points of `Res(V) ∩ ℂ₋` by two other points of `ℂ₋`. -/
theorem no_pair_change (𝒞 : (ℝ → ℝ) → Prop) (h𝒞 : IsClass 𝒞) (V W : ℝ → ℝ) (hV : 𝒞 V) (hW : 𝒞 W)
    (sV : InSobolev (1 / 2) V) (sW : InSobolev (1 / 2) W) (A B : Multiset ℂ) (cA : A.card = 2)
    (cB : B.card = 2) (hA : ∀ a ∈ A, a.im < 0) (hB : ∀ b ∈ B, b.im < 0) (hAB : Disjoint A B) :
    ¬ IsChange V W A B := by
  exact no_pair_change' h𝒞 hV hW sV sW cA cB hA hB hAB

/-- **Theorem 11.1**, part (3): the changes possible inside `𝒞 ∩ H^ε(ℝ)`, `1/2 ≤ ε ≤ 1`. -/
theorem sobolev_change_iff (𝒞 : (ℝ → ℝ) → Prop) (h𝒞 : IsClass 𝒞) (ε : ℝ) (hε : 1 / 2 ≤ ε)
    (hε' : ε ≤ 1) (V : ℝ → ℝ) (hV : 𝒞 V) (sV : InSobolev ε V) (eV : NoEigenvalues V)
    (A B : Multiset ℂ) (hA : ∀ z, A.count z ≤ res V z) (hB : ∀ b ∈ B, b.im < 0) (sA : SymmFin A)
    (sB : SymmFin B) (hAB : Disjoint A B) :
    (∃ W : ℝ → ℝ, 𝒞 W ∧ InSobolev ε W ∧ IsChange V W A B) ↔
      ChangeCondition V A B ∧ powerDiff A B 4 = 0 := by
  exact sobolev_change_iff' h𝒞 hε hε' hV sV eV hA hB sA sB hAB

/-! ### The Blaschke condition and compact support -/

/-- **Theorem 1.10**, with eigenvalues allowed as in **Theorem A.1**. For `V ∈ 𝒲_δ` the Blaschke
condition (1.24), exponential type of the Jost function, compactness of the support and
`n(r) = O(r)` are equivalent. -/
theorem compactSupport_tfae (δ : ℝ) (hδ : 0 < δ) (V : ℝ → ℝ) (hV : DecayClass δ V) :
    List.TFAE [Summable fun k : ℂ => (resLow V k : ℝ) * (|k.im| / (1 + ‖k‖ ^ 2)),
      ExpType (jostFunction V), EssCompactSupport V, DiscGrowth (resLow V) 1] := by
  exact compactSupport_tfae' hδ hV

/-- Backus' conjecture holds in the classes `𝒲_δ`: the Breit-Wigner series `-∑ Im λ / |λ|²` over the
resonances converges if and only if `V` has compact support. All terms are positive. -/
theorem backus (δ : ℝ) (hδ : 0 < δ) (V : ℝ → ℝ) (hV : DecayClass δ V) :
    (Summable fun k : ℂ => (resLow V k : ℝ) * (-k.im / ‖k‖ ^ 2)) ↔ EssCompactSupport V := by
  exact backus' hδ hV

/-- **Section 1.5**, last paragraph: under (1.5) conditions (1), (2) and (4) of Theorem 1.10 are
equivalent whenever the Jost function has finite order. -/
theorem expType_tfae (V : ℝ → ℝ) (hV : ExpMoments V) (hord : entireOrder (jostFunction V) < ⊤) :
    List.TFAE [Summable fun k : ℂ => (resLow V k : ℝ) * (|k.im| / (1 + ‖k‖ ^ 2)),
      ExpType (jostFunction V), DiscGrowth (resLow V) 1] := by
  exact expType_tfae' (expMoments_iff.1 hV) hord

/-! ### Potentials with eigenvalues -/

/-- **Appendix A**: Theorems 1.1 and 1.4 hold for `S ⊂ Res(V) ∩ ℂ₋` when eigenvalues are allowed. -/
theorem subset_iff_eigen (S : ℂ → ℕ) (hS : InLowerHalfPlane S) :
    ((∃ V : ℝ → ℝ, CompactClass V ∧ S ≤ res V) ↔ PoissonBounded S ∧ LogDepth S 1) ∧
    ∀ δ : ℝ, 0 < δ → ((∃ V : ℝ → ℝ, DecayClass δ V ∧ S ≤ res V) ↔
      LogDepth S (1 / rho δ) ∧ RectGrowth S (rho δ)) := by
  exact subset_iff_eigen' hS

/-- **Theorem A.2** for Theorem 1.2: the full sets of zeros `S ⊔ {iκ : κ ∈ K}` for compact support. -/
theorem full_compact_iff_eigen (S : ℂ → ℕ) (hS : InLowerHalfPlane S) (hsymm : IsSymmetric S)
    (K : Finset ℝ) (hK : ∀ κ ∈ K, 0 < κ) :
    (∃ V : ℝ → ℝ, CompactClass V ∧ res V = addEigen S K) ↔
      DiscGrowth (addEigen S K) 1 ∧
        ∃ m Q, Admissible (addEigen S K) 0 m Q (fun x => x ^ 2) ∧ GapCondition S K 0 m Q := by
  exact full_compact_iff_eigen' hS hsymm hK

/-- **Theorem A.2** for Theorem 1.5. -/
theorem full_decay_iff_eigen (δ : ℝ) (hδ : 0 < δ) (S : ℂ → ℕ) (hS : InLowerHalfPlane S)
    (hsymm : IsSymmetric S) (K : Finset ℝ) (hK : ∀ κ ∈ K, 0 < κ) :
    (∃ V : ℝ → ℝ, DecayClass δ V ∧ res V = addEigen S K) ↔
      RectGrowth (addEigen S K) (rho δ) ∧
        (∃ m Q, Admissible (addEigen S K) ⌊rho δ / 2⌋₊ m Q (fun x => x ^ 2) ∧
          GapCondition S K ⌊rho δ / 2⌋₊ m Q) ∧
        PowerSumBounds δ (addEigen S K) := by
  exact full_decay_iff_eigen' hδ hS hsymm hK

/-- **Theorem A.2** for Proposition 9.4. -/
theorem full_decay_iff_deriv_eigen (δ : ℝ) (hδ : 0 < δ) (S : ℂ → ℕ) (hS : InLowerHalfPlane S)
    (hsymm : IsSymmetric S) (K : Finset ℝ) (hK : ∀ κ ∈ K, 0 < κ) :
    (∃ V : ℝ → ℝ, DecayClass δ V ∧ res V = addEigen S K) ↔
      DiscGrowth (addEigen S K) (rho δ) ∧ ∃ m Q, m ≤ 1 ∧ Q.natDegree ≤ ⌊rho δ / 2⌋₊ ∧
        (∀ x : ℝ, 0 < x → 0 ≤ logPot (addEigen S K) ⌊rho δ / 2⌋₊ m Q x) ∧
        DerivBounds δ (addEigen S K) ⌊rho δ / 2⌋₊ m Q ∧
        GapCondition S K ⌊rho δ / 2⌋₊ m Q := by
  exact full_decay_iff_deriv_eigen' hδ hS hsymm hK

/-- **Theorem A.2** for the criterion of Theorem 1.6. -/
theorem full_smooth_iff_eigen (δ : ℝ) (hδ : 0 < δ) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1)
    (S : ℂ → ℕ) (hS : InLowerHalfPlane S) (hsymm : IsSymmetric S) (K : Finset ℝ)
    (hK : ∀ κ ∈ K, 0 < κ) :
    (∃ V : ℝ → ℝ, DecayClass δ V ∧ InSobolev ε V ∧ res V = addEigen S K) ↔
      RectGrowth (addEigen S K) (rho δ) ∧
        ∃ m Q, Admissible (addEigen S K) ⌊rho δ / 2⌋₊ m Q (fun x => x ^ (2 + 2 * ε)) ∧
          GapCondition S K ⌊rho δ / 2⌋₊ m Q := by
  exact full_smooth_iff_eigen' hδ hε hε' hS hsymm hK

/-- **Theorem A.1**, the smooth case of Theorem 1.7: after cancelling common points, only simple
points of the imaginary axis can be replaced, by their opposites. -/
theorem rigid_smooth_eigen (V W : ℝ → ℝ) (hV : ExpMoments V) (hW : ExpMoments W)
    (oV : entireOrder (jostFunction V) < ⊤) (oW : entireOrder (jostFunction W) < ⊤)
    (sV : ContDiff ℝ (⊤ : ℕ∞) V ∧ ∀ j : ℕ, Integrable (iteratedDeriv j V))
    (sW : ContDiff ℝ (⊤ : ℕ∞) W ∧ ∀ j : ℕ, Integrable (iteratedDeriv j W))
    (A B : Multiset ℂ) (hA : 0 ∉ A) (hB : 0 ∉ B) (hAB : Disjoint A B) (h : IsChange V W A B) :
    (∀ a ∈ A, a.re = 0) ∧ B = A.map (fun a => -a) ∧ A.Nodup := by
  exact rigid_smooth_eigen' (expMoments_iff.1 hV) (expMoments_iff.1 hW) oV oW
    (smoothInt_cpx sV.1 sV.2) (smoothInt_cpx sW.1 sW.2) hA hB hAB h

/-- **Theorem A.2** for Theorem 1.8, and for Theorem 11.1 (3): the condition (A.1) is added. -/
theorem change_iff_eigen (𝒞 : (ℝ → ℝ) → Prop) (h𝒞 : IsClass 𝒞) (V : ℝ → ℝ) (hV : 𝒞 V)
    (A B : Multiset ℂ) (hA : ∀ z, A.count z ≤ res V z) (hB : ∀ b ∈ B, b.im ≠ 0) (sA : SymmFin A)
    (sB : SymmFin B) (hAB : Disjoint A B) :
    ((∃ W : ℝ → ℝ, 𝒞 W ∧ IsChange V W A B) ↔ ChangeCondition V A B ∧ ChangeGap V A B) ∧
    ∀ ε : ℝ, 1 / 2 ≤ ε → ε ≤ 1 → InSobolev ε V →
      ((∃ W : ℝ → ℝ, 𝒞 W ∧ InSobolev ε W ∧ IsChange V W A B) ↔
        ChangeCondition V A B ∧ ChangeGap V A B ∧ powerDiff A B 4 = 0) := by
  exact ⟨change_iff_gap h𝒞 hV hA hB sA sB, fun _ h0 h1 s =>
    sobolev_change_gap h𝒞 h0 h1 hV s hA hB sA sB hAB⟩

end RapidDecay
