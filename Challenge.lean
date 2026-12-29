module

public import Mathlib

/-!
# Resonance sets of compactly supported and rapidly decaying potentials on the line

Statements of the main results of `rapidly_decaying_potential.tex` ("Resonance sets of compactly
supported and rapidly decaying potentials on the line", P. Gubkin).

The resonances of `-d²/dx² + V` are the zeros of the Jost function `w(k) = W(f₋(·,k), f₊(·,k))` in the
open lower half-plane. For real potentials that are compactly supported (`CompactClass`) or satisfy
`∫ V² e^{c|x|^{1+δ}} < ∞` for some `c > 0` (`DecayClass δ`) the theorems describe

* the multisets contained in a resonance set (`subset_compact_iff`, `subset_decay_iff`),
* the full resonance sets (`full_compact_iff`, `full_decay_iff`, `full_smooth_iff`),
* the possible finite changes of a resonance set (`rigid`, `change_iff`, `change_pair`),
* compactness of the support in terms of the resonances (`compactSupport_tfae`, `backus`).

Multisets in `ℂ` are represented by their multiplicity functions `S : ℂ → ℕ`, so that `S ≤ S'` is
inclusion; finite multisets that are added or removed are of type `Multiset ℂ`. Potentials are
functions `ℝ → ℝ`, and conditions on them are imposed almost everywhere.
-/

@[expose] public section

noncomputable section

open scoped ENNReal ComplexConjugate
open MeasureTheory Filter Topology Complex

namespace RapidDecay

/-! ### Classes of potentials -/

/-- `ρ_δ = 1 + 1/δ`. -/
def rho (δ : ℝ) : ℝ := 1 + 1 / δ

/-- `V` vanishes almost everywhere outside a bounded interval. -/
def EssCompactSupport (V : ℝ → ℝ) : Prop := ∃ R : ℝ, ∀ᵐ x : ℝ, R ≤ |x| → V x = 0

/-- The class `𝒦` of compactly supported potentials in `L²(ℝ)`. -/
def CompactClass (V : ℝ → ℝ) : Prop := MemLp V 2 ∧ EssCompactSupport V

/-- The class `𝒲_δ`, (1.3): `V ∈ L²(ℝ)` and `∫ V(x)² e^{c|x|^{1+δ}} dx < ∞` for some `c > 0`. -/
def DecayClass (δ : ℝ) (V : ℝ → ℝ) : Prop :=
  MemLp V 2 ∧ ∃ c : ℝ, 0 < c ∧ Integrable fun x : ℝ => V x ^ 2 * Real.exp (c * |x| ^ (1 + δ))

/-- `𝒞` is one of the classes `𝒦`, `𝒲_δ`. -/
def IsClass (𝒞 : (ℝ → ℝ) → Prop) : Prop := 𝒞 = CompactClass ∨ ∃ δ : ℝ, 0 < δ ∧ 𝒞 = DecayClass δ

/-- Condition (1.5): `∫ |V(t)| e^{v|t|} dt < ∞` for every `v > 0`. -/
def ExpMoments (V : ℝ → ℝ) : Prop :=
  ∀ v : ℝ, 0 < v → Integrable fun t : ℝ => V t * Real.exp (v * |t|)

/-- The pointwise bound (1.4), `|V(x)| ≤ C exp(-ν|x|^{1+δ})` for `|x| ≥ x₀`, with `C, ν, x₀ > 0`. -/
def PointwiseDecay (δ : ℝ) (V : ℝ → ℝ) : Prop :=
  ∃ C ν x₀ : ℝ, 0 < ν ∧ ∀ x : ℝ, x₀ ≤ |x| → |V x| ≤ C * Real.exp (-ν * |x| ^ (1 + δ))

/-- `V ∈ H^ε(ℝ)`: `V ∈ L²(ℝ)` and `∫ (1+ξ²)^ε |V̂(ξ)|² dξ < ∞`, `V̂(ξ) = ∫ V(t) e^{-iξt} dt`. It is used
for `V ∈ L¹(ℝ)` only, where the integral converges. -/
def InSobolev (ε : ℝ) (V : ℝ → ℝ) : Prop :=
  MemLp V 2 ∧ Integrable fun ξ : ℝ =>
    (1 + ξ ^ 2) ^ ε * ‖∫ t : ℝ, (V t : ℂ) * cexp (-I * ξ * t)‖ ^ 2

/-- The length of the convex hull of the essential support of a compactly supported `V`: the least
`L ≥ 0` such that `V = 0` almost everywhere outside an interval of length `L`. -/
def hullLength (V : ℝ → ℝ) : ℝ :=
  sInf {L | 0 ≤ L ∧ ∃ a : ℝ, ∀ᵐ x : ℝ, x ∉ Set.Icc a (a + L) → V x = 0}

/-! ### Jost solutions and resonances -/

/-- `f` solves `-f'' + V f = E f`: it is continuously differentiable and `f'` is an antiderivative
of `(V - E) f`. -/
def IsSolution (V : ℝ → ℝ) (E : ℂ) (f : ℝ → ℂ) : Prop :=
  ContDiff ℝ 1 f ∧ ∀ a b : ℝ, deriv f b - deriv f a = ∫ x in a..b, ((V x : ℂ) - E) * f x

/-- `E` is an eigenvalue of `-d²/dx² + V` in `L²(ℝ)`. -/
def IsEigenvalue (V : ℝ → ℝ) (E : ℝ) : Prop :=
  ∃ f : ℝ → ℂ, f ≠ 0 ∧ IsSolution V E f ∧ MemLp f 2

/-- The operator `-d²/dx² + V` in `L²(ℝ)` has no eigenvalues. -/
def NoEigenvalues (V : ℝ → ℝ) : Prop := ∀ E : ℝ, ¬ IsEigenvalue V E

/-- `f = f₊(·,k)`: the solution of (1.1) with `f(x) = e^{ikx} (1 + o(1))` as `x → +∞`. -/
def IsJostPlus (V : ℝ → ℝ) (k : ℂ) (f : ℝ → ℂ) : Prop :=
  IsSolution V (k ^ 2) f ∧ Tendsto (fun x : ℝ => f x * cexp (-I * k * x)) atTop (𝓝 1)

/-- `f = f₋(·,k)`: the solution of (1.1) with `f(x) = e^{-ikx} (1 + o(1))` as `x → -∞`. -/
def IsJostMinus (V : ℝ → ℝ) (k : ℂ) (f : ℝ → ℂ) : Prop :=
  IsSolution V (k ^ 2) f ∧ Tendsto (fun x : ℝ => f x * cexp (I * k * x)) atBot (𝓝 1)

/-- The Wronskian `W(u,v) = u v' - u' v` at the point `0`. For two solutions of the same equation
it does not depend on the point. -/
def wronskian (u v : ℝ → ℂ) : ℂ := u 0 * deriv v 0 - deriv u 0 * v 0

/-- `w` is the Jost function of `V`: the entire function with `w(k) = W(f₋(·,k), f₊(·,k))` for
`Im k ≥ 0`, where the Jost solutions are determined by their asymptotics. -/
def IsJostFunction (V : ℝ → ℝ) (w : ℂ → ℂ) : Prop :=
  Differentiable ℂ w ∧ ∀ k : ℂ, 0 ≤ k.im → ∃ fm fp : ℝ → ℂ,
    IsJostMinus V k fm ∧ IsJostPlus V k fp ∧ w k = wronskian fm fp

/-- The Jost function `w_V`. By `jostFunction_spec` there is exactly one function with the defining
property if `V` satisfies (1.5), so the choice is immaterial. -/
def jostFunction (V : ℝ → ℝ) : ℂ → ℂ := Classical.epsilon (IsJostFunction V)

/-- The multiset `Res(V)` of the nonzero zeros of the Jost function. If there are no eigenvalues, all
of them lie in the open lower half-plane; otherwise the points `iκ` with the eigenvalues `-κ²` are
included, as in Appendix A. The multiplicities are finite by `jostFunction_spec`. -/
def res (V : ℝ → ℝ) (k : ℂ) : ℕ := if k = 0 then 0 else (analyticOrderAt (jostFunction V) k).toNat

/-- The part `Λ₋ = Res(V) ∩ ℂ₋`. -/
def resLow (V : ℝ → ℝ) (k : ℂ) : ℕ := if k.im < 0 then res V k else 0

/-- `ord₀ w_V`. -/
def ordZero (V : ℝ → ℝ) : ℕ := (analyticOrderAt (jostFunction V) 0).toNat

/-! ### Multisets -/

/-- The multiset `S` lies in the open lower half-plane. -/
def InLowerHalfPlane (S : ℂ → ℕ) : Prop := ∀ z : ℂ, S z ≠ 0 → z.im < 0

/-- The multiset `S` is invariant under `λ ↦ -λ̄`. -/
def IsSymmetric (S : ℂ → ℕ) : Prop := ∀ z : ℂ, S (-conj z) = S z

/-- The number of points of `S` in the set `A`, with multiplicities. -/
def countIn (S : ℂ → ℕ) (A : Set ℂ) : ℝ≥0∞ := ∑' z : A, (S z : ℝ≥0∞)

/-- `n_S(r) = O(r^a)` as `r → ∞`, where `n_S(r) = #{λ ∈ S : |λ| ≤ r}`. Since `n_S` is monotone, one
may take all `r ≥ 1`. -/
def DiscGrowth (S : ℂ → ℕ) (a : ℝ) : Prop :=
  ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r → countIn S {z | ‖z‖ ≤ r} ≤ ENNReal.ofReal (C * r ^ a)

/-- `N_S(Y) ≤ C Y^a` for `Y ≥ 1`, where `N_S(Y) = sup_x #{λ ∈ S : |Re λ - x| ≤ Y, |Im λ| ≤ Y}`. -/
def RectGrowth (S : ℂ → ℕ) (a : ℝ) : Prop :=
  ∃ C : ℝ, ∀ Y : ℝ, 1 ≤ Y → ∀ x : ℝ,
    countIn S {z | |z.re - x| ≤ Y ∧ |z.im| ≤ Y} ≤ ENNReal.ofReal (C * Y ^ a)

/-- `|Im λ| ≥ c log^a(e + |λ|)` on `S` for some `c > 0`: conditions (1.7), `a = 1`, and (1.11). -/
def LogDepth (S : ℂ → ℕ) (a : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ z : ℂ, S z ≠ 0 → c * Real.log (Real.exp 1 + ‖z‖) ^ a ≤ |z.im|

/-- Condition (1.6): `sup_x ∑_{λ ∈ S} |Im λ| / |x - λ|² < ∞`. -/
def PoissonBounded (S : ℂ → ℕ) : Prop :=
  ⨆ x : ℝ, ∑' z : ℂ, (S z : ℝ≥0∞) * ENNReal.ofReal (|z.im| / ‖(x : ℂ) - z‖ ^ 2) < ⊤

/-- The convergence exponent `ρ(S) = inf {a > 0 : ∑_{λ ∈ S} |λ|^{-a} < ∞}`, with `inf ∅ = ∞`. -/
def convExponent (S : ℂ → ℕ) : EReal :=
  sInf ((fun a : ℝ => (a : EReal)) '' {a | 0 < a ∧ Summable fun z : ℂ => (S z : ℝ) * ‖z‖ ^ (-a)})

/-! ### Entire functions -/

/-- The order `limsup log log (e + max_{|k| = r} |F(k)|) / log r` of an entire function. -/
def entireOrder (F : ℂ → ℂ) : EReal :=
  limsup (fun r : ℝ => ((Real.log (Real.log (Real.exp 1 +
    sSup ((fun z => ‖F z‖) '' Metric.sphere 0 r))) / Real.log r : ℝ) : EReal)) atTop

/-- `F` has (finite) exponential type. -/
def ExpType (F : ℂ → ℂ) : Prop := ∃ C A : ℝ, ∀ k : ℂ, ‖F k‖ ≤ C * Real.exp (A * ‖k‖)

/-- The function `g` in (1.14), and in (1.8) for `q = 0`:
`g(x) = ∑_{λ ∈ S} (log|1 - x²/λ²| + ∑_{j=1}^q (x^{2j}/j) Re λ^{-2j}) + Q(x²) - 2(1-m) log x`. In the
theorems a growth condition on `S` makes the series absolutely convergent. -/
def logPot (S : ℂ → ℕ) (q m : ℕ) (Q : Polynomial ℝ) (x : ℝ) : ℝ :=
  ∑' z : ℂ, (S z : ℝ) * (Real.log ‖1 - (x : ℂ) ^ 2 / z ^ 2‖ +
    ∑ j ∈ Finset.Icc 1 q, x ^ (2 * j) / j * ((z ^ (2 * j))⁻¹).re) +
  Q.eval (x ^ 2) - 2 * (1 - (m : ℝ)) * Real.log x

/-- The parameters `m ∈ {0,1}` and `Q`, `deg Q ≤ q`, are admissible with the weight `h`: `g(x) ≥ 0`
for `x > 0` and `∫_1^∞ h(x) g(x) dx < ∞`. -/
def Admissible (S : ℂ → ℕ) (q m : ℕ) (Q : Polynomial ℝ) (h : ℝ → ℝ) : Prop :=
  m ≤ 1 ∧ Q.natDegree ≤ q ∧ (∀ x : ℝ, 0 < x → 0 ≤ logPot S q m Q x) ∧
    IntegrableOn (fun x => h x * logPot S q m Q x) (Set.Ioi 1)

/-- The entire function (8.1), `𝒰(k) = 4 k^{2m} e^{Q(k²)} ∏_{λ ∈ S} E_q(k²/λ²)`, with the primary
factors `E_q(v) = (1 - v) exp(∑_{j=1}^q v^j/j)`; `𝒰(x) = 4x² e^{g(x)}` for `x > 0`. -/
def calU (S : ℂ → ℕ) (q m : ℕ) (Q : Polynomial ℝ) (k : ℂ) : ℂ :=
  4 * k ^ (2 * m) * cexp (Polynomial.aeval (k ^ 2) Q) *
    ∏' z : ℂ, ((1 - k ^ 2 / z ^ 2) *
      cexp (∑ j ∈ Finset.Icc 1 q, (k ^ 2 / z ^ 2) ^ j / j)) ^ S z

/-- The bounds (1.16) on the sums of inverse powers: for some `C > 0` and all `n > max(3, ρ_δ)`,
`∫_{e^n}^∞ x² |Re ∑_{λ ∈ S} (x-λ)^{-n}| dx ≤ (C n^{-1/ρ_δ})^n`. -/
def PowerSumBounds (δ : ℝ) (S : ℂ → ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 < n → rho δ < n →
    ∫⁻ x in Set.Ioi (Real.exp n),
      ENNReal.ofReal (x ^ 2 * |(∑' z : ℂ, (S z : ℂ) / ((x : ℂ) - z) ^ n).re|) ≤
        ENNReal.ofReal ((C / (n : ℝ) ^ (1 / rho δ)) ^ n)

/-- The bounds (9.7) on the derivatives of `ℋ(k) = 𝒰(k) - 4k²` on the real axis:
`∫ |ℋ^{(n)}(x)| dx ≤ C^{n+1} n^{n/(1+δ)}` for all `n ≥ 0`, with `0⁰ = 1`. -/
def DerivBounds (δ : ℝ) (S : ℂ → ℕ) (q m : ℕ) (Q : Polynomial ℝ) : Prop :=
  ∃ C : ℝ, ∀ n : ℕ,
    Integrable (iteratedDeriv n fun x : ℝ => calU S q m Q x - 4 * (x : ℂ) ^ 2) ∧
    ∫ x : ℝ, ‖iteratedDeriv n (fun x : ℝ => calU S q m Q x - 4 * (x : ℂ) ^ 2) x‖ ≤
      C ^ (n + 1) * (n : ℝ) ^ ((n : ℝ) / (1 + δ))

/-! ### Finite changes -/

/-- The finite multiset `A` is invariant under `λ ↦ -λ̄`. -/
def SymmFin (A : Multiset ℂ) : Prop := A.map (fun z => -conj z) = A

/-- `Res(W) ⊔ A = Res(V) ⊔ B`. If `A` and `B` have no common points, this means that
`A ⊂ Res(V)` and `Res(W) = (Res(V) ∖ A) ⊔ B`. -/
def IsChange (V W : ℝ → ℝ) (A B : Multiset ℂ) : Prop :=
  ∀ z : ℂ, res W z + A.count z = res V z + B.count z

/-- `R(k) = k^{#A-#B} ∏_{b ∈ B} (k-b) / ∏_{a ∈ A} (k-a)`. -/
def changeR (A B : Multiset ℂ) (k : ℂ) : ℂ :=
  k ^ ((A.card : ℤ) - B.card) * (B.map fun b => k - b).prod / (A.map fun a => k - a).prod

/-- The function (1.20), `ϱ(k) = R(k) R(-k)`. -/
def changeRho (A B : Multiset ℂ) (k : ℂ) : ℂ := changeR A B k * changeR A B (-k)

/-- `∑_{b ∈ B} b^n - ∑_{a ∈ A} a^n`. -/
def powerDiff (A B : Multiset ℂ) (n : ℕ) : ℂ := (B.map (· ^ n)).sum - (A.map (· ^ n)).sum

/-- Conditions (1.21) and (1.22): `m + #A - #B ∈ {0,1}` with `m = ord₀ w_V`, `∑ a² = ∑ b²`, and
`ϱ(x) |w_V(x)|² ≥ 4x²` for `x > 0`. For symmetric multisets `ϱ` is real on `ℝ`. -/
def ChangeCondition (V : ℝ → ℝ) (A B : Multiset ℂ) : Prop :=
  ((ordZero V : ℤ) + A.card - B.card = 0 ∨ (ordZero V : ℤ) + A.card - B.card = 1) ∧
    powerDiff A B 2 = 0 ∧
    ∀ x : ℝ, 0 < x → 4 * x ^ 2 ≤ (changeRho A B x).re * ‖jostFunction V x‖ ^ 2

/-! ### Eigenvalues -/

/-- The multiset `S ⊔ {iκ : κ ∈ K}`. -/
def addEigen (S : ℂ → ℕ) (K : Finset ℝ) (z : ℂ) : ℕ :=
  S z + if z.re = 0 ∧ z.im ∈ K then 1 else 0

/-- Between any two neighbouring points `κ' < κ` of `K` there is `y` with the property `P`. -/
def Interlaced (K : Finset ℝ) (P : ℝ → Prop) : Prop :=
  ∀ κ' ∈ K, ∀ κ ∈ K, κ' < κ → (∀ t ∈ K, ¬ (κ' < t ∧ t < κ)) → ∃ y : ℝ, κ' < y ∧ y < κ ∧ P y

/-- Condition (10.1): `y ↦ 𝒰(iy) + 4y²` has a root between neighbouring points of `K`. -/
def GapCondition (S : ℂ → ℕ) (K : Finset ℝ) (q m : ℕ) (Q : Polynomial ℝ) : Prop :=
  Interlaced K fun y => calU (addEigen S K) q m Q (y * I) + 4 * (y : ℂ) ^ 2 = 0

/-- Condition (A.1): the points of `(Res(V) ∖ A) ⊔ B` in the open upper half-plane are simple points
`iκ`, and `y ↦ ϱ(iy) 𝒰(iy) + 4y²`, `𝒰(k) = w_V(k) w_V(-k)`, has a root between neighbouring ones. The
poles of `ϱ` are cancelled by the zeros of `𝒰`; the value at such a point is the limit. -/
def ChangeGap (V : ℝ → ℝ) (A B : Multiset ℂ) : Prop :=
  ∃ K : Finset ℝ, (∀ κ ∈ K, 0 < κ) ∧
    (∀ z : ℂ, 0 < z.im →
      res V z + B.count z = A.count z + if z.re = 0 ∧ z.im ∈ K then 1 else 0) ∧
    Interlaced K fun y => Tendsto (fun t : ℝ => changeRho A B (t * I) *
      (jostFunction V (t * I) * jostFunction V (-(t * I))) + 4 * (t : ℂ) ^ 2) (𝓝[≠] y) (𝓝 0)

/-! ### The direct problem -/

/-- `𝒦 ⊂ 𝒲_δ`, and potentials of the class `𝒲_δ` satisfy (1.5). -/
theorem class_inclusions (δ : ℝ) (hδ : 0 < δ) (V : ℝ → ℝ) :
    (CompactClass V → DecayClass δ V) ∧ (DecayClass δ V → ExpMoments V) := by
  sorry

/-- For `Im k ≥ 0` each of the two Jost solutions exists and is determined by its asymptotics. -/
theorem existsUnique_jost (V : ℝ → ℝ) (hV : ExpMoments V) (k : ℂ) (hk : 0 ≤ k.im) :
    (∃! f : ℝ → ℂ, IsJostMinus V k f) ∧ ∃! f : ℝ → ℂ, IsJostPlus V k f := by
  sorry

/-- The Jost function is well defined, its zeros have finite multiplicities, its only possible real
zero is the origin, and this zero is simple. -/
theorem jostFunction_spec (V : ℝ → ℝ) (hV : ExpMoments V) :
    IsJostFunction V (jostFunction V) ∧ (∀ w, IsJostFunction V w → w = jostFunction V) ∧
      (∀ k : ℂ, analyticOrderAt (jostFunction V) k ≠ ⊤) ∧
      (∀ x : ℝ, x ≠ 0 → jostFunction V x ≠ 0) ∧ ordZero V ≤ 1 := by
  sorry

/-- The eigenvalues are the numbers `-κ²`, where `iκ`, `κ > 0`, is a zero of the Jost function; these
are finitely many simple zeros, and there are no other zeros in the open upper half-plane. -/
theorem res_upper (V : ℝ → ℝ) (hV : ExpMoments V) :
    ∃ K : Finset ℝ, (∀ κ ∈ K, 0 < κ) ∧ (∀ E : ℝ, IsEigenvalue V E ↔ ∃ κ ∈ K, E = -κ ^ 2) ∧
      res V = addEigen (resLow V) K := by
  sorry

/-- The function `g` of a resonance set is `-2 log|T|`, where `T(x) = 2ix/w_V(x)` is the transmission
coefficient: `e^{g(x)} = |w_V(x)|² / (4x²)`, with `m = ord₀ w_V` and a suitable `Q`. -/
theorem logPot_transmission (δ : ℝ) (hδ : 0 < δ) (V : ℝ → ℝ) (hV : DecayClass δ V) :
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ ⌊rho δ / 2⌋₊ ∧ ∀ x : ℝ, 0 < x →
      Real.exp (logPot (res V) ⌊rho δ / 2⌋₊ (ordZero V) Q x) =
        ‖jostFunction V x‖ ^ 2 / (4 * x ^ 2) := by
  sorry

/-- For a given multiset there is at most one admissible pair `(m,Q)`. -/
theorem logPot_unique (S : ℂ → ℕ) (q m m' : ℕ) (Q Q' : Polynomial ℝ)
    (h : IntegrableOn (fun x => x ^ 2 * logPot S q m Q x) (Set.Ioi 1))
    (h' : IntegrableOn (fun x => x ^ 2 * logPot S q m' Q' x) (Set.Ioi 1)) : m = m' ∧ Q = Q' := by
  sorry

/-! ### Compactly supported potentials -/

/-- **Theorem 1.1**. A multiset in the open lower half-plane is contained in the resonance set of a
compactly supported potential if and only if (1.6) and (1.7) hold. -/
theorem subset_compact_iff (S : ℂ → ℕ) (hS : InLowerHalfPlane S) :
    (∃ V : ℝ → ℝ, CompactClass V ∧ NoEigenvalues V ∧ S ≤ res V) ↔
      PoissonBounded S ∧ LogDepth S 1 := by
  sorry

/-- **Theorem 1.2**. The full resonance sets of compactly supported potentials. -/
theorem full_compact_iff (S : ℂ → ℕ) (hS : InLowerHalfPlane S) (hsymm : IsSymmetric S) :
    (∃ V : ℝ → ℝ, CompactClass V ∧ NoEigenvalues V ∧ res V = S) ↔
      DiscGrowth S 1 ∧ ∃ m Q, Admissible S 0 m Q fun x => x ^ 2 := by
  sorry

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
  sorry

/-! ### Growth of the Jost function -/

/-- **Theorem 1.3**, with eigenvalues allowed as in **Theorem A.1**. -/
theorem order_bounds (δ : ℝ) (hδ : 0 < δ) (V : ℝ → ℝ) (hV : DecayClass δ V) :
    entireOrder (jostFunction V) ≤ (rho δ : ℝ) ∧ DiscGrowth (resLow V) (rho δ) ∧
      ∃ c C : ℝ, 0 < c ∧ ∀ z : ℂ, resLow V z ≠ 0 → 1 ≤ ‖z‖ →
        c * Real.log ‖z‖ ^ (1 / rho δ) - C ≤ |z.im| := by
  sorry

/-- **Proposition 4.2**, with eigenvalues allowed. If `V ≠ 0` and the Jost function has finite order
`ρ`, then the convergence exponent of the resonances is `ρ ≥ 1`, and `limsup n(r)/r > 0`. -/
theorem convExponent_eq_order (V : ℝ → ℝ) (hV : ExpMoments V) (h0 : ¬ ∀ᵐ x : ℝ, V x = 0)
    (hord : entireOrder (jostFunction V) < ⊤) :
    convExponent (resLow V) = entireOrder (jostFunction V) ∧
      1 ≤ entireOrder (jostFunction V) ∧
      0 < limsup (fun r : ℝ => countIn (resLow V) {z | ‖z‖ ≤ r} / ENNReal.ofReal r) atTop := by
  sorry

/-- **Section 6.1**. Every order in `[1, ρ_δ]` occurs for continuous potentials of unbounded support
satisfying (1.4). -/
theorem exists_order (δ : ℝ) (hδ : 0 < δ) (ρ : ℝ) (h1 : 1 ≤ ρ) (h2 : ρ ≤ rho δ) :
    ∃ V : ℝ → ℝ, Continuous V ∧ DecayClass δ V ∧ PointwiseDecay δ V ∧ NoEigenvalues V ∧
      ¬ EssCompactSupport V ∧ entireOrder (jostFunction V) = (ρ : ℝ) := by
  sorry

/-- **Section 6.1**. There is a continuous potential of unbounded support, `O(exp(-c e^{2|x|}))`, whose
Jost function has order one and infinite type; its resonances have convergence exponent one and
`limsup n(r)/r = ∞`. -/
theorem exists_order_one :
    ∃ V : ℝ → ℝ, Continuous V ∧ NoEigenvalues V ∧ ¬ EssCompactSupport V ∧
      (∃ C c : ℝ, 0 < c ∧ ∀ x : ℝ, |V x| ≤ C * Real.exp (-c * Real.exp (2 * |x|))) ∧
      entireOrder (jostFunction V) = 1 ∧ ¬ ExpType (jostFunction V) ∧ convExponent (res V) = 1 ∧
      limsup (fun r : ℝ => countIn (res V) {z | ‖z‖ ≤ r} / ENNReal.ofReal r) atTop = ⊤ := by
  sorry

/-- **Proposition 6.1**. The exponent `1/ρ_δ` in Theorem 1.3 is sharp: formula (6.4), with
`d_δ = 2π/ρ_δ`. -/
theorem strip_sharp (δ : ℝ) (hδ : 0 < δ) (N : ℕ) (hN : 4 ≤ N) :
    ∃ V : ℝ → ℝ, Continuous V ∧ DecayClass δ V ∧ NoEigenvalues V ∧
      (∀ ν : ℝ, ν < 2 ^ (1 + δ) / ((1 + δ) * (2 * Real.pi) ^ δ) →
        ∃ C : ℝ, ∀ x : ℝ, |V x| ≤ C * Real.exp (-ν * |x| ^ (1 + δ))) ∧
      liminf (fun z : ℂ => ((|z.im| / Real.log ‖z‖ ^ (1 / rho δ) : ℝ) : EReal))
        (Bornology.cobounded ℂ ⊓ 𝓟 {z | res V z ≠ 0}) =
          (((N / (2 * Real.pi / rho δ)) ^ (1 / rho δ) : ℝ) : EReal) := by
  sorry

/-! ### Potentials with prescribed decay -/

/-- **Theorem 1.4**. A multiset in the open lower half-plane is contained in the resonance set of a
potential of the class `𝒲_δ` if and only if (1.11) and (1.12) hold. -/
theorem subset_decay_iff (δ : ℝ) (hδ : 0 < δ) (S : ℂ → ℕ) (hS : InLowerHalfPlane S) :
    (∃ V : ℝ → ℝ, DecayClass δ V ∧ NoEigenvalues V ∧ S ≤ res V) ↔
      LogDepth S (1 / rho δ) ∧ RectGrowth S (rho δ) := by
  sorry

/-- **Theorem 1.4**, last assertion: the potential can be chosen continuous and satisfying (1.4). -/
theorem subset_decay_continuous (δ : ℝ) (hδ : 0 < δ) (S : ℂ → ℕ) (hS : InLowerHalfPlane S)
    (h1 : LogDepth S (1 / rho δ)) (h2 : RectGrowth S (rho δ)) :
    ∃ V : ℝ → ℝ, Continuous V ∧ DecayClass δ V ∧ PointwiseDecay δ V ∧ NoEigenvalues V ∧
      S ≤ res V := by
  sorry

/-- **Theorem 1.5**. The full resonance sets of the class `𝒲_δ`. -/
theorem full_decay_iff (δ : ℝ) (hδ : 0 < δ) (S : ℂ → ℕ) (hS : InLowerHalfPlane S)
    (hsymm : IsSymmetric S) :
    (∃ V : ℝ → ℝ, DecayClass δ V ∧ NoEigenvalues V ∧ res V = S) ↔
      RectGrowth S (rho δ) ∧ (∃ m Q, Admissible S ⌊rho δ / 2⌋₊ m Q fun x => x ^ 2) ∧
        PowerSumBounds δ S := by
  sorry

/-- **Proposition 9.4**. A criterion in terms of the derivatives of one entire function. -/
theorem full_decay_iff_deriv (δ : ℝ) (hδ : 0 < δ) (S : ℂ → ℕ) (hS : InLowerHalfPlane S)
    (hsymm : IsSymmetric S) :
    (∃ V : ℝ → ℝ, DecayClass δ V ∧ NoEigenvalues V ∧ res V = S) ↔
      DiscGrowth S (rho δ) ∧ ∃ m Q, m ≤ 1 ∧ Q.natDegree ≤ ⌊rho δ / 2⌋₊ ∧
        (∀ x : ℝ, 0 < x → 0 ≤ logPot S ⌊rho δ / 2⌋₊ m Q x) ∧
        DerivBounds δ S ⌊rho δ / 2⌋₊ m Q := by
  sorry

/-- **Theorem 1.6**, criterion for potentials of the class `𝒲_δ ∩ H^ε(ℝ)`, `0 < ε ≤ 1`. -/
theorem full_smooth_iff (δ : ℝ) (hδ : 0 < δ) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) (S : ℂ → ℕ)
    (hS : InLowerHalfPlane S) (hsymm : IsSymmetric S) :
    (∃ V : ℝ → ℝ, DecayClass δ V ∧ InSobolev ε V ∧ NoEigenvalues V ∧ res V = S) ↔
      RectGrowth S (rho δ) ∧
        ∃ m Q, Admissible S ⌊rho δ / 2⌋₊ m Q fun x => x ^ (2 + 2 * ε) := by
  sorry

/-- **Theorem 1.6**, second part: the weights `x² exp(log^γ(2+x))`, `0 ≤ γ < 1`, do not suffice even
for realization in `𝒲_δ`. -/
theorem weight_sharp (δ : ℝ) (hδ : 0 < δ) (γ : ℝ) (hγ : 0 ≤ γ) (hγ' : γ < 1) :
    ∃ S : ℂ → ℕ, InLowerHalfPlane S ∧ IsSymmetric S ∧ RectGrowth S (rho δ) ∧
      (∃ m Q, Admissible S ⌊rho δ / 2⌋₊ m Q
        fun x => x ^ 2 * Real.exp (Real.log (2 + x) ^ γ)) ∧
      ¬ ∃ V : ℝ → ℝ, DecayClass δ V ∧ res V = S := by
  sorry

/-- **Lemma 8.2**. A symmetric factorization of even entire functions that are nonnegative on `ℝ`,
with an absolute constant. -/
theorem symmetric_factorization :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℂ → ℂ, Differentiable ℂ H → (∀ z, H (-z) = H z) →
      (∀ x : ℝ, (H x).im = 0 ∧ 0 ≤ (H x).re) →
      ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧ (∀ z, Z (-conj z) = conj (Z z)) ∧
        (∀ z, Z z * Z (-z) = H z) ∧
        ∀ z : ℂ, ‖Z z‖ ^ 2 ≤ C * (2 + |z.im|) ^ C *
          sSup ((fun ζ => ‖H ζ‖) '' Metric.closedBall z 1) := by
  sorry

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
  sorry

/-- **Theorem 1.7**, last assertion: no finite changes are possible for smooth potentials with
integrable derivatives. -/
theorem rigid_smooth (V W : ℝ → ℝ) (hV : ExpMoments V) (hW : ExpMoments W)
    (oV : entireOrder (jostFunction V) < ⊤) (oW : entireOrder (jostFunction W) < ⊤)
    (sV : ContDiff ℝ (⊤ : ℕ∞) V ∧ ∀ j : ℕ, Integrable (iteratedDeriv j V))
    (sW : ContDiff ℝ (⊤ : ℕ∞) W ∧ ∀ j : ℕ, Integrable (iteratedDeriv j W))
    (eV : NoEigenvalues V) (eW : NoEigenvalues W)
    (A B : Multiset ℂ) (hA : 0 ∉ A) (hB : 0 ∉ B) (h : IsChange V W A B) : A = B := by
  sorry

/-- **Theorem 1.8**, criterion. The new potential has no eigenvalues, since its resonance set lies
in the lower half-plane. -/
theorem change_iff (𝒞 : (ℝ → ℝ) → Prop) (h𝒞 : IsClass 𝒞) (V : ℝ → ℝ) (hV : 𝒞 V)
    (eV : NoEigenvalues V) (A B : Multiset ℂ) (hA : ∀ z, A.count z ≤ res V z)
    (hB : ∀ b ∈ B, b.im < 0) (sA : SymmFin A) (sB : SymmFin B) (hAB : Disjoint A B) :
    (∃ W : ℝ → ℝ, 𝒞 W ∧ IsChange V W A B) ↔ ChangeCondition V A B := by
  sorry

/-- **Theorem 1.8**, the new Jost function and, for compact support, the convex hull of the support.
Eigenvalues are allowed. -/
theorem change_spec (𝒞 : (ℝ → ℝ) → Prop) (h𝒞 : IsClass 𝒞) (V W : ℝ → ℝ) (hV : 𝒞 V) (hW : 𝒞 W)
    (A B : Multiset ℂ) (hAB : Disjoint A B) (hB : 0 ∉ B) (h : IsChange V W A B) :
    (∀ k : ℂ, k ≠ 0 → k ∉ A → jostFunction W k = changeR A B k * jostFunction V k) ∧
      (𝒞 = CompactClass → hullLength W = hullLength V) := by
  sorry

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
  sorry

/-- **Theorem 11.1**, parts (1) and (2), with eigenvalues allowed as in **Theorem A.2**. Here
`τ₄ = ∑ b⁴ - ∑ a⁴`, which is real. -/
theorem sobolev_change (𝒞 : (ℝ → ℝ) → Prop) (h𝒞 : IsClass 𝒞) (V W : ℝ → ℝ) (hV : 𝒞 V) (hW : 𝒞 W)
    (A B : Multiset ℂ) (hAB : Disjoint A B) (hB : 0 ∉ B) (h : IsChange V W A B) :
    (powerDiff A B 4).im = 0 ∧
    ((powerDiff A B 4).re < 0 → ¬ InSobolev (1 / 2) W) ∧
    (0 < (powerDiff A B 4).re → ¬ InSobolev (1 / 2) V) ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → InSobolev ε V → InSobolev ε W := by
  sorry

/-- **Theorem 11.1**, part (1), conclusion, with eigenvalues allowed as in **Theorem A.2**: inside
`𝒞 ∩ H^{1/2}(ℝ)` one cannot replace two points of `Res(V) ∩ ℂ₋` by two other points of `ℂ₋`. -/
theorem no_pair_change (𝒞 : (ℝ → ℝ) → Prop) (h𝒞 : IsClass 𝒞) (V W : ℝ → ℝ) (hV : 𝒞 V) (hW : 𝒞 W)
    (sV : InSobolev (1 / 2) V) (sW : InSobolev (1 / 2) W) (A B : Multiset ℂ) (cA : A.card = 2)
    (cB : B.card = 2) (hA : ∀ a ∈ A, a.im < 0) (hB : ∀ b ∈ B, b.im < 0) (hAB : Disjoint A B) :
    ¬ IsChange V W A B := by
  sorry

/-- **Theorem 11.1**, part (3): the changes possible inside `𝒞 ∩ H^ε(ℝ)`, `1/2 ≤ ε ≤ 1`. -/
theorem sobolev_change_iff (𝒞 : (ℝ → ℝ) → Prop) (h𝒞 : IsClass 𝒞) (ε : ℝ) (hε : 1 / 2 ≤ ε)
    (hε' : ε ≤ 1) (V : ℝ → ℝ) (hV : 𝒞 V) (sV : InSobolev ε V) (eV : NoEigenvalues V)
    (A B : Multiset ℂ) (hA : ∀ z, A.count z ≤ res V z) (hB : ∀ b ∈ B, b.im < 0) (sA : SymmFin A)
    (sB : SymmFin B) (hAB : Disjoint A B) :
    (∃ W : ℝ → ℝ, 𝒞 W ∧ InSobolev ε W ∧ IsChange V W A B) ↔
      ChangeCondition V A B ∧ powerDiff A B 4 = 0 := by
  sorry

/-! ### The Blaschke condition and compact support -/

/-- **Theorem 1.10**, with eigenvalues allowed as in **Theorem A.1**. For `V ∈ 𝒲_δ` the Blaschke
condition (1.24), exponential type of the Jost function, compactness of the support and
`n(r) = O(r)` are equivalent. -/
theorem compactSupport_tfae (δ : ℝ) (hδ : 0 < δ) (V : ℝ → ℝ) (hV : DecayClass δ V) :
    List.TFAE [Summable fun k : ℂ => (resLow V k : ℝ) * (|k.im| / (1 + ‖k‖ ^ 2)),
      ExpType (jostFunction V), EssCompactSupport V, DiscGrowth (resLow V) 1] := by
  sorry

/-- Backus' conjecture holds in the classes `𝒲_δ`: the Breit-Wigner series `-∑ Im λ / |λ|²` over the
resonances converges if and only if `V` has compact support. All terms are positive. -/
theorem backus (δ : ℝ) (hδ : 0 < δ) (V : ℝ → ℝ) (hV : DecayClass δ V) :
    (Summable fun k : ℂ => (resLow V k : ℝ) * (-k.im / ‖k‖ ^ 2)) ↔ EssCompactSupport V := by
  sorry

/-- **Section 1.5**, last paragraph: under (1.5) conditions (1), (2) and (4) of Theorem 1.10 are
equivalent whenever the Jost function has finite order. -/
theorem expType_tfae (V : ℝ → ℝ) (hV : ExpMoments V) (hord : entireOrder (jostFunction V) < ⊤) :
    List.TFAE [Summable fun k : ℂ => (resLow V k : ℝ) * (|k.im| / (1 + ‖k‖ ^ 2)),
      ExpType (jostFunction V), DiscGrowth (resLow V) 1] := by
  sorry

/-! ### Potentials with eigenvalues -/

/-- **Appendix A**: Theorems 1.1 and 1.4 hold for `S ⊂ Res(V) ∩ ℂ₋` when eigenvalues are allowed. -/
theorem subset_iff_eigen (S : ℂ → ℕ) (hS : InLowerHalfPlane S) :
    ((∃ V : ℝ → ℝ, CompactClass V ∧ S ≤ res V) ↔ PoissonBounded S ∧ LogDepth S 1) ∧
    ∀ δ : ℝ, 0 < δ → ((∃ V : ℝ → ℝ, DecayClass δ V ∧ S ≤ res V) ↔
      LogDepth S (1 / rho δ) ∧ RectGrowth S (rho δ)) := by
  sorry

/-- **Theorem A.2** for Theorem 1.2: the full sets of zeros `S ⊔ {iκ : κ ∈ K}` for compact support. -/
theorem full_compact_iff_eigen (S : ℂ → ℕ) (hS : InLowerHalfPlane S) (hsymm : IsSymmetric S)
    (K : Finset ℝ) (hK : ∀ κ ∈ K, 0 < κ) :
    (∃ V : ℝ → ℝ, CompactClass V ∧ res V = addEigen S K) ↔
      DiscGrowth (addEigen S K) 1 ∧
        ∃ m Q, Admissible (addEigen S K) 0 m Q (fun x => x ^ 2) ∧ GapCondition S K 0 m Q := by
  sorry

/-- **Theorem A.2** for Theorem 1.5. -/
theorem full_decay_iff_eigen (δ : ℝ) (hδ : 0 < δ) (S : ℂ → ℕ) (hS : InLowerHalfPlane S)
    (hsymm : IsSymmetric S) (K : Finset ℝ) (hK : ∀ κ ∈ K, 0 < κ) :
    (∃ V : ℝ → ℝ, DecayClass δ V ∧ res V = addEigen S K) ↔
      RectGrowth (addEigen S K) (rho δ) ∧
        (∃ m Q, Admissible (addEigen S K) ⌊rho δ / 2⌋₊ m Q (fun x => x ^ 2) ∧
          GapCondition S K ⌊rho δ / 2⌋₊ m Q) ∧
        PowerSumBounds δ (addEigen S K) := by
  sorry

/-- **Theorem A.2** for Proposition 9.4. -/
theorem full_decay_iff_deriv_eigen (δ : ℝ) (hδ : 0 < δ) (S : ℂ → ℕ) (hS : InLowerHalfPlane S)
    (hsymm : IsSymmetric S) (K : Finset ℝ) (hK : ∀ κ ∈ K, 0 < κ) :
    (∃ V : ℝ → ℝ, DecayClass δ V ∧ res V = addEigen S K) ↔
      DiscGrowth (addEigen S K) (rho δ) ∧ ∃ m Q, m ≤ 1 ∧ Q.natDegree ≤ ⌊rho δ / 2⌋₊ ∧
        (∀ x : ℝ, 0 < x → 0 ≤ logPot (addEigen S K) ⌊rho δ / 2⌋₊ m Q x) ∧
        DerivBounds δ (addEigen S K) ⌊rho δ / 2⌋₊ m Q ∧
        GapCondition S K ⌊rho δ / 2⌋₊ m Q := by
  sorry

/-- **Theorem A.2** for the criterion of Theorem 1.6. -/
theorem full_smooth_iff_eigen (δ : ℝ) (hδ : 0 < δ) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1)
    (S : ℂ → ℕ) (hS : InLowerHalfPlane S) (hsymm : IsSymmetric S) (K : Finset ℝ)
    (hK : ∀ κ ∈ K, 0 < κ) :
    (∃ V : ℝ → ℝ, DecayClass δ V ∧ InSobolev ε V ∧ res V = addEigen S K) ↔
      RectGrowth (addEigen S K) (rho δ) ∧
        ∃ m Q, Admissible (addEigen S K) ⌊rho δ / 2⌋₊ m Q (fun x => x ^ (2 + 2 * ε)) ∧
          GapCondition S K ⌊rho δ / 2⌋₊ m Q := by
  sorry

/-- **Theorem A.1**, the smooth case of Theorem 1.7: after cancelling common points, only simple
points of the imaginary axis can be replaced, by their opposites. -/
theorem rigid_smooth_eigen (V W : ℝ → ℝ) (hV : ExpMoments V) (hW : ExpMoments W)
    (oV : entireOrder (jostFunction V) < ⊤) (oW : entireOrder (jostFunction W) < ⊤)
    (sV : ContDiff ℝ (⊤ : ℕ∞) V ∧ ∀ j : ℕ, Integrable (iteratedDeriv j V))
    (sW : ContDiff ℝ (⊤ : ℕ∞) W ∧ ∀ j : ℕ, Integrable (iteratedDeriv j W))
    (A B : Multiset ℂ) (hA : 0 ∉ A) (hB : 0 ∉ B) (hAB : Disjoint A B) (h : IsChange V W A B) :
    (∀ a ∈ A, a.re = 0) ∧ B = A.map (fun a => -a) ∧ A.Nodup := by
  sorry

/-- **Theorem A.2** for Theorem 1.8, and for Theorem 11.1 (3): the condition (A.1) is added. -/
theorem change_iff_eigen (𝒞 : (ℝ → ℝ) → Prop) (h𝒞 : IsClass 𝒞) (V : ℝ → ℝ) (hV : 𝒞 V)
    (A B : Multiset ℂ) (hA : ∀ z, A.count z ≤ res V z) (hB : ∀ b ∈ B, b.im ≠ 0) (sA : SymmFin A)
    (sB : SymmFin B) (hAB : Disjoint A B) :
    ((∃ W : ℝ → ℝ, 𝒞 W ∧ IsChange V W A B) ↔ ChangeCondition V A B ∧ ChangeGap V A B) ∧
    ∀ ε : ℝ, 1 / 2 ≤ ε → ε ≤ 1 → InSobolev ε V →
      ((∃ W : ℝ → ℝ, 𝒞 W ∧ InSobolev ε W ∧ IsChange V W A B) ↔
        ChangeCondition V A B ∧ ChangeGap V A B ∧ powerDiff A B 4 = 0) := by
  sorry

end RapidDecay
