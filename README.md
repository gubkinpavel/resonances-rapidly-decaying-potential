# Resonance sets of compactly supported and rapidly decaying potentials

This is a Lean 4 formalization of a description of the resonance sets of Schrödinger operators $`-\frac{d^2}{dx^2}+V`$ on the real line with real potentials $`V\in L^2(\mathbb R)`$ that are compactly supported or satisfy

```math
\int_{\mathbb R}V(x)^2e^{c|x|^{1+\delta}}\,dx\lt\infty
```

for some $`c,\delta\gt0`$.

Let $`f_\pm(x,k)=e^{\pm ikx}(1+o(1))`$, $`x\to\pm\infty`$, be the Jost solutions of $`-f''+Vf=k^2f`$. The resonances of $`V`$ are the zeros in the open lower half-plane, counted with multiplicity, of the entire function

```math
w(k)=f_-(x,k)f_+'(x,k)-f_-'(x,k)f_+(x,k).
```

For both classes the theorems characterize the multisets contained in a resonance set, the full resonance sets, and the possible finite changes of a resonance set. For example, a multiset $`\Lambda`$ in the open lower half-plane is contained in the resonance set of a compactly supported potential without eigenvalues if and only if

```math
\sup_{x\in\mathbb R}\sum_{\lambda\in\Lambda}\frac{|\mathrm{Im}\,\lambda|}{|x-\lambda|^2}\lt\infty,\qquad |\mathrm{Im}\,\lambda|\ge c\log(e+|\lambda|),\quad\lambda\in\Lambda,
```

for some $`c\gt0`$. If $`\Lambda`$ is symmetric about the imaginary axis, it is the whole resonance set of such a potential if and only if it has $`O(r)`$ points in the disc $`|\lambda|\le r`$ and, for some $`m\in\{0,1\}`$ and $`Q\in\mathbb R`$, the function

```math
g(x)=\sum_{\lambda\in\Lambda}\log\Bigl|1-\frac{x^2}{\lambda^2}\Bigr|-2(1-m)\log x+Q,\qquad x\gt0,
```

is nonnegative and $`\int_1^\infty x^2g(x)\,dx\lt\infty`$.

Backus conjectured (Conjecture 1.4 in [the paper](https://arxiv.org/abs/2005.13765)) that the series $`-\sum_\lambda\mathrm{Im}\,\lambda/|\lambda|^2`$ over the resonances converges if and only if $`V`$ has compact support. This holds for the potentials considered here.

The source is the manuscript [Resonance sets of compactly supported and rapidly decaying potentials on the line](rapidly_decaying_potential.pdf). The Lean statements are in [`Challenge.lean`](Challenge.lean), and the proofs are in [`Solution.lean`](Solution.lean) and the library [`RapidDecay/`](RapidDecay).

## Formalized statements

| Manuscript | Lean (`Challenge.lean`) |
|---|---|
| Classes of potentials, Jost solutions and the function $`w`$, Section 1.1 | `class_inclusions`, `existsUnique_jost`, `jostFunction_spec` |
| Eigenvalues as zeros of $`w`$, Section 1.1 and Appendix A | `res_upper` |
| The function $`g`$ and the transmission coefficient, Sections 1.2 and 1.3 | `logPot_transmission`, `logPot_unique` |
| Theorem 1.1 (subsets of resonance sets, compact support) | `subset_compact_iff` |
| Theorem 1.2 (full resonance sets, compact support) | `full_compact_iff` |
| Theorem 1.3 (order of $`w`$ and the resonance-free region) | `order_bounds` |
| Theorem 1.4 (subsets of resonance sets, prescribed decay) | `subset_decay_iff`, `subset_decay_continuous` |
| Theorem 1.5 (full resonance sets, prescribed decay) | `full_decay_iff` |
| Theorem 1.6 (full resonance sets, Sobolev regularity) | `full_smooth_iff`, `weight_sharp` |
| Theorem 1.7 (restrictions on finite changes) | `rigid`, `rigid_smooth` |
| Theorem 1.8 (criterion for finite changes) | `change_iff`, `change_spec` |
| Corollary 1.9 (replacement of one pair) | `change_pair` |
| Theorem 1.10 (Backus' conjecture and compact support) | `compactSupport_tfae`, `backus` |
| Equivalences for $`w`$ of finite order, Section 1.5 | `expType_tfae` |
| Proposition 4.2 (convergence exponent) | `convExponent_eq_order` |
| Examples, Section 6.1 | `exists_order`, `exists_order_one` |
| Proposition 6.1 (sharpness of the resonance-free region) | `strip_sharp` |
| Lemma 8.2 (symmetric factorization) | `symmetric_factorization` |
| Proposition 9.4 (criterion in terms of derivatives) | `full_decay_iff_deriv` |
| Proposition 10.5 (length of the support and regularity) | `compact_more` |
| Theorem 11.1 (finite changes and Sobolev regularity) | `sobolev_change`, `no_pair_change`, `sobolev_change_iff` |
| Theorem A.1 (eigenvalues allowed) | `rigid_smooth_eigen`; the other parts are included in `order_bounds`, `convExponent_eq_order`, `rigid` and `compactSupport_tfae` |
| Subsets of resonance sets with eigenvalues allowed, Appendix A | `subset_iff_eigen` |
| Theorem A.2 (full sets and finite changes with eigenvalues) | `full_compact_iff_eigen`, `full_decay_iff_eigen`, `full_decay_iff_deriv_eigen`, `full_smooth_iff_eigen`, `change_iff_eigen`; the other parts are included in `compact_more`, `change_spec`, `change_pair` and `sobolev_change` |

In Lean the set `res V` consists of all nonzero zeros of $`w`$, including the zeros $`i\kappa`$ that correspond to the eigenvalues $`-\kappa^2`$. The examples of Section 6 are stated as existence results, and the potentials constructed in Lean differ from those in the manuscript. The identification of resonances with the poles of the resolvent is not formalized. The other omissions are listed in [`formalization.yaml`](formalization.yaml).

No theorem from the literature is assumed. In particular, for Theorem 1.1 the interpolation problem is solved directly on the line, while the manuscript uses a theorem on the half-line and a Darboux transformation. The differences between the proofs are listed in [`formalization.yaml`](formalization.yaml). The parts of the library on direct and inverse scattering are adapted from the [formalization](https://github.com/gubkinpavel/resonances-decaying-potential) of the companion manuscript.

The repository follows the format of the [Palomar registry](https://submit.palomar-registry.org/).

## AI statement

The formalization was generated by an AI agent, Claude Code (Claude Opus 5.6), from the manuscript and the instructions supplied by the human author. The agent wrote the blueprint in `blueprint/`, the Lean library, `Challenge.lean`, `Solution.lean`, the metadata and this README. The Lean statements have not yet been checked against the manuscript by a human.

## Human author

Pavel Gubkin.
