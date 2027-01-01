# The exact complexity of stabilizing continuous-time linear systems by open-loop switching

[![Lean formal verification](https://github.com/h-lu/continuous-switching-stabilizability-complexity-public/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/h-lu/continuous-switching-stabilizability-complexity-public/actions/runs/52763126988)

**Formalization scope:** Principal theorems A–C and supporting statements: all 38 selected ordered targets in 12 groups passed official verification. [official run](https://github.com/h-lu/continuous-switching-stabilizability-complexity-public/actions/runs/52763126988).

**Haibo Lu** · Shanghai Institute of Technology · 24 December 2026

[Read the 34-page paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex) · [Reproduce the finite checks](checks/README.md) · [File checksums](SHA256SUMS)



## The problem and why it matters

Given rational square matrices $A_1,\ldots,A_m$, does there exist a single time-dependent matrix signal $A(t)\in\mathrm{conv}\{A_1,\ldots,A_m\}$ for which every solution of $\dot{x}=A(t)x$ decays exponentially? The signal must be chosen independently of the initial state. This is **open-loop switching stabilizability**, not state-feedback stabilization or stability under every switching signal.

A constant stabilizing mixture is easy to describe as a matrix with strictly negative spectral abscissa, but deciding whether such a mixture exists is difficult. Allowing the mixture to vary with time gives a larger design space. The fundamental question is how the computational complexity changes when we allow even very limited time dependence. In [Vlassis and Jungers (2014), *Polytopic uncertainty for linear systems: New and old complexity results*, Conjecture 1](https://doi.org/10.1016/j.sysconle.2014.02.001) ([preprint](https://arxiv.org/abs/1310.1930)), the authors conjectured that their explicit graph-based reduction proves NP-hardness even when the mixture varies in time. They had not established the equivalence between stabilizability by constant and time-varying mixtures on that family.

## Main results

### A. A precise solution to the graph-matrix conjecture

For the graph family in equation (1.2), let $\alpha(G)$ be the independence number and $b=1/(j-1)$, where $j$ is the target independent-set size. The optimal growth exponent is

$$
\lambda = \frac{-1-b+\sqrt{(1-b)^2+4/\alpha(G)}}{2}.
$$

A constant mixture uniform on a maximum independent set attains it in the convex hull. A stabilizing signal exists exactly when $\alpha(G)\ge j$. This establishes the conjectured reduction, proves NP-completeness on this family, and gives a pointwise trajectory comparison rather than just a decision procedure.

### B. One piece versus two pieces per period

For rational data, deciding if one constant convexified piece can stabilize the system is complete for the existential theory of the reals ($\exists\mathbb{R}$). It is polynomial-time decidable when either the dimension or the number of matrices is fixed.

Allowing at most two independently selected convexified pieces per period changes the decision problem fundamentally: it becomes $\Sigma^0_1$-complete (computably enumerable but undecidable). This holds with both the dimension and list length fixed, strictly Metzler generators with spectral abscissa zero, and all but one generator fixed and commuting. It holds for each fixed bound on the number of pieces of at least two.

### C. Unrestricted switching in low dimension

For a fixed finite list length, the free-switching stabilization problem is $\Sigma^0_1$-complete in dimension five; the rational generators can be chosen as projections minus identity, preserving an explicit proper cone, with only one rank-one projection depending on the input. In dimension six the construction gives strictly Metzler generators. These undecidability reductions also persist with fixed positive minimum dwell or fixed sampling as specified in Theorem C.

A separate five-dimensional construction makes even a strict promised gap (optimal exponent at most −1 versus exactly 1) undecidable. Conversely, in dimension two free-switching stabilizability has a polynomial-time test. The least dimension of undecidability for general rational lists is therefore between three and five; the cases of dimensions three and four and the two-mode threshold remain open.

## Reading route and evidence

Read Theorem A and its pointwise comparison in Section 3 for the direct connection to the classical conjecture. Sections 4–5 prove the one-piece versus two-piece complexity boundary. Sections 7–9 explain the arithmetic encoding and the five-dimensional continuous-flow projection construction. Section 6 gives the planar decision algorithm. Appendix B gives reproducible rational polygon inequalities.

The paper proves the universal mathematical claims. The accompanying Python checks independently replay finite algebraic identities, arithmetic encodings, and rational polygon certificates; they are not a substitute for the full infinite-word proof. The final manuscript has undergone three rounds of independent review and an unchanged final author read. The principal and selected supporting Lean formalization is verified as described below; no Palomar registry acceptance is claimed.

## Licenses and attribution

The article and explanatory text are released under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original Python code is under [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0). References and third-party materials retain their respective rights. The paper includes the author's AI-use disclosure.

## Lean formalization

All 38 ordered targets in the [12-group formalization](formalization/README.md), including the principal theorems A, B and C, have positive local proof evidence under the reviewed statement freeze. The four Choice targets were replayed after correcting the grouping of the condition $k\ge 2$ in the formal statement of Theorem B; the original paper is unchanged. The other 34 targets retain their verified historical local proofs. The [target register](formalization/TARGETS.tsv) lists exact statements and evidence scope. The public workflow and dynamic badge report separate protected official CI status; no registry registration is asserted. See [license scope](LICENSE-SCOPE.md).
