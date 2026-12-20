# The Feder–Mihail property fails for uniform forests of complete bipartite graphs

Siyuan Li

The [paper](main.pdf) and [LaTeX source](main.tex) give a counterexample to
[Kahn and Neiman, Conjecture 15](https://arxiv.org/pdf/0712.3507v3#page=8).
Choose uniformly from all acyclic edge sets of the complete bipartite graph
$K_{3,20}$. Let $A$ be the event that at least one vertex on the side of size
twenty has all three of its incident edges. It is increasing, yet for each
of the sixty edges $e$,

$$
\Pr(A,\ e\in X)-\Pr(A)\Pr(e\in X)=-\frac{1}{181548}.
$$

## Proof and scope

There are two ways to connect all three vertices on the smaller side. A single
vertex on the larger side can take all three edges, or two vertices can each
take a different pair. Counting these possibilities and the disconnected
forests shows that conditioning on $A$ lowers the mean number of edges by
$1/164$. Symmetry distributes the change equally among all sixty edges.

This gives self-contained negative answers to parts (b) and (c) for forests
and matroid independent sets. The paper also determines the exact range of
common weights for this event on $K_{3,k}$.

The deduction for part (a) uses [Schubr’s three-terminal theorem, edition 15,
Theorem 1.1](https://doi.org/10.5281/zenodo.25313022) to show that the same
law is Rayleigh. This preprint supplies the two-edge inequality at arbitrary
positive edge weights. The paper treats conditioning by taking limits.
The example leaves the question of negative association open.

## Verification

The [Lean 4 project](lean/README.md) proves the unit-weight counterexample
to part (c) directly from the finite independence axioms. Its main results
are [MatroidFM.counterexample and MatroidFM.covariance](lean/MatroidFM.lean).
The graph interpretation, the common-weight calculation and the Rayleigh
corollary lie outside the formalization.

To check the supplied files and rebuild, use GNU Coreutils, pdfLaTeX with
the AMS packages, geometry and hyperref, Elan and Git. Initial dependency
downloads require network access.

~~~sh
sha256sum -c SHA256SUMS
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
cd lean
sha256sum -c SHA256SUMS
lake exe cache get
lake build MatroidFM
lake env lean Audit.lean
~~~

A rebuilt PDF may differ in metadata. The [audit](lean/Audit.lean) prints
the definitions, principal theorem signatures and their axiom dependencies.

## Disclosure

Siyuan Li set the research goals and acceptance criteria.
OpenAI Codex with GPT models developed the proofs in this paper,
wrote the manuscript and the Lean code, and conducted the internal reviews.
There has been no independent human verification.
