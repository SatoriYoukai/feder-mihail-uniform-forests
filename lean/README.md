# A finite counterexample to Kahn and Neiman, Conjecture 15(c)

The theorem [MatroidFM.counterexample](MatroidFM.lean) gives a matroid on sixty elements, unit positive real weights, an increasing event and the strict reverse of the Feder–Mihail inequality at every element. [MatroidFM.covariance](MatroidFM.lean) gives the common covariance as −1/181548. The question is on [page 8 of the authors’ manuscript](https://arxiv.org/pdf/0712.3507v3#page=8).

The ground set is the type `Fin 20 × Fin 3`. An edge subset has one column per index in `Fin 20`. Each column records a subset of three possible neighbors. A subset is independent if the sum of the positive parts of column size minus one is at most two, and no pair of neighbors occurs as a column twice. The event is the presence of at least one full column. A column index witnessing the event can depend on the subset.

These are precisely the independent sets of the graphic matroid of the complete bipartite graph with parts of sizes three and twenty. Indeed, after setting aside columns of size at most one, a forest on the three rows and m remaining columns has at most m + 2 edges. Repeated pairs create a four-cycle. Conversely, the only possibilities are no remaining column, a single pair, a single triple, or two distinct pairs forming a path. Reinstating columns of size at most one cannot create a cycle.

Lean verifies the independence axioms directly. Its proof of the negative answer to part (c) is independent of the graph interpretation. The graph interpretation for part (b), the common-weight threshold and the deduction of part (a) via Schubr’s theorem appear in the paper. The formalization covers the unit-weight counterexample to part (c).

## Proof outline

- [Basic](MatroidFM/Basic.lean) defines column words, independence, the event and the incidence relation. [Framework](MatroidFM/Framework.lean) defines the three finite matroid axioms, monotonicity, mass as a sum of products of real weights, and probability by normalization.
- [Bridge](MatroidFM/Bridge.lean) proves that all edge subsets correspond bijectively to column words, with the same sizes. It verifies heredity and monotonicity on all subsets. [Exchange](MatroidFM/Exchange.lean) proves augmentation for every number of columns.
- [Shift](MatroidFM/Shift.lean) characterizes words after prepending a column. [Count](MatroidFM/Count.lean) uses four states, each recording a count and a total size. The induction `Counting.table_spec` proves the recurrence over arbitrary word lengths. The kernel evaluates the table at twenty. The following exact values are the statement of `totals`.

| Family | Count | Sum of sizes |
| --- | ---: | ---: |
| All independent sets | 101429947662336 | 1750285072465920 |
| Independent sets in the event | 5497558138880 | 94832877895680 |

- [Sym](MatroidFM/Sym.lean) gives equal incidence counts for every edge within each family by row and column swaps. Summing incidences gives the last column above.
- [Proof](MatroidFM/Proof.lean) transfers counts and augmentation to finite sets, verifies the axioms and derives the exact covariance from the counts. [MatroidFM.lean](MatroidFM.lean) assembles the final result and explicitly verifies positivity of the normalizing mass.

## Rebuilding

The toolchain is Lean 4.33.1. The [Lake configuration](lakefile.toml) fixes Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`. The [manifest](lake-manifest.json) pins the transitive dependencies. With Elan, Git and GNU Coreutils installed, run the following in this directory. Fetching dependencies for the first time requires network access.

```sh
sha256sum -c SHA256SUMS
lake exe cache get
lake build MatroidFM
lake env lean Audit.lean
```

[Audit](Audit.lean) prints the definitions, theorem signatures and axiom dependencies. The expected axiom list is `propext`, `Classical.choice` and `Quot.sound`.
