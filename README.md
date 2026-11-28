# Six C145 v0.7 results in Lean

This project accompanies Mark Gladden's [C145 v0.7 manuscript](paper/C145_v0.7.pdf).
One [Comparator configuration](comparator-combined.json) checks the following six declarations.

| Result | Scope |
|---|---|
| Theorem 3 (§2.2, p. 3 and §4, pp. 4–5) | One through five source vertices, with any finite admissible cyclic competitor. The statement supplies actual local C² responses and identifies the generator, Laplacian and signed port from terminal jets. |
| Theorem 8 (§6.1, p. 7) | Joint quadratic-Krylov signature separation, nonground band and strict contraction in a genuine oriented source frame. Actual local C² responses and frame existence are included. |
| Explicit six-vertex source (§10, pp. 10–11) | Literal weights and signed port at decay one, with actual responses continuous at zero. Equality of the full weight matrices additionally requires zero competitor diagonal. |
| Lemma 6 (§5, p. 6) | Slice control of physical multiplication-tensor differences with a common unit and certified signature gap. |
| Lemma 9 (§7, p. 8) | Exact ideal positive-grid kernel on the symmetric ground-zero space, with 2N−1 positive, distinct nodes on each axis. |
| Theorem 10 (§7, p. 8) | Stability and attained positive least gain at exact fixed calibration with the kernel-bundle bound and strict contraction. |

The broader rooted-six claim, the nullity-dimension count, the sharper
criterion and the finite-data size-cap corollary retain their analytic scope.
The separate [registered Theorem 1](https://palomar-registry.org/entry?id=PALOMAR-2026-11-26-000058&version=1)
covers the original graph result under its own source criterion.

Build the Solution and audit with `lake build SolutionCombined AuditCombined`.
The standalone Challenge has six deliberate proof holes. Run the comparison
in an isolated checkout with `lake comparator --config comparator-combined.json`.

The Lean code and included PDF use [Apache-2.0](LICENSE). Mark Gladden is
the responsible maintainer. See [NOTICE](NOTICE) and the
[formalization metadata](formalization.yaml) for source and AI attribution.
