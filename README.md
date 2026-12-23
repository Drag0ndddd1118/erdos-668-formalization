# Erdős Problem #668 — Pure-Mathlib Lean 4 Formalization

Self-contained, first-party, clean-room **Lean 4 (`v4.34.1`)** formalization of the settled extremal 4-point classification and Part (ii) disproof of [**Erdős Problem #668**](https://www.erdosproblems.com/668) ([MathDB `h16ec088a72a`](https://mathdb.com/p/h16ec088a72a/erdos-problem-668-extremal-unit-distance-configurations), [OEIS `A385657`](https://oeis.org/A385657)), depending **solely on Mathlib** (`d13f23b723b8a846827a245b89c10fc7d3f11612`) with zero external packages or vendored modules.

## Mathematical Statement

For a finite set $A \subset \mathbb{R}^2$, let

$$\operatorname{unitDistNum}(A) = \bigl|\bigl\{\{x, y\} \subset A : \|x - y\| = 1\bigr\}\bigr|$$

denote the number of unordered unit-distance pairs in $A$, and let

$$u(n) = \operatorname{maxUnitDistances}(n) = \sup_{|A| = n} \operatorname{unitDistNum}(A)$$

denote the maximum number of unit distances determined by $n$ points in the Euclidean plane. Two subsets $A, B \subset \mathbb{R}^2$ are congruent if $f(A) = B$ for some planar Euclidean isometry $f : \mathbb{R}^2 \simeq_i \mathbb{R}^2$.

Erdős ([Er97f], 1997) asked:
1. *(Part (i), still open)* Does the number of pairwise incongruent $n$-point subsets of $\mathbb{R}^2$ achieving $u(n)$ tend to $\infty$ as $n \to \infty$?
2. *(Part (ii), disproved at $n = 4$)* Is the number of pairwise incongruent $n$-point extremal configurations strictly greater than $1$ for every $n > 3$?

At $n = 4$, $u(4) = 5$ ($K_4$ is not realizable as a planar unit-distance graph), and up to planar Euclidean isometry there is **uniquely one** 4-point extremal configuration: the unit diamond formed by two unit equilateral triangles $abc$ and $bcd$ sharing edge $bc$ with $a \neq d$, which settles Part (ii) negatively.

## Formalized Main Theorems

All declarations match the exact metric-space and isometric-equivalence types of `FormalConjectures/ErdosProblems/90.lean` and `FormalConjectures/ErdosProblems/668.lean`, and are verified in [`Proof.lean`](Proof.lean) with **0 `sorry`, 0 `admit`, 0 warnings (`lake build --wfail`), 0 custom axioms**, and strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`:

| Theorem | Statement |
| :--- | :--- |
| `Erdos668.erdos_668.variants.four_points` | Existence of the canonical 4-point unit diamond $\{a_0, b_0, c_0, d_0\} \subset \mathbb{R}^2$ and equivalence $\operatorname{unitDistNum}(B) = \operatorname{maxUnitDistances}(4) \iff \exists f : \mathbb{R}^2 \simeq_i \mathbb{R}^2,\ f '' \{a_0, b_0, c_0, d_0\} = B$ for every 4-point set $B \subset \mathbb{R}^2$ |
| `Erdos668.erdos_668.parts.ii` | $\neg \forall n > 3,\ \exists A, B \subset \mathbb{R}^2$ with $|A| = |B| = n$, $\operatorname{unitDistNum}(A) = \operatorname{unitDistNum}(B) = \operatorname{maxUnitDistances}(n)$, and $\neg \exists f : \mathbb{R}^2 \simeq_i \mathbb{R}^2,\ f '' A = B$ |
| `Erdos668.maxUnitDistances_four` | $\operatorname{maxUnitDistances}(4) = 5$ (together with exact values $u(0) = 0$, $u(1) = 0$, $u(2) = 1$, $u(3) = 3$) |
| `Erdos668.no_four_mutual_unit_distances` | Non-embeddability of $K_4$ as a planar unit-distance graph in $\mathbb{R}^2$ |
| `Erdos668.alignSegment` | Explicit rigid motion $\mathbb{R}^2 \simeq_i \mathbb{R}^2$ sending $(-1/2, 0) \mapsto b$ and $(1/2, 0) \mapsto c$ for any unit segment $\|b - c\| = 1$ |

## Architecture

- [`Erdos668/Defs.lean`](Erdos668/Defs.lean): Defines `ℝ²` (`EuclideanSpace ℝ (Fin 2)`), `unitDistNum`, `Erdos90.unitDistanceCounts`, and `Erdos90.maxUnitDistances`, proves the $\binom{n}{2}$ upper bound and isometric invariance `unitDistNum_image_isometryEquiv`.
- [`Erdos668/Isometry.lean`](Erdos668/Isometry.lean): Defines the canonical diamond vertices $a_0 = (0, \sqrt{3}/2)$, $b_0 = (-1/2, 0)$, $c_0 = (1/2, 0)$, $d_0 = (0, -\sqrt{3}/2)$, constructs the explicit orthogonal rigid-motion equivalence `alignSegment`, classifies the unit-circle intersection $S^1(b_0, 1) \cap S^1(c_0, 1) = \{a_0, d_0\}$, and proves `exists_isometry_image_diamond` and `no_four_mutual_unit_distances`.
- [`Erdos668/FourPoints.lean`](Erdos668/FourPoints.lean): Enumerates off-diagonal unordered pairs of 4-point sets, establishes $u(0)=0, u(1)=0, u(2)=1, u(3)=3, u(4)=5$, classifies all 4-point sets with $5$ unit distances via the unique missing-edge relabeling, and proves `erdos_668.variants.four_points` and `erdos_668.parts.ii`.
- [`Proof.lean`](Proof.lean): Standalone verification entry point checking exact theorem signatures and `#print axioms`.

## Verification

```bash
lake exe cache get
lake build --wfail
lake env lean Proof.lean
```

## Attribution & References

- **Original problem & 4-point uniqueness observation**: Paul Erdős, *Some unsolved problems*, in *Combinatorics, Geometry and Probability (Cambridge, 1993)*, Cambridge Univ. Press (1997), 1–10; see [erdosproblems.com/668](https://www.erdosproblems.com/668).
- **Computational small-$n$ studies**: P. Engel, O. Hammond-Lee, Y. Su, D. Varga, and P. Zsámboki (`arXiv:2406.15317`, 2025); B. Alexeev, D. Mixon, and H. Parshall (`arXiv:2412.11914`, 2025).
- **Lean 4 formalization**: Qin Zhao (`@Drag0ndddd1118`), 100% original pure-Mathlib formalization.
