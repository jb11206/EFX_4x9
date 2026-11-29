# A complete bounded-charity hand proof for four agents and nine goods

**Status: complete. All nine terminal configurations have checked hand arguments.** Four agents with arbitrary nonnegative additive valuations on at most nine indivisible labelled goods admit a complete EFX allocation. The inequality is required after deletion of **every physical good**, including a good worth zero to the observer. Ties are covered.

The assembled theorem and its dependency proof are [Theorem 30 in the main proof](proof.md#7-the-complete-theorem). The [independent audit](audit-continuation.md) records the checks of the inherited foundations and the continuation arguments.

## Scope and attribution

This track retains the analytical reduction of the original bounded-charity solver route, including its cycle and path updates and its nine-case count. Those updates credit Bhaskar Ray Chaudhury, Tellikepalli Kavitha, Kurt Mehlhorn and Alkmini Sgouritsa. The dominant-good step uses that route's own [three-agent appendix](three-agent-lemma.md), which credits Bhaskar Ray Chaudhury, Jugal Garg and Kurt Mehlhorn. The appendix is reproduced byte-for-byte, with its attribution.

The sibling `02-solver-route-bounded-charity/` directory is unchanged. No result from the three-agent hand-proof folders 02 or 03, the four-agent funded-cut track, or the Alkassar–Fouz–Mehlhorn proof is used. No internet search was used for this continuation. Exploratory computation suggested constructions and tested possible shortcuts; no solver verdict, exhaustive replay or computed certificate is a proof premise.

## Complete case ledger

| Case | Source sizes | Checked hand closure |
|---:|---|---|
| 1 | 2, 2, 2 | Corollary 2 excludes the terminal state by pair rotations, including the second pool good. |
| 2 | 4, 2 | Corollary 8 handles direct cycles. [Proposition E and Theorem P](two-singletons.md) handle two positive paths and a path through both singleton holders. [TS8](two-singletons-continuation.md) and [TS10](two-singletons-quartet.md) cover the quartet at the positive-path source; [TS12–TS13](two-singletons-pair-source.md) cover the opposite orientation. |
| 3 | 2, 2 | Theorem 4 completes any four acceptable disjoint pairs, including the two-disjoint-edge graph. |
| 4 | 2, 2, 2 | Corollary 2 and Theorem 4. |
| 5 | 2, 2, 2, 2 | Corollary 2 and Theorem 4. |
| 6 | 3, 3 | Direct cycles and longer witness paths are covered as in Case 2. [TS9](two-singletons-continuation.md), [TS11](two-singletons-triple.md) and [TS14](common-pair-offers.md) exhaust respectively no pair offer at the other source, no pair offer at the positive-path source, and pair offers at both. |
| 7 | 3, 2, 2 | Lemmas 1 and 6 and Propositions 16–17 cover graphs with at least two incoming edges at the singleton. [Theorem 25](case-seven-continuation.md) covers every shortest three-source cycle. [Theorem 29](case-seven-pair-source.md) covers the deficient-pair two-source cycle. [CT1–CT3](case-seven-triple-source.md), [CT4–CT6](case-seven-triple-completion.md) and [CT7–CT8](case-seven-final-offer.md) close the deficient-triple orientation and prove exhaustive coverage. |
| 8 | 2, 2 | Theorem 13 completes the remaining graph after the two-partition test of Proposition 12 and a transfer from the nonsource triple. |
| 9 | 3, 2 | Section 5 covers all ancestry signatures. [Theorem K](case-nine-edges.md) handles two positive paths; [Theorems S–X](pair-matching.md) handle both length-two orientations. [SE12](case-nine-singleton-completion.md) closes all singleton endpoints. [PC4–PC5](case-nine-pair-cuts.md), [PC6–PC9](case-nine-separated-edges.md) and [PC11–PC12](case-nine-pair-source-endpoint.md) close all pair endpoints. Section 6 proves transport back to the original physical labels. |

No terminal configuration or cap pattern is left open.

## The final constructions

The two-singleton cases use two complementary packets. One source accepts every deletion from either packet while holding the other, and the other source chooses first. The max-min choices are finite extremal arguments proved by moving a least good; their correctness does not depend on enumerating valuations.

For Cases 7 and 9, a chooser must also afford deletions from the third nonsingleton bundle. The proof establishes that additional comparison explicitly. A violating singleton comparison supplies a pair that improves the deficient source while preserving three caps. At a Case 9 pair endpoint, the witnessed offer and the pair-swap bound make its upper good more valuable than either good in its old pair, so that endpoint can choose safely.

The last Case 7 branch has the partial allocation

\[
S:h,\qquad T:a+b+x,\qquad R:c+r,\qquad H:z+p.
\]

All four holders reach their caps. The only triple's deletions are checked using \(v_R(x)<v_R(c)\) and \(v_H(x)<v_H(p)\). An objection by \(S\) gives it its offending pair and transfers \(h\) to \(T\), again yielding four capped holders. Corollary 5 completes either allocation. [CT7](case-seven-final-offer.md)

The last Case 9 favourite alternative is excluded by

\[
J:\{y,p\},\qquad D:V,\qquad R:\{x\},\qquad H:\{h\}.
\]

The deficient agent \(J\) strictly improves and the other three remain capped. Every target is a pair or singleton. This increases (6), even when \(R\) loses raw utility. [PC11](case-nine-pair-source-endpoint.md)

## Ties, zeros and physical labels

The [reduction](reduction.md) takes a finite union of closed sets, one for each complete labelled allocation. Each set retains the inequality for every actual target good. The completed positive-profile proof therefore extends to tied and nonnegative valuations without dropping zero-valued deletions. Padding with universally zero-valued goods gives the result for fewer than nine goods.

For Case 9, if \(\sigma\) maps original agents to roles and \(\pi\) maps original goods to sorted labels, the return allocation is \(X_i=\pi^{-1}(Y_{\sigma(i)})\). The same tie order is used for every observer and inverted afterward. In the source example, `(48,123,7,056)` returns to `(38,124,7,056)`. [Inverse map and physical-deletion proof](proof.md#6-relabelling-case-9)
