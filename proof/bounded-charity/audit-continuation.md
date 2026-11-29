# Audit of the foundations and continuation arguments

The foundation sections below concern the permitted bounded-charity files
recovered from commit `070dbf4525d66460d9418031a826a3722a457b69` on
27 November 2026. At that checkpoint Cases 2, 6, 7 and 9 still had gaps.
The final section records independently checked continuation arguments,
including the new completions of Cases 2, 6, 7 and 9. The final coverage
review below checks all nine terminal configurations. The source directory
`../02-solver-route-bounded-charity/` remains read only. No solver certificate
is a premise of any conclusion below.

## Reduction and domain of the theorem

The proof in [reduction.md](reduction.md) preserves the original analytical
bounded-charity reduction and its attribution. Each update strictly improves
at least one utility and decreases none. A globally inclusion-minimal envied
offer is safe for every observer, not just its witness. In the path update,
shortest-cycle selection makes the promotion paths vertex-disjoint; otherwise
crossing their suffixes splits the cycle into shorter source-to-witness
cycles. Thus the allocations constructed by the update are disjoint and EFX.

The terminal inequalities are sufficient for the nine-row classification:

\[
q<s\le b\le 5-q.
\]

Here nonempty positive bundles follow from the unenvied nonempty pool; a
singleton source could take a pool good; and assigning distinct pool goods to
all sources when \(q\ge s\) would produce an available path cycle. Hence
\(q=1\) or \(q=2\). For \(q=2\), three source pairs and a singleton are forced.
For \(q=1\), the possible nonsingleton sizes are \((4,2)\), \((3,3)\),
\((3,2,2)\) and \((2,2,2,2)\). Assigning the source roles produces exactly
the nine configurations displayed in the reduction. This count requires no
enumeration of individual labelled graphs.

For a fixed complete labelled allocation, every individual-good deletion
condition is a closed linear inequality. The finite union over complete
allocations is closed. Consequently a proof for positive profiles with
distinct singleton values extends to tied positive values and then to all
nonnegative values. This is a conditional extension of a **complete** positive
proof; it does not replace any terminal-case argument. No deletion is dropped
when its removed good becomes worth zero to an observer. Padding with
universally zero-valued goods and then removing those dummies preserves the
inequality for each original physical good.

## Permitted three-agent input

The copied [three-agent lemma](three-agent-lemma.md) and its source appendix
have the same Git blob, `7de4bcabec304f0cff15b44b77547df32f337d17`. The audit
read the source's complete Sections A.1–A.6. In particular:

* Minimum-cardinality champion cores bound every actual deletion for every
  observer; a nonchampion also affords the entire core.
* Upper-part exchanges in the two- and three-cycle cases use disjoint pieces;
  whenever a new mixed target could cause strong envy, the subsequent core
  replacement or trimming checks the affected observers at their new utility.
* The one-edge, two-source case improves the specified first-priority agent,
  even in branches that reduce another utility. The two free goods in the last
  branch come from disjoint old bundles and supply the two disjoint cores.
* Finite partial allocations and strict priority improvement give termination.
  The initial closedness argument covers all nonnegative valuations and all
  actual deletions.

No additional three-agent theorem or external proof is required by that
appendix. Its original attribution to Chaudhury, Garg and Mehlhorn is retained.

## Completion and potential checks

The pair-source rotations and the arbitrary-size direct two-source cycle in
[proof.md](proof.md) preserve old deletion bounds because every participant
strictly improves. Lemma 7's disjointness hypotheses are essential: the two
original offers share the pool good and cannot simply be assigned together.

Theorem 4's four-pair family consists entirely of partial EFX allocations:
every singleton deletion is bounded by each holder's favourite-good value.
In its final crossed-edge move, the agent allowed to lose utility still
receives an acceptable pair. The swap bound says each good of that agent's
old pair is worth at least the pool good to it; the crossed-offer comparison
then bounds all singleton values outside the two packets from which it
chooses. The first-priority agent strictly improves. Corollary 5 can therefore
complete any partial EFX allocation with all four agents capped.

Theorem 13 closes Case 8 also under the three-coordinate extremum (6), although
it is stated using the two-coordinate potential (5). All preliminary moves
are Pareto improvements or completions. In the final transfer only the
deficient agent S and the capped agent T change utility. S gains a positive
good, and T remains capped. Thus the capped-agent count cannot decrease; if
it stays fixed, the capped utility sum strictly increases. No fixed-priority
argument from Lemma 10 is needed here.

Theorem O in [two-capped-agents.md](two-capped-agents.md) correctly yields at
least two capped agents or a complete allocation. Its cap-safe trimmed
packets are proper subsets of the original three-agent bundles, so the
unchanged original holders can afford their entire values. Lemma N checks
the two potentially uncapped holders separately. The theorem alone does not
assert that three or four capped agents can be obtained.

The two-agent Pareto extension and singleton completion test in
[residual-division.md](residual-division.md) also preserve every deletion.
In Lemma B, both residual recipients remain nonempty because their old
positive utilities are preserved. A deletion from one new residual bundle
therefore omits at least two goods of the residual set, justifying the
displayed \(L_i(D)\) bound.

## Case 9 physical labels

The relabelling in Section 6 of [proof.md](proof.md) uses one goods bijection
for every observer. If \(\sigma\) maps physical agents to roles and \(\pi\)
maps physical goods to sorted labels, the return allocation is

\[
X_i=\pi^{-1}(Y_{\sigma(i)}).
\]

For each physical target good \(h\in X_j\), additivity gives the exact identity

\[
v_i(X_j\setminus\{h\})
=v'_{\sigma(i)}(Y_{\sigma(j)}\setminus\{\pi(h)\}).
\]

This equality is valid even if \(v_i(h)=0\), and arbitrary tie ordering is
harmless provided the same bijection is inverted.

The permitted source audit's example swaps goods 3 with 4 and goods 5 with 6.
Thus its sorted allocation `(48,123,7,056)` returns to `(38,124,7,056)`.
Direct sums on the original profile give:

| Observer | Own bundle value | Largest rival deletion value |
|---:|---:|---:|
| 0 | \(2028+16=2044\) | \(120+1843=1963\) |
| 1 | \(3+2020+44=2067\) | \(985+1062=2047\) |
| 2 | \(34473\) | \(27728+5444=33172\) |
| 3 | \(508+2513+3547=6568\) | \(5609\) |

These computations check the stated example and the inverse map. General
Case 9 existence is supplied by the hand arguments audited below, rather
than by this numerical example.

## Further independently checked continuation arguments

The following checks concern the written hand arguments, including their
dependencies and deletion comparisons. The latest checks assemble complete
proofs for all nine terminal configurations.

- [Theorem TS10](two-singletons-quartet.md): both offer-excess branches,
  Lemma TS3's small-subset bounds, and the singleton reassignment table
  preserve the claimed utilities and all physical deletion tests. The
  final chooser has only singleton targets besides the two chosen packets.
- [Theorems TS8 and TS9](two-singletons-continuation.md): the lower-good
  inequalities give the asserted mutual EFX packet comparisons. Lemma 7
  supplies the small-subset bounds used in both proofs. In the objection
  branches the singleton reassignment table preserves old utilities and
  checks its new pair against every observer, including the possibility
  that the opposite source was deficient.
- [Lemma TS12 and Theorem TS13](two-singletons-pair-source.md): the fixed
  goods do not obstruct the least-good transfers in the max-min choice.
  The globally minimal set in the complementary packet has only the
  opposite source as a witness. Every subsequent promotion uses disjoint
  packets. When the recipient's threshold changes, the proof bounds even
  the entire offending deletion at that recipient's new utility.
- [Theorem TS14](common-pair-offers.md): the finite max-min division is
  mutually EFX for its specified observer. At most two lower goods can be
  selected for the packet containing the original pair offer. In the
  one-selected-good branch, changing the other source's offer really does
  make the complementary packet the lower union; the second repair uses a
  globally minimal triple disjoint from the original pair offer. The
  changed-threshold promotion fact checks all four observers.
- [Theorem PE1](case-nine-pair-edge.md): the universal pair bounds suffice
  in both source-size orientations. In particular, an objection by the
  singleton holder to the proposed enlarged pair is repaired directly;
  the proof does not assume that this holder witnesses the offer assigned
  to the pair endpoint.
- [Lemma 24 and Theorem 25](case-seven-continuation.md): all four hard
  orientations of a three-source witness cycle have disjoint packets and
  valid deletion comparisons. In Theorem 25's third orientation, the
  reduction to its second orientation first makes every triple-good plus
  the pool good unenvied. The subsequent source improvement forces each
  triple good to be worth at least the pool good to its holder, supplying
  the comparison needed for the final complete partition.
- [Lemmas 26–28 and Theorem 29](case-seven-pair-source.md): the capped
  pair observer can only object to the identified triple of lower goods.
  Its two repairs use disjoint packets and preserve all required old
  thresholds. The proof excludes a pair offer at that observer directly,
  without invoking the shortest three-source-cycle theorem. The final
  chooser comparison explicitly bounds both goods of the untouched pair.
- [SE10–SE11](case-nine-singleton-cuts.md) and
  [SE12](case-nine-singleton-completion.md): the cut promotions correctly
  carry the old nonsource pair along the envy path. SE12's transfer from
  the source lower good makes the chooser afford both physical deletions
  of that pair. In the triple-source orientation, if the first chooser
  fails, its old singleton value accepts both entire cut packets, allowing
  the second chooser to complete the allocation.
- [PC2–PC5](case-nine-pair-cuts.md): a separate independent review checked
  the written opposite-source bound, the pair-swap inequality for the
  endpoint chooser, both complementary-cut constructions, and every old
  path bundle copied in their promotions. This closes both the
  triple-at-\(D\) orientation and the pair-at-\(D\) orientation whenever
  \(D\) reaches the singleton. The exceptional cap pattern is retained
  explicitly in that file.
- [PC6–PC9](case-nine-separated-edges.md) and
  [PC11–PC12](case-nine-pair-source-endpoint.md): the full written proofs
  received an independent check of their cap patterns, disjoint packets,
  changed thresholds, and complete-case coverage. For the favourite
  \(x\) assignment in PC11, the deficient agent only needs to improve;
  its pair offer need not reach its cap. Thus the endpoint's possible raw
  utility loss on its favourite singleton does not prevent the strict
  increase of (6). These arguments close the exceptional cap pattern left
  by PC4–PC5. Together with SE12 and the already checked longer paths and
  two-positive-path cases, they complete Case 9.
- [CT1–CT3](case-seven-triple-source.md): an independent review checked
  these favourite restrictions and the complementary-triple construction.
  The crossing \(v_R(c+r)>u_R\), left open by these propositions alone,
  is discharged by CT4–CT7.
- [CT4–CT6](case-seven-triple-completion.md) and
  [CT7–CT8](case-seven-final-offer.md): the written proofs were checked
  through the final common-favourite branch. In CT7 the trimming threshold
  for \(T\) is its old utility \(u_T\), ensuring the retained pair \(X\)
  meets the actual deletion bound. This forces \(v_R(X)<m_R\) and hence
  \(v_R(x)<v_R(c)\). The separate four-cap packing forces
  \(v_H(x)<v_H(p)\). Those two comparisons check the only new triple
  \(a+b+x\); a remaining objection from \(S\) is replaced by its
  offending pair. Every replacement uses disjoint labelled goods and
  retains four caps. The final CT8 coverage separates shortest
  three-source cycles from the two possible two-source orientations.

The new two-singleton proofs therefore pass this independent audit of
their written arguments. A separate independent check of
[Theorem TS11](two-singletons-triple.md) and Theorem TS14 was also reported
by the two-singleton continuation reviewer; no gap was found in either.
Together these checks cover the new Case 2, Case 6, Case 7 and Case 9
completions. No mathematical gap remains in the assembled nine-case hand
proof reviewed below.

## Final coverage and domain review

**All nine terminal configurations have checked hand arguments.**
The proof uses the maximum of (6) over the finite set of partial EFX
allocations. A strict Pareto improvement increases this maximum's potential.
An improvement of a deficient agent with every other capped contribution
preserved also increases it, even when a capped agent loses raw utility.
Direct complete allocations are checked against all their actual targets,
including the singleton deletions of a third nonsingleton bundle after a
chooser's utility falls.

The reduction's terminal count is unchanged: an incomplete extremal
allocation satisfies \(q<s\le b\le5-q\), and its possible bundle sizes and
source roles give precisely the nine rows.

| Case | Checked closing arguments |
|---:|---|
| 1 | Pair-source rotation, including the unused second pool good. |
| 2 | Direct-cycle and path reductions, TS8–TS10 for the quartet at the positive-path source, and TS12–TS13 for the reverse orientation. |
| 3 | The four-disjoint-acceptable-pairs theorem. |
| 4 | Pair-source rotation or the four-pair theorem. |
| 5 | Pair-source rotation or the four-pair theorem. |
| 6 | Direct-cycle and path reductions, TS9 when the other source lacks a pair offer, TS11 when the positive-path source lacks one, and TS14 when both have pair offers. |
| 7 | The two- and three-incoming-edge arguments; Theorem 25 for a shortest three-source cycle on the remaining single-edge graph; Theorem 29 for the deficient-pair two-source orientation; CT1–CT8 for the deficient-triple orientation. |
| 8 | The two-partition construction and Theorem 13's checked capped-utility transfer. |
| 9 | Corollary 8 for direct cycles; Theorem K for two positive paths; Theorems S–X for both length-two orientations; SE12 for a one-edge singleton endpoint; PC4–PC12 for a one-edge pair endpoint. |

In Case 9, a shortest cycle has two sources. Two disjoint positive paths
use both nonsources, one positive path has length one or two, and no
positive path gives the direct cycle. The source-size tests reduce every
hard one-edge or length-two branch to a pair offer and a triple mixed
packet, with the safe-pair alternatives already handled by Lemma 6.
The new PC4–PC12 arguments include the separated-edge graph whose chosen
source-witness cycle nevertheless has only one positive path. Thus that
graph is not incorrectly discarded merely because the old envy graph has
two edges.

The domain extension now applies to an actual complete positive-profile
theorem. A fixed complete labelled allocation satisfies a finite collection
of closed linear inequalities, one for every observer, target, and
**physical good deleted from that target**. There are finitely many complete
allocations. Density therefore extends the checked distinct-favourite
positive argument to tied and then arbitrary nonnegative values. The
inequality for deletion of a zero-valued good is retained in this limit;
it is never omitted or replaced by a positive-good convention. Padding
with universally zero-valued goods and then removing the dummies gives the
same statement for every instance with at most nine goods.

Case 9's return map uses a single goods bijection for all observers and the
inverse role permutation for agents. The displayed equality in the
physical-label section above transports every individual deletion
inequality, with ties broken consistently and zero values permitted.

The original bounded-charity reduction and its own credited three-agent
appendix remain the only imported mathematical inputs. A final byte
comparison gives the same SHA-256 for the source and reproduced appendix:

\[
\texttt{6cea96e880df09388d838bd05cb75cbe673cf8f32082bf1484707fbabc07a7c6}.
\]

No solver verdict, exhaustive search, or computed feasibility assertion is
a premise of any closing argument. The numerical relabelling example above
is a transport check, not an existence premise.
