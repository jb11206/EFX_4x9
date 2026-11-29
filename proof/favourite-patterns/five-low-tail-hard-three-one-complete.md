# Five low tails: complete hard two-source \(3+1\) layout

## Proposition

There are four singleton physical bases \(C,D,F,G\), each weakly dominating each of five further goods at each of four nonnegative additive rows. Start at a Pareto-maximal literal EFX allocation with exactly four of the five further goods assigned, holding the four bases intact up to custody. Its only strict whole-envy sources are \(S:C+A\) and \(T:D+t\), with three physical labels in \(A\); the other two base packets are bare, and \(v\) is free. Call a row hard if it strictly prefers \(C+v\) to its old bundle. If some row is hard, then a complete literal EFX allocation exists.

## Normalize the possible vetoes

Strict whole-envy cycles could be rotated intact for a strict improvement, so the graph is acyclic. Every row lies in a source's reach and both source bundles are unenvied as wholes. If no row strictly prefers \(D+v\) to its old receipt, add \(v\) to \(D+t\). Its deletion head is the dearer of \(D+t,D+v\), both paid by all outside rows.

Otherwise at least one \(D+v\) veto exists. No row reachable from T can be such a vetoer: route a strict replacement along its path from T, dropping \(t\), with all four used goods still counted and the actual head of the new singly padded D unchanged. In particular \(v_T\le t_T\). No hard row can be S-reachable: replace \(C+A\) with \(C+v\) on that path, retain \(D+t\), and use [receipt-preserving restoration from two used to four](five-low-tail-four-used-restoration.md). The only new positive heads are raw C and D, already paid. This would preserve a strict Pareto improvement.

T itself cannot be hard. It would strictly want \(C+t\) since \(t_T\ge v_T\). A \(D+v\) vetoer has an S path and no T path; that S path does not contain T, a distinct source. Spend \(D+v\) on the S path and give T \(C+t\), then restore four used from two with both raw heads paid. This is again a strict improvement. Thus take a hard nonsource I, and write J for the other nonsource.

## Exhaustive completion

- **J vetoes \(D+v\).** The old strict arcs are exactly \(S\to J,T\to I\). This branch allows S to be a second D vetoer. Put \(P=C+t\) and let G be J's bare mark. Use [unpaid \(P\) at S](five-low-tail-hard-three-one-crossed-unpaid-ct.md) if \(P_S>G_S\). Otherwise, if J fails any small \(P+a\), \(a\in A\), use [the J guard-failure branches](five-low-tail-hard-three-one-crossed-j-guard.md). If J pays all of them and S's G fails one, use [the S-only guard-failure branch](five-low-tail-hard-three-one-crossed-s-guard.md). If both buy all of them, use [the both-guarded branch](five-low-tail-hard-three-one-crossed-both-guards.md).
- **J does not veto \(D+v\).** The only D vetoer is S. If J is T-reachable, use [the sole-veto in-cone proof](five-low-tail-hard-three-one-sole-source-in-cone-complete.md). Otherwise use [the sole-veto disjoint proof](five-low-tail-hard-three-one-sole-veto-disjoint-complete.md).

These cases include all ties and every physical one-good deletion, including deletion of a good priced at zero. This is a conditional five-low result. It does not cover no-hard \(3+1\), other source layouts, or arbitrary four-agent profiles.
