# Hard 3+1 with five low tails: the sole-veto disjoint case is complete

Use four physical singleton bases C,D,F,G, each weakly dominating each of five additional tails at every observer. Begin at a Pareto-maximal, exactly-four-used literal EFX state \(S:C+A,T:D+t,I:F,J:G\), with three physical labels in \(A\) and \(v\) free. The only strict-envy sources are S and T; I strictly wants \(C+v\); only S strictly wants \(D+v\); and J is outside T's reach. Then there is a complete EFX allocation.

An own-source replacement and [receipt-preserving restoration](five-low-tail-four-used-restoration.md) excludes I from S's reach. The two nonsources lie in distinct cones, so the old strict arcs are exactly \(S\to J,T\to I\).

## Dominant two-clan specialization

When this state is obtained from the [dominant two-mark scalar construction](two-clans-dominant-two-mark-scalar-complete.md#the-scalar-maximum), retain the original two favorite labels and the pairwise intersection of the paid pure pairs. The bare sinks \(I,J\) buy every old whole, and therefore every bare base. Their own bases \(F,G\) must be their true favorites: both favorites are bases, the same rowwise shift was added to all bases, and the favorite is strict at this stage. Hence \(F,G\) are the two favorite labels. The strict arrows and the absence of the opposite arrows give \(G_S>(C+A)_S\ge F_S\) and \(F_T>(D+t)_T\ge G_T\), so \(G\) is \(S\)'s favorite and \(F\) is \(T\)'s. In particular \(C,D\) and all five lows are pure.

The hard quote \((C+v)_I>F_I\) cancels the common base shift, so \(\{C,v\}\) is an original-price paid pure pair. For each \(a\in A\), the physical pair \(\{D,a\}\) is disjoint from it and cannot be paid at any row. At \(T\), the common shift again cancels and gives \((D+a)_T<F_T\) in the scalar prices. We only need the weak bound \((D+a)_T\le F_T\).

Write \(P=C+t\) and \(E=D+v\). The [low-\(T\) cutoff and recuts](five-low-tail-hard-three-one-sole-veto-disjoint-high-g.md#standing-and-forced-prices) require
\[
  (D+p+q)_T\le (F+t)_T \qquad\text{for every distinct pair }p,q\in A.
\]
The recuts are independent of both small guards and of the order of \(E_S,G_S\). Try \(S:D+A,\ T:F+t,\ I:C+v,\ J:G\). Only \(J\) can owe an actual \(D+p+q\) head. If it does, assign \(S:G+r,\ T:F+t,\ I:C+v,\ J:D+p+q\), where \(r\) is the remaining original. These moves assign all five physical lows.

Assume the cutoff fails. We use the standing old budgets before the small guards: both source wholes are unenvied; the old receipts at \(S,J\) buy \(C+v\) by the own-source reset; and \(v_S>t_S\) since \(S\) desires \(E\) but buys old \(D+t\). Thus \(S\) also buys \(P\). The old receipts at \(T,I\) buy \(P\): otherwise give \(S:E\) and deliver the desired \(P\) along the \(T\)-path, retaining all other receipts and restoring from two used lows.

- **Plain \(P\) at \(J\).** If \(J\) rejects \(P\), then for any \(r\in A\) with \(r_T\ge t_T\), try \(S:G,\ T:D+r,\ I:F,\ J:P\). The only positive heads are raw \(C,D\), paid by old budgets or gains. This retains every old receipt and strictly improves \(S,J\), contradicting maximality after restoring four used lows. Consequently every original is cheaper than \(t\) at \(T\). Since \((D+t)_T<F_T\), this implies the low-\(T\) cutoff, a contradiction.
- **Small \(P+a\) at \(S\) or \(J\).** We now know every old receipt buys plain \(P\), and every old receipt buys \(C+a\) from the old \(C+A\). If \(E_S<(P+a)_S\) or \(G_J<(P+a)_J\), take an \(r\in A\setminus\{a\}\) with \(r_T\ge t_T\), if one exists. Use \(T:D+r,\ I:F\), and give \(P+a\) to the refusing row; the other of \(S,J\) gets \(G\). The only positive heads are \(C+t,C+a,D\), paid by the old receipts or the stated gains. This is a three-used EFX state retaining every old receipt with a strict gain, again impossible after [restoring four](five-low-tail-four-used-restoration.md). Hence every other original is cheaper than \(t\) at \(T\). Pairs containing \(a\) now satisfy the low-\(T\) cutoff by \((D+a)_T\le F_T\); the pair omitting \(a\) satisfies it by \((D+t)_T<F_T\). This is also a contradiction.

Therefore the only remaining case in this specialization is [the two small guards](five-low-tail-hard-three-one-sole-veto-disjoint-both-guards.md): \(E_S\) and \(G_J\) buy every physical \(P+a\). The general small-guard failures below are not needed for this route.

## Broader four-base result

Without the original-price paid-pair intersection, the following literal-price constructions give the broader split for \(P=C+t\) and \(E=D+v\):
1. If both J's old G and S's prospective E buy all three \(P+s\) for \(s\in A\), use [the two small guards](five-low-tail-hard-three-one-sole-veto-disjoint-both-guards.md).
2. If J's G buys all three but S's E fails one, use [the S-guard failure](five-low-tail-hard-three-one-sole-veto-disjoint-s-guard.md).
3. If J's G fails one, use [high \(G_S\)](five-low-tail-hard-three-one-sole-veto-disjoint-high-g.md) when \(G_S\ge E_S\); otherwise use [low \(G_S\)](five-low-tail-hard-three-one-sole-veto-disjoint-low-g-complete.md) after its reducing exits.

All recut comparisons use the prices of the fixed-base state (the shifted prices in the dominant two-clan specialization). The paid-pair argument in that specialization compares original prices after cancelling the common base shift. Every recut checks all physical one-item deletions, including zero-valued items. This note does not include configurations with a second vetoer or the separate crossed topology.
