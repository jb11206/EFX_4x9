# Dominant two-mark transfer for globally intersecting pure pairs

Four agents select physical favorites \(x,x,y,y\), with \(x\ne y\). The union of all strictly native-funded pure pairs (pairs avoiding \(x,y\)) is pairwise intersecting. Write the remaining seven goods as two raw marks \(a,b\) and five lows \(L\). Assume
\[
\max(v_i(a),v_i(b))>v_i(L)
\quad\text{at every row }i.
\]
Then complete EFX exists, including physical deletions of zero-price goods.

Increase each selected native singleton slightly at its own row. This makes the native choices strict, keeps the displayed dominance, preserves strict funding for sufficiently small increments, and makes every formerly tied pure pair strictly unfunded. In particular the whole paid graph (weak or strict) stays pairwise intersecting. Work first at these prices. Add the same rowwise amount \(Z_i=\max_{\ell\in L}v_i(\ell)\) to each physical base \(x,y,a,b\), leaving the lows unchanged. The four resulting scalar bases weakly dominate all five lows. In allocations with one base each, comparisons of marked receipts to low deletions cancel the shift exactly. Returning a completed scalar allocation to literal prices, including deletions of the physical base, uses [the cold transfer](two-clans-one-bilateral-pair-scalar-transfer.md). This transfer needs the displayed dominance and strict native choices, not a paid pair witness common to both clans.

## The scalar maximum

Choose a fixed order putting all rows with a genuine low-price peak first (one low strictly exceeds the two greatest other lows combined). Within those two priorities choose any fixed order. Select an exact-four-used EFX state lexicographically maximal in that order, with one base per row. The [four-used restoration](five-low-tail-four-used-restoration.md) supplies such a state starting from four bare bases and refills strict improvements without losing the gain. Old strict whole-envy cycles are impossible.

A bare source can be padded directly; [the unique-source proof](five-low-tail-four-used-restoration.md) handles a single source. In the remaining case every source has at least one low. The scalar occupancy \(1+1+1+1\) is impossible here: the two owners of the pure bases \(a,b\) would hold disjoint pure pairs. Each of these owners must buy its own true favorite's base after physically deleting the low from the favorite's packet. Cancelling the common base shift makes each pure pair paid at its owner in the original prices, contrary to global intersection. The [generic four-singles lemma](five-low-tail-four-singles-complete.md) concerns broader four-base problems and is not needed here.

Since exactly four lows are used and not all four packets have one low, there are either two or three sources after the preceding exits. With three sources, the occupied widths are \(2,1,1,0\) and all three nonbare rows are sources; apply the [three-source proof](two-clans-three-scalar-sources-global-intersecting.md). With two sources, the possibilities are:

- widths \(3,1,0,0\): use the [3+1 topology split](five-low-tail-three-one-complete.md) with the original two-clan data retained. In particular, the hard sole-\(S\) disjoint branch uses the [dominant two-clan specialization](five-low-tail-hard-three-one-sole-veto-disjoint-complete.md#dominant-two-clan-specialization).
- widths \(2,2,0,0\): use the [2+2 scalar completion](five-low-tail-two-two-unrestricted-low-prices-complete.md).
- widths \(2,1,1,0\): if both sources carry one low, use the [two single sources with a doubled nonsource](five-low-two-single-sources-doubled-nonsource-complete.md). Otherwise one source carries two lows and the other one; this is the case below.

When normalizing the order of the rows, transport the fixed peak-first priority with the row permutation. Do not choose a new priority or change the ordering of the physical goods.

## The two remaining sources

Write the selected state as \(S:C+u+w\), \(T:D+t\), \(I:F+p\), \(J:G\), with \(v\) free. Here \(C,D,F,G\) are the four physical bases, in whatever order they occur. Old receipts buy both source wholes and the raw \(F\) head. If either extension is unblocked, complete. Otherwise \(D+v\) has a hard quote. If every old row buys \(C+v\), use [the weak-C proof for two nonsource witnesses, including its root-S exit](five-low-tail-two-source-double-single-weak-c-complete.md), and [the opposite-root weak-C repair](two-clans-two-scalar-sources-weak-c-opposite-root.md) if the weak witness is \(T\). A weak witness at \(S\) is impossible by the safe same-mark swap.

If there is also a hard \(C+v\) quote, hard endpoints are exclusive to the opposite source's reachable set: a same-source path delivers the quoted packet and retains the strict gain under restoration. The [both-hard endpoint proof](five-low-two-source-two-one-both-hard-endpoints.md) excludes a hard \(C+v\) witness at \(T\), and handles both nonsource endpoints or \(D\)-hard at \(S\) with \(C\)-hard at the marked \(I\). The only remaining geometry is \(S\) strictly wanting \(D+v\) and bare \(J\) strictly wanting \(C+v\).

If \(T\to I\to J\) is an old strict path, the [hard-root chain proof](five-low-tail-hard-root-bare-chain-complete.md) applies with the prescribed peak-first priority. Otherwise \(T\to J\) directly: \(J\) is reachable from \(T\) and never from \(S\). Its bare \(G\) is its true native, since its receipt bought all other raw heads. Row \(T\) also names \(G\), because it wants the bare \(G\) above its old receipt that bought all other raw heads. Thus \(S,I\) name the other true native \(k\in\{C,D,F\}\). Old \(S\) buys \(C+v\), so its hard \(D+v\) quote implies \(D_S>C_S\). Consequently \(C\ne k\), \(C\) is pure, and \(J:C+v\) is an actual native-funded pure pair.

- If \(D=k\), \(I:F+p\) pays its true \(D\) from the old source comparisons and hence is a native-funded pure pair. It is disjoint from \(J:C+v\), contradicting the globally intersecting graph.
- If \(F=k\), both \(C,D\) are pure. Try the complete real allocation \(S:D+u+w,\ T:G,\ I:F+p,\ J:C+v\). Every receipt is now at its actual native floor, and \(S,T,J\) strictly gain. The interior heads of \(I,J\) are raw \(F,C\) or atoms, already bought from the actual native floors. For the double at \(S\), inspect the literal deletions. The possible mixed heads are \(D+u,D+w\). At \(J\), \(C+v>G\ge C+u+w\) implies \(v_J>u_J+w_J\), and the old receipt at \(J\) buys \(D+v\) since it cannot be a hard quote on its own \(T\)-path. Row \(S\) owns that double. If either \(T\) or \(I\) owes \(D+e\) for \(e=u\) or \(w\), this is an actual native-funded pure pair disjoint from \(J:C+v\), also impossible. Finally, for every rival \(i\), its new receipt buys \(C,D\), and if \(u_i+w_i\) exceeded it, then \(u_i+w_i>v_i(C),v_i(D)\). This would imply \(v_i(L)>\max(v_i(C),v_i(D))=\max(v_i(a),v_i(b))\), contrary to the stated dominance. Thus every deletion is bought.

These steps supply either a completed scalar state with [literal transfer](two-clans-one-bilateral-pair-scalar-transfer.md) or an explicit real allocation. Taking the same complete physical partition along a sequence of native increments tending to zero restores all weak ties and physical deletions at the original input.
