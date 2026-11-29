# No-hard disjoint sole-veto \(3+1\): plain \(C+t\) paid at J

Four singleton physical bases \(C,D,F,G\) weakly dominate each of five additional goods at every nonnegative additive row. The old exactly-four-used fixed-base Pareto maximum has \(S:C+A,T:D+t,I:F,J:G\), where \(|A|=3\) and \(v\) is free. Its strict whole-envy arcs are exactly \(S\to J,T\to I\). Assume all rows buy \(C+v\) from their old receipts, only S's old receipt fails \(D+v\), and J buys \(P=C+t\) from G. Then there is a complete literal EFX allocation.

If adding \(v\) to \(C+A\) works, finish. Otherwise some \(C+v+Z\), with \(Z\subset A\) of size one or two, strictly exceeds an old receipt. Choose a minimum-size such \(Z\). Its actual heads are old-paid: deleting \(v\) leaves a subset of the old unenvied source whole and deleting a label in \(Z\) produces a smaller charge. The strict beneficiary is not reachable from S, since replacing the old C packet along such a path and [restoring four used without losing receipts](five-low-tail-four-used-restoration.md) would contradict maximality.

Indeed the minimum size is one. If it were two, all \(C+v+x\), \(x\in A\), would be old-paid. Then any \(r\in A\) cheaper than \(v\) at S could be replaced there without creating a new unpaid head, contradicting maximality. Thus \(v_S\le r_S\) for each old original. For the sole unused \(r\in A-Z\), S would strictly gain from \(D+r\) because it strictly wants \(D+v\). Spend \(D+r\) at S and the minimum challenge via T's path to its beneficiary. The four physical used labels are \(r,v\) and the two in \(Z\), and every new head is old-paid. This is a contradiction.

The size-one beneficiary must be I rather than T. In fact \(v_T\le t_T\) by a safe one-slot replacement. Also all old receipts buy \(P\): at J by hypothesis, at S because \(v_S>t_S\) from its \(D+v\) veto, and at I and T because a strict veto there could be spent via T's path opposite S's new \(D+v\), followed by receipt-preserving restoration from two. With plain P paid, the same crossing for any desired \(P+x\) at I or T uses only three goods and exposes only \(C+\max(t,x)\) and raw D, both old-paid. Restoring four rules it out. At T this implies it also buys \(C+v+x\). Thus a size-one veto is attained at nonsource I.

Put \(E=D+v\). The remaining cases form an exhaustive split.

- If J's G and S's E both buy every \(P+x\), use [the both-small-guards proof](five-low-tail-nohard-three-one-sole-veto-disjoint-both-guards.md).
- If J pays those terms but S's E fails one, use [the S guard-failure proof](five-low-tail-nohard-three-one-disjoint-s-guard-complete.md).
- If J's G fails one, choose a J-dearest original \(a\), write \(\{b,c\}=A-\{a\}\), and test S's prospective G against \(D+b,D+c\). If it buys both, use [the compatible J failure](five-low-tail-nohard-three-one-disjoint-j-guard-compatible.md); otherwise use [the incompatible witness proof](five-low-tail-nohard-three-one-disjoint-j-guard-incompatible.md).

All of these are original-price comparisons and count deletion of any physical good, including observer-zero goods. This theorem does not assume that a failed head can be made affordable by changing valuations. It does not include the J-unpaid plain \(P\) or crossed D-veto branches.
