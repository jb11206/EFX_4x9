# Completing four paid pairs on nine goods

**Theorem.** Let four rows have finite nonnegative additive valuations on nine physical labels. Let \(f_i=\max_g v_i(g)\) be row \(i\)'s greatest atom. If four disjoint pairs can be assigned so that each row's pair pays \(f_i\), then there is complete literal EFX of sizes \(2,2,2,3\). All deletions are physical, including zero-valued ones.

This extends the [three-row two-label reserve argument](two-label-reserve.md), using the third 3×8 proof's source/debtor transfer rather than an existing 4×9 proof. The four-row case needs a new reorientation of two simultaneous paths. The floors in the statement are the greatest atoms themselves; the reorientation does not assert preservation of arbitrary higher floors or of all initial pair receipts.

## The selector and transfers

Fix one priority row arbitrarily. Among allocations of four disjoint pairs paying their owners' floors, choose one maximizing the priority row's receipt, breaking ties by total receipt. Write \(P_i\) for the pairs and \(g\) for the free label. Each rival pair exposes only one atom, so every such partial allocation is already literal EFX. Every strict Pareto improvement (all receipts weakly improve and at least one strictly improves) contradicts the selector.

The strict whole-envy graph is acyclic, since a whole-pair strict cycle can rotate and improve. Every own pair atom costs at least \(g_i\) at its owner, since replacing a cheaper atom by \(g\) would be a strict Pareto improvement. A source means a row with no incoming strict whole envy. Appending \(g\) to a source is safe unless some other row \(j\) strictly wants \(p+g\) for a physical \(p\in P_s\), since that row already pays the head \(P_s\) obtained by deleting \(g\). Call \(j\) a debtor of \(s\) and pick one such mark \(p\). No debtor of \(s\) is reachable by a strict path from \(s\): otherwise follow a simple path of old whole pair transfers, with its terminal getting \(p+g\) and the mate of \(p\) left free. All path participants improve.

Suppose every source rejects the append and choose one debtor and its mark at each source. A directed cycle of these debt edges between sources is impossible. Each cycle row could get its predecessor's mark and keep its own unmarked atom, which at its owner costs at least \(g_i\). All strictly improve in disjoint pairs.

## Source count

If there is one source, all vertices are reachable from it, contradicting the existence of its debtor. If there are four, the chosen debt edges necessarily form a directed cycle.

If there are three sources, name the other row \(c\) and choose a source \(t\) with an ordinary strict edge \(t\to c\). Such an edge exists because \(c\) is not a source. Compress each debt aimed at \(c\) to an edge aimed at \(t\); this introduces no loop, since a debtor of \(t\) cannot be reachable from \(t\). The resulting source digraph has one outgoing edge at each vertex, hence a cycle. If the cycle uses no compressed edge it is the already excluded debt cycle. It can use only one compressed edge because every such edge goes to \(t\). In this case \(t\) gets old \(P_c\), and \(c\) gets \(g\) and the mark from the source whose debt edge was compressed. Every other source on the cycle gets its predecessor's mark and keeps its own unmarked atom. Leave \(t\)'s unmarked atom free. These are four disjoint pairs with strict improvements on the affected rows.

Now there are two sources \(s,t\). The chosen debtor of \(s\) is reachable from \(t\), and vice versa: every vertex is reachable from some source and a debtor is not reachable from its own source. If both debtors are sources, they form the excluded reciprocal cycle. If exactly one is a source, write the debts as \(s\to t\) and \(t\to u\), where \(u\) is not a source. Follow a simple ordinary strict path from \(s\) to \(u\); it cannot contain \(t\), which is a source. Earlier path rows take their successor's old pair, \(u\) gets the mark from \(P_t\) with \(g\), and \(t\) gets the mark from \(P_s\) and its own unmarked mate. Leave the unmarked atom of \(P_s\) free. All affected rows improve strictly.

## Two simultaneous strict paths

It remains that both debtors are nonsources. They must be different because a row reached from one source cannot also be that source's debtor. Name them \(u,v\), with debts \(s\to v\) and \(t\to u\). The ordinary strict paths from \(s\) to \(u\) and from \(t\) to \(v\) must both be single edges: neither can traverse the other source or the endpoint it cannot reach. Write
\[
P_s=\{a,b\},\quad P_t=\{c,d\},\quad P_u=E,\quad P_v=F,
\]
where \(a,c\) are the marks. Thus \(u\) strictly wants \(c+g\), \(v\) strictly wants \(a+g\), \(s\) strictly wants \(E\), and \(t\) strictly wants \(F\).

Assume first that the priority row is \(u\) or \(t\). At \(v\), the inequality \(a_v+g_v>F_v\) and the fact each \(F\) atom costs at least \(g_v\) imply that \(a_v\) strictly exceeds either \(F\) atom and \(g_v\). Since \(s\) is a source, \(v\) pays \(a_v+b_v\) from \(F_v\); hence \(b_v<g_v\). Also \(v\) is reachable from \(t\), so \(v\) cannot be a debtor for appending \(g\) to \(P_t\). Consequently \(c_v,d_v\le F_v-g_v<a_v\). It follows that some greatest physical \(v\)-atom is \(a\) or an atom of \(E\).

Give \(u:\{c,g\}\) and \(t:F\), both strict improvements. If \(a\) is a greatest \(v\)-atom, give \(v:\{a,b\}\) and \(s:E\), leaving \(d\) free. Otherwise choose a greatest \(v\)-atom \(e\in E\) and give \(v:\{e,d\}\) and \(s:\{a,b\}\), leaving the other \(E\)-atom free. In either case all four pairs are disjoint and pay their floors: \(v\)'s pair contains its greatest atom, \(s\) either keeps its old pair or improves, and \(u,t\) strictly improve. In particular the priority row strictly improves, contradicting its first optimization criterion regardless of any receipt loss at \(v\).

If the priority row is \(v\) or \(s\), exchange the names \(s,t\) and \(u,v\) simultaneously and apply the same argument, improving \(v,s\). This exhausts the two-path configuration.

Therefore some source accepts \(g\). Its receipt improves weakly and its new triple's actual heads are paid; the other packets are unchanged pairs. This is complete literal EFX, with no appeal to strict generic prices.

## One raised floor can also be retained

Allow one designated row to have a prescribed floor above its greatest atom, and require that the initial four pairs meet that floor and the three other greatest-atom floors. Run the same proof with this designated row as the priority. All ordinary rotations improve each affected receipt. In the double-chain repair the only row whose receipt may drop is deliberately not the priority row, and that row only needs to retain its greatest-atom floor. Thus the designated raised floor survives in the completed allocation. This does not establish the same statement for two or more raised floors.
