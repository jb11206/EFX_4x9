# Five low finals: occupancy normal form and the four-singles alternating obstruction

Four distinct bare physical marks weakly dominate five physical final lows at every observer. Work at a fixed-base coordinatewise Pareto maximum among literal EFX states using exactly four finals. The fifth final v is free. All old strict cycles can be rotated, so the strict whole-envy graph E is a DAG, and sources are their unenvied physical packets.

## All relevant four-used occupancies

If any strict source has no tail, append v there: the new head equals the old unenvied bare mark, so EFX survives. A unique source, of any occupancy, is complete by the [unique-source theorem](five-low-tail-four-used-restoration.md). Among states with multiple sources and none bare:

- 3+1: both occupied owners are the two sources; this is the separate [complete 3+1 route](five-low-tail-three-one-complete.md). In particular there is no unsolved 3+1 with a nonsource occupied owner.
- 2+2: both occupied owners are the two sources.
- 2+1+1: there are either two sources with one occupied nonsource, or three occupied sources.
- 1+1+1+1: each old packet is a mark with one tail. The only nontrivial source topology after the theorem below is a precise alternating disjoint two-source configuration.

These are exhaustive integer partitions of four with at most four parts and the stated no-bare-source filter.

## Union graph for four singles

Write each old row as \(u:B_u+t_u\), for physical marks \(B_u\) and distinct old tails \(t_u\). Each old receipt buys every raw mark, by EFX to the singly padded opponent packets and its own receipt. For every row u, \(t_{u,u}\ge v_u\); otherwise replace its old tail by v in place, with exactly four used and unchanged raw heads, a strict improvement.

For each strict source s, add a veto arc V from a row u to s if u strictly values \(B_s+v\) above its old receipt. This is exactly the possible failed new literal term of appending v at s, because \(B_s+t_s\) is already unenvied. If some source has no veto, append and finish. Otherwise every source has positive indegree in V, and each nonsource positive indegree in E, hence the union has a directed simple cycle. Every V arc \(u\to s\) implies \((B_s)_u>(B_u)_u\), since u's own old tail is weakly at least v at that row. A pure V cycle would rotate the physical marks and retain all own tails, preserving the four raw heads and strictly improving. A pure E cycle would rotate the fixed old physical packets, also strictly improving.

More generally any mixed simple cycle with exactly one transition from E to V gives a strict literal four-used improvement. Each row whose outgoing edge is E takes the next physical old whole with its old tail. Each row whose outgoing edge is V takes the next physical mark and retains its own tail, except the one row whose incoming edge is E and whose outgoing edge is V: its old tail moves to its predecessor, so it takes v with the desired mark. Thus there is no duplicate tail, exactly one old tail is released (at the unique V-to-E boundary), and exactly four tails used. Each E row gains by its old envy arrow and each V row from its strict requested mark+v, weakly reinforced by its own tail if retained. Every packet remains singly padded, keeping all raw head invoices unchanged. Strict improvement is contradictory. The proof permits weak own-tail cutoffs and uses literal raw heads even for a zero low.

Consequently in four rows every surviving simple mixed cycle has two transitions, necessarily an alternating four-cycle. It has two E target vertices, which must both be nonsources. Thus all four-singles states with three or four strict sources are complete, and all two-source states outside the next exact pattern are complete.

## Exact alternating residual, with a physical fallback cutoff

Label the sources S:C+s and T:D+t, nonsources I:F+i and J:G+j. The alternating cycle has E arcs S→I and T→J, with V arcs I→T (I strictly wants D+v) and J→S (J strictly wants C+v). There are no other E arcs: S→J or T→I would give a mixed 2-cycle, and any arc between I/J gives a mixed 3-cycle; no E arc enters a source. There are no other V arcs: self veto is impossible, a nonsource targeting its E predecessor gives a 2-cycle, and a source-to-other-source V arc would give a mixed 3-cycle. Thus old E and V consist exactly of their two disjoint matching arrows shown.

Put \(d_I=(F+i)_I-D_I\) and \(c_J=(G+j)_J-C_J\). Then
\[
\max(s_I,t_I)<d_I<v_I,\qquad
\max(s_J,t_J)<c_J<v_J.
\]
For the first strict lower comparison, otherwise let I take its weakly retaining D+s or D+t, J take its strict C+v, S take old F+i and T take old G+j. Four different tails used, all heads raw and old-paid, all moved receipts weakly retain with strict gains. The other strict lower comparison is symmetric. The strict upper comparisons are the two actual vetoes. Thus merely substituting either old source tail for v at the opposite nonsource cannot support a four-used Pareto improvement. These are necessary residual inequalities, not a complete EFX obstruction.

Two useful literal final exits, involving all five finals and allowing the shifted nonsource to lose relative to old as long as it pays the raw marks, are:
- Give \(S:F+i,T:G+j,I:D+v,J:C+s+t\) if J’s C double buys the greatest raw mark at J, and C+t is bought at both S’s F+i and T’s G+j. I pays the C double’s literal head by \(v_I>\max(s_I,t_I)\) and old nonveto of C+v. S/T already buy C+s through their retained old receipts; their only new bill is C+t. All other packets are singly padded and their heads raw.
- Symmetrically give \(S:F+i,T:G+j,I:D+s+t,J:C+v\) if I’s D double buys the greatest raw mark at I, and D+s is bought at both S’s F+i and T’s G+j. J pays its opposing D double head through old D+v and \(v_J>\max(s_J,t_J)\).

These two cutoffs are only sufficient. No arbitrary closure of the alternating residual or of 2+2 and 2+1+1 is asserted in this note.