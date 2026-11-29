# A two-label reserve with three paired floors

This is an independent sufficient entrance for four agents and nine physical goods. The proof below develops the source-and-debtor transfer for paid pairs. The earlier three-agent low-batch argument motivated this construction, but is not a proof dependency. All prices are finite, nonnegative and additive, and each deletion is a physical label even when its observer price is zero.

Write \(S_i=v_i(S)\) and \(H_i(S)=\max_{a\in S}(S-a)_i\). In particular a pair's head is its dearer atom at that observer.

## Three paired floors can absorb a seventh good

**Lemma.** Consider three rows and seven physical labels \(M\). For each row \(i\), let \(f_i\ge \max_{a\in M}a_i\). If three disjoint pairs can be assigned so that each row's pair pays its floor \(f_i\), then \(M\) has a literal EFX division of sizes \(2,2,3\) retaining all three floors.

Among the three-pair allocations retaining the floors, choose one maximizing total receipt; write its pairs \(P_i\) and sole free label \(g\). Any member of this family is already partial literal EFX, since every rival pair exposes only one atom. The strict whole-envy graph of the chosen allocation has no cycle: rotating whole pairs around a strict cycle stays in the family and improves total receipt. Also every atom of \(P_i\) costs at least \(g_i\) at \(i\); otherwise \(i\) can swap a cheaper own atom for \(g\), strictly increasing its receipt.

A source is a vertex with no incoming strict envy. If appending \(g\) to a source \(s\) fails, some other row \(j\) strictly wants an actual head \(p+g\) where \(p\in P_s\); deleting \(g\) itself instead exposes \(P_s\), which all other rows already pay. Call \(j\) a debtor of \(s\), and \(p\) a mark for this debt. Row \(j\) cannot be reachable from \(s\) by a strict path: replace \(P_s\) by \(p+g\), send it to \(j\), and give each earlier row along a simple path its successor's old pair. The unmarked atom of \(P_s\) is now free. Every path row improves strictly and all other rows are unchanged, contradicting maximality. Thus if there is just one source, it accepts \(g\), since every other vertex in a finite acyclic digraph is reachable from some source.

To exhaust the remaining possibilities, suppose every source fails and choose one debtor and mark for each. Any directed cycle of source-to-debtor edges is impossible. On such a cycle give each row the mark from its predecessor's pair and its own atom not marked for its successor. The retained atom is worth at least \(g_i\) at its owner, so every row on the cycle strictly improves; the free good stays free. If all three rows are sources, the chosen debt edges necessarily contain a cycle.

If there are exactly two sources \(s,t\), the third row \(c\) has an incoming strict edge. If both sources reach \(c\), the debtors must be each other, a cycle. Otherwise name the unique edge \(s\to c\); after excluding the reciprocal debt cycle the debts are \(s\to t\) and \(t\to c\). Give \(s\) old \(P_c\), \(t\) the mark from \(P_s\) together with its own unmarked atom, and \(c\) the mark from \(P_t\) together with \(g\). Leave the unmarked atom of \(P_s\) free. All packets are disjoint pairs and all three rows improve strictly: \(s\) follows its ordinary strict edge, \(t\) pays its strict debt using its own unmarked atom at least as valuable as \(g_t\), and \(c\) receives its exact strict debt. This also contradicts maximality.

Some source therefore accepts \(g\). Its receipt improves weakly, its old comparisons against the other pairs remain valid, and by the acceptance test the new triple's actual heads are all paid. This proves the lemma, including weak price ties and zero values.

## Applying the lemma with a fixed physical reserve

**Proposition.** Give a physical pair \(R\) to a fourth row \(D\). Let \(M\) be the other seven goods and put \(f_i=\max_{a\in M+R}a_i\) in each of the three other rows. Suppose \(R_D\ge\operatorname{Top}_{2,D}(M)\), and three disjoint pairs in \(M\) pay their designated active rows' floors \(f_i\). Then all nine goods have a complete literal EFX allocation, with \(D:R\) and sizes \(2,2,2,3\).

Apply the lemma to the three active rows. Their floors buy both exposed atoms of \(R\). At \(D\) every rival deletion head has at most two labels, so the stated reserve budget buys every literal head. Neither argument requires \(R\) to contain a favorite of \(D\).

As an immediate entrance, if three chosen active rows can keep distinct physical global favorites outside \(R\), each can be padded by a different remaining good to supply the three required pairs. More generally those pairs can pay by combining two individually sub-favorite atoms; their identities and the free label are allowed to change in the lemma. In particular, the proposition is not a claim that any particular paired seed may be completed in fixed custody.

The active floors are natural, not bookkeeping artifacts: in any literal EFX allocation with no singleton or empty packet each row's receipt is at least its greatest atom. That atom is either in its own packet or remains exposed by deletion of a different physical label from a rival packet.
