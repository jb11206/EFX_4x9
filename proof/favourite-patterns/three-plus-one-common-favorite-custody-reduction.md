# Reducing 3+1 to bare custody in a common-favorite allocation

This is a reduction, not a proof of the 3+1 case. It uses the checked [all-shared theorem](all-shared-proof/README.md) and the [four paired floors](four-paired-floors-complete.md) theorem. Let \(x\) be the common favorite of the three majority rows and \(y\) the minority row \(D\)'s distinct favorite. Write \(H_i(S)\) for the greatest head after one physical deletion from \(S\), with empty head value zero.

It suffices for the full theorem to prove positive atom prices with strict native peaks: add \(\varepsilon\) at each physical atom and one further \(\varepsilon\) to the selected favorite of each row, then take a constant-allocation subsequence. Literal EFX inequalities are closed, including comparisons deleting goods of final value zero. The argument below classifies the positive strict-peak problem; it does not assert that every original zero-priced witness has these widths.

Inflate only \(x_D\) to \(y_D\), and apply the all-shared theorem to the modified prices. That result needs a common weak favorite; if choosing a physical order for ties, put \(x\) before \(y\). If \(D\) does not own \(x\), restoring \(x_D\) can only lower the competing heads that \(D\) sees.

## Mounted \(x\) always returns

Suppose \(D\) holds \(x\) in a nonsingleton. Because deletion of a different physical good exposes \(x\), every majority row receives at least its own \(x\) price. Strict favorite rankings force all three such bundles to have size at least two. Thus the four widths are \(2,2,2,3\).

* If a majority row holds \(y\) in a pair, swap \(x,y\). The previous \(y\)-holder's own receipt increases; the changed \(D\) packet only becomes cheaper at the majority rows. The new majority pair exposes only atoms, paid from each other majority row's preexisting \(x\) floor. At \(D\), the true new receipt equals the virtual old one and the changed rival pair replaces \(y\) by a cheaper atom \(x\). The swap alone suffices.
* If a majority row holds \(y\) in the triple, swap the anchors, then leave one of that triple's two nonanchor goods free. All four remaining physical pairs pay their owners' true favorite floors, giving the four-pair completion.
* If \(D\) holds both \(x,y\), its true receipt buys every atom. Only another row's triple could cause a debt. If a literal pair head of that triple costs more than the true \(x+y\) receipt, give \(D\) that pair, the former triple owner \(x\) with its remaining atom, and leave \(y\) free. The other two pairs keep their native floors and again four paired floors apply. Without such a debt the virtual allocation already restores.

## Bare \(x\): an exact obstruction to the simple custody moves

If \(D\) holds \(x\) bare and \(y\) is bare, swap the bare anchors. Otherwise the modified \(D\) receipt is \(y_D\), so its literal comparisons force the old \(y\) packet \(Y\) to be an exact pair: a larger packet would expose \(y\) with a positive companion. Let \(A\) hold \(Y\), and let the other majority rows hold \(P,Q\); the pure packets \(P,Q\) have total width six.

If both other majority rows pay their own \(x\) floors, swap \(x,y\) without changing packet sizes. Those two rows can buy the new exposed atom \(x\), \(A\)'s receipt grows, and \(D\) can still buy the old pure heads from true \(y\).

For a different return give \(D\) the old \(Y\) whole. If \(x_A\ge\max(H_A(P),H_A(Q))\), give \(A\) bare \(x\) and keep the old pure packets. The \(D\) receipt grows relative to its virtual receipt; the other majority rows now see exactly the old literal physical heads. If \(F\in\{P,Q\}\) maximizes the actual head at \(A\), has \(H_A(F)>x_A\), and its former owner \(B\) had \(F_B\le x_B\), give \(A:F\) and \(B:x\) instead. Then \(A\)'s new whole receipt buys all competing heads (including the singleton heads from \(Y\)), and \(B\)'s own receipt improves without any newly exposed heads.

Consequently, in any hypothetical positive strict-peak counterexample, *every* EFX allocation of the modified profile gives \(D\) bare \(x\), puts \(y\) in a pair at a majority \(A\), and has exactly one of the other two majority rows below its \(x\) floor. The other one must hold a pure packet with width at least three and with an \(A\)-head strictly above \(x_A\) and strictly above the below-floor packet's head at \(A\). Otherwise one of the returns just proved works. The allowed widths of the two pure packets, in that order, are \(3/3,4/2,5/1\). This does not eliminate the surviving configurations.


## The native pure packet must pay its own holder even after deletion

In the only surviving arrangement call the native pure packet \(Q\) at \(C\), and call the other pure packet \(P\) at \(B\). Because the old \(A:Y\) paid the strict objection to \(Q\), \(Y_A>x_A\) as well. The simple custody return \(A:Q,\ C:x,\ B:P,\ D:Y\) fails only if \(C\)'s bare \(x\) fails one of the two old heads \(H_C(Q),H_C(P)\): \(A\)'s whole new receipt pays every rival head by the choice of \(Q\) and the strict \(x_A\) floor; \(B,D\) keep their old relevant guards; and \(C\)'s new receipt pays both atoms of \(Y\).

When \(P\) has size at most two, \(H_C(P)\le x_C\) is automatic. In the \(3/3\) case, if \(H_C(P)>x_C\), give \(C\) the corresponding actual pair in \(P\), give \(A\) its chosen actual pair in \(Q\), keep \(D:Y\), and give \(B\) bare \(x\) with one of the two refunded atoms. These are four genuine native pairs, leaving the other refunded atom free. Thus in a surviving profile \(H_C(Q)>x_C\): both \(A\) and \(C\) strictly fund an actual deletion head of the *same* packet \(Q\), not merely the packet's whole receipt.

In particular, in the \(3/3\) shape every majority row's own \(x\) weakly buys every pair of \(P\). It is immediate at \(B\), whose whole \(P\) was strictly below \(x_B\). A paid pair of \(P\) at \(C\) was just excluded. A paid pair of \(P\) at \(A\) could be paired with the paid \(C\)-head of \(Q\), by the same four-pair entrance. These are added necessary restrictions in the surviving shape, not an exclusion of that shape.


The deficient whole \(P\) is also strictly below \(y_D\) at the minority. If \(P_D\ge y_D\), give \(D:P\) and \(B:x\), keep \(A:Y,C:Q\). At \(D\) the new receipt covers the old heads of \(Y,Q\) from its virtual \(y_D\) budget; \(B\) raises its own receipt and the only additionally opposed packet is its old \(P\), whose whole value was already strictly below \(x_B\). At \(A,C\) the physical rival heads have not changed. This is a direct complete return, with no use of the four-pair theorem.


In the \(3/3\) shape, the whole \(P\) is in fact strictly below the favorite at **all four** rows. The inequalities at \(B,D\) were already forced. If \(P\) pays the true favorite at \(A\) or \(C\), give that majoritarian \(P\), and give the other its actual strict native pair in \(Q\). Use the two remaining physical tail atoms (the old pad of \(Y\) and the omitted atom of \(Q\)) to pad \(x\) at \(B\) and \(y\) at \(D\), one each. Every receipt pays its true greatest atom. The only additional comparisons are the pair heads of \(P\), bought by the earlier majority caps and \(D\)'s old modified \(y_D\) guard. This finishes. Additionally, no majority row can have a native pair disjoint from a native pair at a different majority row on these six labels: put those two pairs at their sponsors, keep \(D:Y\), and give the third majority \(x\) with one physical spare. Four paired floors would apply. In particular, for a selected native pair in \(Q\) at one of \(A,C\), the other row caps all pairs among \(P\) and the returned atom.


### Select which tail to keep with the minority favorite in the 3/3 shape

Continue in \(3/3\), with all four rows strictly below their own favorite values on the whole \(P\). Select \(R=Q-q\) as an actual maximum two-head of \(Q\) at \(A\); it strictly pays \(x_A\), and \(q\) is an \(A\)-cheapest physical atom of \(Q\). Let \(u\) be the old \(y\)-pad. Give \(D\) \(y+w\), where \(w\) is its more valuable of \(q,u\), breaking equality arbitrarily, and set \(T=P+v\) for the other physical atom \(v\).

Every majority row's \(x\) pays all pairs of \(T\). For \(v=u\), any native pair of \(T\) is disjoint from both \(A\)'s and \(C\)'s native pair of \(Q\); use one at a distinct sponsor. For \(v=q\), a native pair of \(T\) at \(B\) or \(C\) is disjoint from \(A:R\). At \(A\) itself, an above-\(x_A\) pair of \(T\) must contain \(q\) and a \(P\) atom. It is disjoint from any \(C\)-native pair of \(Q\) not containing \(q\); if the chosen \(C\)-native pair contains \(q\), substitute its omitted \(Q\) atom for \(q\) in \(A\)'s proposed pair. That atom is no cheaper at \(A\), and the new \(A\) pair is disjoint from the chosen \(C\) pair. Each possibility gives four native pairs by giving the other shared agent \(x\) plus a pad and \(D\) \(y\) plus a different pad. Also \(D\)'s \(y+w\) buys every literal head of \(T\): such a head is \(P\) itself or at most the whole \(P\) plus \(v\), and \(P_D<y_D\), \(v_D\le w_D\).

Try \(A:R,\ B:T,\ C:x,\ D:y+w\). The whole \(T\) keeps \(B\)'s old guard on atoms of \(Q\) and both \(y,u\); therefore \(B\) covers every new opposing atom even if it is below \(x_B\). The only possible vetoes are at \(C\) or \(A\) against an actual triple of \(T\). If \(C\) has a veto, give it its actual triple, keep \(A:R\), and use the only spare from \(T\) to pad \(x\) at \(B\). All own receipts then buy their true favorite atoms, and all literal pair heads of the new triple were already paid.

Thus the allocation test proves the direct return if \(A,C\) both buy the old \(T\) heads, or if \(C\) has a genuine veto. The remaining issue for this return is an \(A\)-veto without a \(C\)-veto.


### Use the native source holder's cut with the old minority pad

Let \(R_C=Q-q_C\) be an actual maximum literal pair at \(C\) as a second cut, so \(q_C\) is \(C\)-cheapest in \(Q\) and \(R_C\) pays the true \(x_C\) floor. All three majority rows cap every pair of \(P+q_C\) by the same disjoint-pair and omitted-atom exchange just used with \(A,C\) reversed. Suppose a row \(I\) equal to \(A\) or \(B\) funds its own \(x_I\) with a physical triple \(U\subset P+q_C\). Try \(C:R_C,\ I:U,\ D:Y\), and give the last majority \(x\) with the one omitted atom of \(P+q_C\). All own budgets are native and the majority rows buy every actual head. If \(D\) vetoes \(U\), it can instead spend its actual two-head of \(U\) (strictly over \(Y_D\), hence native), give \(A\) its original true-native \(Y\), keep \(C:R_C\), and give \(B\) \(x\) with a remaining atom from the two physical atoms not in that \(D\)-head in \(P+q_C\). One physical atom remains free and the four paired floors finish. Thus in a remaining profile both \(A\) and \(B\) cap every triple of \(P+q_C\) at their shared-favorite floor, with strictness if a weak native triple is included in the test.

Because \(q_A=q\) is \(A\)-cheapest in \(Q\), this also rules out an \(A\)-veto in the preceding construction whenever \(v=q_A\): every triple of \(P+q_A\) is paid already from \(x_A\). Consequently, in any surviving \(3/3\) profile, \(D\) strictly prefers \(q_A\) to \(u\) (on a tie choose \(w=u\)), and the only remaining veto of that construction is at \(A\), against a triple in \(P+u\) strictly more expensive than \(R_A\). It contains \(u\), and \(u_A>(q_C)_A\), since otherwise substituting \(q_C\) would contradict the preceding cap. No whole \(3/3\) closure is claimed.


One more custody choice forces a strict minority ordering of the two omitted atoms around the old pad. The surviving \(A\)-veto supplies an actual native triple \(F_A\) of \(P+u\) containing \(u\). If \(D\) weakly prefers \(q_C\) to \(u\), give \(C:R_C,\ A:F_A,\ D:y+q_C\), and give \(B\) \(x\) plus the one unused atom of \(P\). This is physically complete. Every majority buys every pair of \(P+u\) by the earlier disjoint-pair argument; \(D\) buys them from \(P_D<y_D\) and \(u_D\le(q_C)_D\). All recipients are native, so cover every exposed atom. Consequently any residual of this \(3/3\) route has
\[
 (q_C)_D<u_D<(q_A)_D.
\]
The strict signs refer to the actual two physical cheapest omissions chosen at \(C,A\); no comparison at one row is transferred to another.


## The \(5/1\) profile reduces to the \(4/2\) profile at the same prices

Suppose the normalized modified allocation has pure packet \(Q\) of size five at \(C\) and bare pure \(z\) at the deficient majority \(B\). The actual native self-head \(H_C(Q)>x_C\) proved above lets \(C\) give its own least-valued physical atom \(t\) of \(Q\) to \(B\). Put \(C:Q-t\) and \(B:z+t\), leaving the modified \(D:x\) and \(A:Y\) fixed. This is a complete EFX allocation at the **same modified prices**. In fact \(C\) keeps at least \(x_C\), so covers the newly exposed pair atoms. \(A\)'s unchanged \(Y\) pays \(x_A\), and the modified \(D\) bare \(x\) pays every atom at \(D\), so both pay the new pair heads. Their rival pure source has only shrunk. The \(B\) receipt increased and its competing heads have not increased.

Apply the already verified normalization to this \(4/2\) witness. If \(B\) is now native, the both-native exit applies. Otherwise any hypothetical original counterexample must still satisfy the \(4/2\) bare-custody conditions for this new witness. Thus no distinct \(5/1\) proof is necessary; the two remaining widths to deal with in this reduction are \(3/3\) and \(4/2\). This is a reduction within the sole remaining top-level favorite pattern, not a change to the five-pattern denominator.
