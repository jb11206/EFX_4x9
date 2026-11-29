# Two favorite clans: complete under all four pure-pair caps

## Scope

Four nonnegative additive rows \(A,B,C,D\) have selected favorite physical goods \(x,x,y,y\), where \(x\ne y\), and seven other (pure) goods \(L\). At every row all pure pairs cost at most its native favorite \(f_i\). There is no pure-three cap assumption in any row. There is a complete EFX allocation including every physical deletion, zero-priced or not.

Use \(H_i(S)=\max_{s\in S}(S-s)_i\), the priced head of a nonempty set, and call a pure triple paid at a row if its value is strictly more than its native favorite. A scalar cut buys the other's head on both sides at the cutter; the chooser at another row takes its greater whole. Descending deals to the cheaper side, with a tie to the shorter side, give a scalar cut, since the newest good is one of its side's cheapest and the side was not dearer before that addition.

## Intersecting families and all opposite complement vetoes

Any two disjoint triples \(T,U\) paid in opposite clans finish immediately: give both to their owners, native \(x\) bare to the \(x\)-mate and native \(y\) padded by the remaining atom to the \(y\)-mate. All positive heads are pure two-heads or pair atoms; each receipt is at least its native favorite.

If two \(x\)-rows have disjoint paid triples \(T,U\), give them those, \(C:x+t,D:y\) (with \(t\) last). Only \(C\) can owe. If so choose its dearest actual rival two-head \(E\), let \(T=E+a\) after symmetric orientation, and give the \(T\)-owner \(x+a\), \(U\) its old owner, \(C:E+t,D:y\). At \(C\), the new head-spend pays both \(x_C\) and \(a_C\) (the omitted atom was cheapest in \(T\)) and the other triple's head. Others are guarded by native favorite and pure-pair caps. The same argument applies after interchanging the two clans. It uses only pure-pair caps, including for the bare observer, because every triple has only a pure two-head.

If one row has two own disjoint paid triples \(T,U\), with seventh atom \(t\), choose the greater of the two physical top triples in \(T+t\), \(U+t\) at that row, say \(V\subset T+t\). Then \(V\,|\,L-V\) is a scalar \(3/4\) cut: the complement contains \(U\), which pays a pure two-head, and its pure three-head is at most \(\operatorname{Top}_3(U+t)\le V_i\), since the atom omitted from \(T+t\) costs at most \(t_i\). Let an opposite-clan row whole-choose, leaving both native mates bare. Both bare rows can cover the width's pure three-head because their paid triples must meet \(V\), by the cross-row disjoint cases above and the fact that \(V\) is paid at its cutter. They pay the other pure two-head by the original cap.

Thus we may assume the union of all paid-triple families is intersecting. For any paid triple \(T\) and opposite row \(J\), if \((L-T)_J\ge H_J(T)\), give \(T\) to its owner, \(L-T\) to \(J\), and bare native anchors to the two mates. The paid owner and both bare rows guard the width's pure three-head because the complement has no paid triple at any row. The bare rows also cover the other pure pair. Hence in a residual every opposite row strictly vetoes every such whole complement.

## Same-clan complement reversal

We may choose any physical scalar cut \(P\,|\,W\) at \(C\), short side \(P\). Each \(x\)-paid triple meets \(P\): a \(T\subset W\) instead would have \((L-T)_C\ge P_C\ge H_C(W)\ge T_C\), impossible. Thus both \(x\)-rows pay every pure three-head contained in \(W\) from native \(x\).

Suppose a paid triple \(Q\) of \(C\)'s own mate \(D\) lies in \(W\). Write \(V=L-Q\). It contains \(P\), so \(V_C\ge P_C\ge H_C(W)\ge H_C(Q)\). At \(A\), the universal opposite veto for \(D\)'s paid triple gives \(Q_A\ge H_A(Q)>V_A\ge H_A(V)\). Hence give \(A:Q,C:V,B:x,D:y\). Both bare rows pay the \(V\)-head by union intersection (a paid triple in \(V\) would be disjoint from \(D\)'s paid \(Q\)), and pay the \(Q\)-head by pure2. The two active comparisons were just established. Thus the residual after choosing a \(C\)-scalar cut also has a restricted cap: \(D\)'s favorite pays every pure triple supported on its large side \(W\). This is not a global pure-three cap.

## The \(C\) scalar router

If \(C\) has a \(3/4\) scalar cut, use any \(x\)-row as whole chooser and keep bare \(x\) and \(D:y\). The restricted width-three cap guards the former and the same restricted cap on \(W\) guards \(D\).

If \(C\) has a \(2/5\) scalar cut \(P\,|\,W\), for each \(x\)-row \(i\) let \(u_i\) be its cheapest physical \(W\)-atom. If one accepts \(W-u_i\) against \(H_i(P+u_i)\), give those to \(i,C\), with bare native mates. \(C\)'s old scalar \(P\) covers the rival width, \(x\)-mate guards \(W\)-supported triples, and \(D\) has restricted cap3 on \(W\). If both trials strictly reject, then \((W-t)_i<(P+t)_i\) for every \(t\in W\) and both \(x\)-rows: \(W-u_i\) largest crop, \(P+u_i\) smallest prefixed receipt, and \((W-u_i)_i<H_i(P+u_i)\le(P+u_i)_i\). Return to old \(C\)-scalar \(P\,|\,W\) with \(A\) choosing, \(B:x,D:y\) bare. If no bare veto, done. Any veto is a width head \(U=W-t\). A \(B\) veto gives \(B:U,C:P+t,A:x,D:y\); the old \(C\)-scalar pays \(H_C(U)\), \(B\) funded pays the pure two-head, and the bare mates guard as before. A \(D\) veto gives \(D:U,A:P+t,B:x,C:y\); \(A\)'s failed-trial inequality buys \(U\) whole, \(D\) pays the pure two-head, \(B\) guards \(W\)-supported triples, and \(C\) does too because \(y_C\ge P_C\ge H_C(W)\). Both simultaneous vetoes can be handled by either repair.

Otherwise any \(C\) scalar cut is singleton versus six. Its singleton \(h\) satisfies \(h_C\ge\operatorname{Top}_5^C(L-h)\); equality would permit putting the cheapest outside atom with \(h\), obtaining a scalar \(2/5\) cut (each side pays the other's head). Thus \(h_C>\operatorname{Top}_5^C(R)\) for \(R=L-h\). By the preceding short-side and reversal reductions, every paid triple at either \(x\)-row or at \(D\) contains \(h\). Thus all three guard all pure triples on \(R=L-h\) from their native anchors.

## The strict \(C\) mark

For either \(x\)-row \(i\), try \(i:U\) its top four in \(R\), its mate bare \(x\), \(C:h+(R-U)\), and \(D:y\) bare. The bare \(x\) covers the pure three-head on \(U\) and the pure two-head of \(C\), \(C\) strictly dominates all outside pure heads from \(h\), and \(D\) uses its restricted pure-three cap on \(R\) for the head of \(U\) and its global pure-two cap for the head of \(C\). Only \(i\) may owe. If neither trial works, the sole possible head debt yields
$$
h_i+r_5^i>\operatorname{Top}_4^i(R)\qquad(i=A,B),
$$
where \(r_5^i\) is its fifth-ranked price in \(R\): the pure pair of omitted atoms is already bought by the top-four receipt, and the most expensive possible mixed head is \(h_i+r_5^i\).

Now any \(D\)-paid pure four-set \(Q\subset R\) suffices. Write \(R-Q=\{t,u\}\), ordered \(t_B\ge u_B\); then \(t_B\ge r_5^B\). Try \(A:x,B:h+t,C:y+u,D:Q\). Bare \(A\) pays pure three-heads in \(R\) and all atoms. \(C\) buys the pure head of \(Q\) by \(C\)-dominance and all exposed atoms by favorite; \(D\) buys all exposed atoms by its paid \(Q\). At \(B\), \(h+t\) pays the \(Q\)-head and \(u_B\) from the displayed strict inequality; only exposed \(y\) can fail. In that event use \(A:x,B:y,C:h+t+u,D:Q\). \(B\)'s \(y_B>h_B+t_B>\operatorname{Top}_4^B(R)\) covers \(H_B(Q)\) and \(H_B(h+t+u)\), since \(t_B+u_B\le\operatorname{Top}_4^B(R)\). \(A\) buys the same heads by restricted cap3 and global pure2, \(C\) dominates the \(Q\)-head, and \(D\) funds the pure two-head of \(C\).

In the residual \(D\) therefore buys every pure four-head in \(R\) from \(y_D\). If an \(x\)-row \(B\) has \(\operatorname{Top}_4^B(R)>x_B\), choose \(t\) among \(A\)'s physical top five on \(R\) and outside \(B\)'s physical top four. Let \(C\) keep dearer-at-\(C\) of \(h,x\) bare, give \(A\) the other padded by \(t\), \(B:R-t,D:y\). \(A\)'s pair buys the pure four-head by the displayed bound even if its anchor is \(h\). \(B\) retained its top four above favorite and buys both pair atoms. \(C\)'s bare price is at least \(h_C\) and buys the pair exposures by its dearer choice and dominance. \(D\) has the restricted pure-four cap and buys both atoms from its favorite.
Otherwise both \(x\)-rows have \(\operatorname{Top}_4^i(R)\le x_i\).

If \(D\) has a paid pure five \(Q\subset R\) and \(t=R-Q\), compare \(h_B+t_B\) to \(H_B(Q)\). If it pays, give \(A:x,B:h+t,C:y,D:Q\). \(A\)'s cap4 and \(C\)'s dominance guard the width, \(D\)'s paid set buys both pair atoms, and \(B\) buys the width head by choice. If it fails, give \(A:x,B:Q,C:h+t,D:y\). \(B\)'s whole buys both atoms from the strict veto, \(A,D\) have cap4, and \(C\) dominates the width head.
If \(D\) has no paid pure five in \(R\) but one \(x\)-row has one, give that row the paid five, the mate \(x\) bare, \(C:h+\)omission, and \(D:y\). The paid receipt covers pair atoms, both bare rows cap the width head, and \(C\) dominates it.
Finally if neither \(x\)-row nor \(D\) has a paid pure five in \(R\), give \(R\) all six to one \(x\)-row, \(x\) bare to the other, \(h\) bare to \(C\), and \(y\) bare to \(D\). All positive deletions are pure five-heads on \(R\), each bought by its guard.

Every threshold is weak unless it follows from an actual failed inequality. Ties in pure rank, favorite choice, and the scalar cut are allowed.
