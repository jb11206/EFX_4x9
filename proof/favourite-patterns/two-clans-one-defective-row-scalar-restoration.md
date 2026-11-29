# One defective row: restore original prices in the scalar cut

Rows \(A,B,C,D\) select physical favorites \(x,x,y,y\) on nine goods, with seven pure goods \(L\). Only \(C\) can fail the pure-pair cap. In a synthetic copy raise only \(y_C\) to \(M=\operatorname{Top}_2^C(L)\) if this is larger. All four synthetic rows have pure-pair caps. Call a pure triple paid if it strictly exceeds the relevant row's synthetic favorite. Use the restricted width caps proved in the [one-defective-row router](two-clans-one-defective-row-complete.md): at its selected physical cut, every pure three-head supported on the wide side is bought from the original native favorite at each of \(A,B,D\). No complementary veto beyond that router is assumed.

An allocation EFX synthetically remains valid after restoring \(y_C\) if \(C\) does not own \(y\). All other rows are unchanged; the restored rival comparison at \(C\) can only become cheaper. When \(C\) owns \(y\), test its receipt at the old price.

Use the pure scalar cut \(P\,|\,W\) at \(C\), short side \(P\), with the restricted cap3 on \(W\) above, and the resulting layouts from the [proof for all-pure-pair caps](two-clans-all-pure-pair-caps-complete.md). The \(3/4\) scalar proof and every \(2/5\) branch other than the spend of an actual \(D\)-paid width head keep \(C\) pure. In a singleton scalar cut, if equality on the five-head occurs, convert to \(2/5\) as usual. Otherwise let \(h\) be the pure singleton mark and \(R=L-h\). In the complete common-\(h\) router of the all-pair-caps proof, all branches with \(C\) holding \(y\) use it as a bare singleton against a pure head in \(R\), or as a pair \(y+u\) against a pure head in \(R\) and exposed pure atoms. The true price \(y_C\ge h_C>\operatorname{Top}_5^C(R)\) buys all of these. All other allocations restore immediately.

## The \(2/5\) actual \(D\)-width veto

At the pure scalar \(P\,|\,W\), let \(u_i\) be an \(i\)-cheapest \(W\)-atom at an \(x\)-row \(i\). Both \(x\)-rows' cheapest-pad trials rejected width, so for all physical \(t\in W\)
\[
H_i(P+t)\ \ge\ H_i(P+u_i)\ >\ (W-u_i)_i=H_i(W).
\]
Let \(U=W-t\) be an actual \(D\)-paid four-head, so \(U_D>y_D\). In every recut below, the bare \(x\)-row and any native \(D\) anchor buy all pure-three heads supported on \(W\) by their restricted cap.

If \(U_C\ge H_C(P+t)\), give \(C:U,\ i:P+t,\ j:x,\ D:y\). \(i\)'s receipt buys \(U\) whole by the displayed bound; \(j,D\) buy all heads by restricted cap3 and global cap2.

Otherwise put \(E=\) the physical top pair of \(P+t\) at \(C\), \(a=(P+t)-E\). Then \(E_C>U_C\). If \(E_C\le y_C\) at the original price, the old outlet \(C:y,\ i:P+t,\ j:x,\ D:U\) is safe: both positive heads at \(C\) cost at most \(E_C\). The rest of the original outlet uses only original prices.

Suppose \(E_C>y_C\). If \(y_i\ge E_i\) at some \(x\)-row \(i\), give \(C:E,\ i:y+a,\ j:x,\ D:U\). \(i\) buys \(U\) whole because \((y+a)_i\ge(P+t)_i>H_i(W)\ge U_i\), and buys both atoms of \(E\) from \(y_i\ge E_i\). \(C\)'s \(E\) buys the pure head of \(U\), \(y_C\), and \(a_C\); the last holds already because \(y_C\) is its original favorite. \(D\)'s paid receipt and \(j\)'s bare native favorite cover all their heads.

Now both \(x\)-rows have \(y_i<E_i\le H_i(P+t)\). Take either \(i\) and its true physical top pair \(F\subset P+t\), with omitted \(b\). If \(b\in P\), then \((y+b)_C\ge P_C\ge H_C(W)\), using the original \(y_C\ge(P-b)_C\). Give \(C:y+b,\ i:F,\ j:x,\ D:U\); the same layout works for \(b=t\) if \((y+t)_C\ge H_C(U)\). At \(C\), the sole positive non-atomic head is bought by the condition; \(i\)'s receipt \(F_i=H_i(P+t)>H_i(W)\) buys the width's head, original \(y_i<F_i\), and omitted atom \(b_i\) (cheapest of three). \(j,D\) cover their heads from their favorite floors and restricted capacity on \(W\).

Finally \(b=t\) and \((y+t)_C<H_C(U)\). Choose \(Q\) an actual three-head of \(U\) at \(C\), and \(a'=U-Q\). Give \(C:Q+t,\ i:P,\ D:y+a',\ j:x\). \(C\)'s receipt exceeds its original favorite and buys all pair exposures. \(i\) has \(P_i=H_i(P+t)>H_i(W)\), buying the \(W\)-supported head of the new width and both pair atoms because \(y_i<E_i\le P_i\) and \(a'_i\le H_i(W)\). \(D,j\) buy the width head by restricted \(W\)-cap3 and the other pair exposures by favorite. All four comparisons use the true \(C\)-price.

All choices are physical; ties in cheapest/top pair and comparisons are allowed. No initial synthetic disjoint or opposite-complement exit is invoked in this excerpt.
