# One defective row: the capped mate's two disjoint paid triples

Rows \(A,B,C,D\) choose physical favorites \(x,x,y,y\), respectively, and only \(C\) can exceed favorite on a pure pair. Let \(D\) have two disjoint pure triples \(T,U\) each strictly exceeding \(y_D\), and let \(t\) be the seventh pure atom. This covers the outstanding own-row disjoint exit in the one-missing-pair-cap proof. All comparisons are at the original valuations.

Use \(H_i(S)\) for the greatest physical one-deletion price. The exact [opposite-disjoint reserve proof](two-clans-one-pair-defect-opposite-disjoint-complete.md) may start from \(i:T,j:x,C:y+t,D:U\) even if \(T_i<x_i\): it only requires \(i\) to be initially guarded and, for the native-D head spend, to buy the newly exposed omitted \(U\)-atom. This is automatic if \(T_i\ge U_i\) and \(T_i\ge\max(y_i,t_i)\). The proof in that note thereafter uses only its displayed original-price inequalities.

## Entrance

If at either \(x\)-row \(i\) its greater whole of \(T,U\) costs at least both \(y_i,t_i\), give it that triple, \(D\) the other, \(C:y+t\), and its mate \(x\) bare. The \(x\)-holder is guarded and buys any newly exposed other-triple atom; \(D\) has its native favorite floor, and the prior opposite-disjoint reserve proof applies if \(C\) objects. Relabeling \(T,U\) is harmless because both are paid at \(D\).

We may thus assume \(\max(y_i,t_i)>\max(T_i,U_i)\) for both \(x\)-rows. If \(C\)'s greater whole from \(T,U\) reaches its original \(y_C\), give \(C\) that triple, \(D\) the other, one \(x\)-row \(y+t\), and its mate \(x\) bare. \(C\)'s whole choice buys the other head and the pair atoms; \(y+t\) buys both pure heads from the displayed inequality.

Now \(T_C,U_C<y_C\). If some \(x\)-row \(i\) has \(t_i\ge y_i\), then \(t_i>\max(T_i,U_i)\). Choose \(r\) a \(C\)-greatest atom in \(T\); give \(i:t+(T-r),C:y+r,D:U\), and the mate \(x\) bare. At \(i\), \(t_i\) already buys both exposed atoms and the other pure head; at \(C\), \(y+r\) buys \(H_C(U)\) and every pair in \(t+(T-r)\), since \(t_C\le y_C\), \(r_C\) is greatest in \(T\), and \(T_C<y_C\). The native guards use pure2. The only residue is therefore
\[
y_i>\max(t_i,T_i,U_i)\quad(i=A,B),\qquad y_C>\max(T_C,U_C).
\]

## A physical three-versus-two market

The following argument depends only on disjoint paid \(D\)-triples \(G,K\), spare \(b\), and the side prices \(G_j,K_j<y_j\), \(b_j\le y_j\) at \(j=A,B,C\). In particular it applies to either original group \(G\in\{T,U\}\), \(K\) the other and \(b=t\).

For \(r\in G\), write \(Q=b+(G-r)\); use \(D:K\) and one native \(x\)-mate bare. If one of \(C\) and the other \(x\)-row \(i\) can buy \(y\) from \(Q\), and the other can pay \(H(Q)\) from \(y+r\), assign those two packets accordingly. The pure-triple holder buys the pair atoms and the other \(D\)-triple head from its \(y\)-floor, because \(r_j\le y_j\) and \(K_j<y_j\). The short side buys the \(D\)-head from \(y\). Both native guards buy every exposed atom and pure two-head. 

To describe failure, set \(d_j=y_j-b_j\) for \(j=A,B,C\), and
\[
P_j=\{r\in G:(G-r)_j\ge d_j\},\qquad
S_j=\{r\in G:\max_{g\in G-r}g_j\le d_j+r_j\}.
\]
\(P_j\) is exactly the funded triple condition; \(S_j\) is the short guard, since the pure pair \(G-r\) costs below \(y_j\). We need \(P_i\cap S_C\) or \(P_C\cap S_i\) nonempty. Every maximum of \(G\) in row \(j\) belongs to \(S_j\), and \(d_j\ge\max_j(G)\) implies \(S_j=G\). If \(P_i\ne\varnothing\) but both intersections are empty, \(S_C\ne G\) so \(d_C<\max_C(G)\); then \(P_C\) contains every omission except possibly the physical unique \(C\)-maximum. Symmetrically \(P_C\ne\varnothing\) implies \(d_i<\max_i(G)\) and \(P_i\) contains every omission except possibly the physical unique \(i\)-maximum. Since \(S_i,S_C\) contain their maximum atoms and neither intersection is allowed, there must be a common unique physical maximum \(w\) in both rows, with \(P_i=P_C=G-w\) and \(S_i=S_C=\{w\}\). The same reasoning if starting from \(P_C\ne\varnothing\) proves the dichotomy. Applying it to both \(x\)-rows, either all three \(P_j\) are empty, or the common mark \(w\) is the same in all three and
\[
b_j+w_j>y_j+\max_{g\in G-w}g_j\qquad(j=A,B,C).
\]

In this latter, aligned case write \(G-w=\{r,s\}\) with \(r_C\ge s_C\). Try \(i:b+w,C:y+r,D:K+s\) and its \(x\)-mate \(j:x\) bare. \(C\)'s \(y+r\) buys the width head since \(H_C(K+s)\le K_C+s_C<y_C+r_C\), and pays both other pair atoms. \(i\)'s \(b+w\) pays the width head by \(K_i<y_i\) and the displayed strict gap, and buys the other pair atoms. \(D\)'s paid \(K\) covers pair atoms. If \(j\) vetoes, take its actual width head \(F\subset K+s\) of size three, \(F_j>x_j\), and let \(u=(K+s)-F\). Give \(j:F,i:x+u,C:b+w,D:y+r\). \(C\)'s pair buys \(H_C(F)\le K_C+s_C<y_C+r_C<b_C+w_C\) and all pair atoms by its original favorite. \(i,D\) have native favorite floors and pure2; \(j:F\) buys every pair atom including physical \(x\). So alignment finishes.

If the market has not supplied a construction, all \(P_j\) are empty and therefore \(H_j(G+b)<y_j\) at all three rows: every pure triple in the four-item set either is \(G\) or is an unfunded \(b+(G-r)\).

## Second market and final scalar

Run the market at \((G,K,b)=(T,U,t)\) and \((U,T,t)\). If neither exits, then \(H_j(T+t),H_j(U+t)<y_j\) for \(j=A,B,C\). At \(D\) choose the larger priced physical top triple \(V\) from \(T+t\) and \(U+t\), say \(V\subset T+t\), with omitted \(s\), and put \(W=U+s\). This is a scalar \(3/4\) cut: \(V_D\) dominates the width head because \(s_D\le t_D\); \(W_D\ge U_D>y_D\ge H_D(V)\). Both \(V,U\) are paid at \(D\). For \(j=A,B,C\), \(V_j<y_j\) by the first market outcome, \(U_j<y_j\) from the entrance, and \(s_j\le y_j\) because \(s\in T+t\) and these row prices are bounded from the entrance.

Apply the identical market again with \(G=U,K=V,b=s\). It either supplies a construction or proves \(H_j(W)<y_j\) at all three rows. In the last case let \(C\) choose the greater whole of the \(D\)-scalar cut, \(D\) take the other, and give \(x,y\) bare to the two \(x\)-rows. Either \(x\)-row can hold foreign \(y\) because both pay every width head and short head from \(y_i\); the native \(x\)-holder has \(x_i\ge y_i\). Both active rows face only these pure opposite heads since the anchors are bare.

All choices preserve physical goods, and equality in ranking, paid pair tests, or native favorites needs no perturbation.
