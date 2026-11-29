# Completion of the strong-B low-five branch

Rows A,B have physical favorite x, C has y, D has z, all three distinct. Let L be the six other physical labels. Values are finite, nonnegative and additive and heads mean the maximum over **physical** single deletions. Assume the no-four-paired-floor-seed/no-shifted-Hall setting from the rank-three reduction, the D-pure-two cap \(z_D\ge\operatorname{Top}_{2,D}(L)\), and the strong B cap \(y_B\ge\max(z_B,\operatorname{Top}_{3,B}(L))\). For q D-greatest in L, let \(M=L-q\). The low-five branch has \(M_i<\max(z_i,q_i)\) at A,B,C and \(M_D<z_D\). **Then complete EFX exists.** This result is only for the strong B cap, not every high B price on M.

First apply the [all-legal five-block theorem](no-hall-high-b-all-legal-five-blocks.md) to every D-legal omitted pad. It either constructs an EFX allocation, or every such pad p satisfies \((L-p)_i<\max(z_i,p_i)\) for A,B,C and \((L-p)_D<z_D\). An omitted pad is D-legal if \(z_D+p_D\ge\operatorname{Top}_{3,D}(L-p)\) and \(p_D\ge\min_D(L-p)\). In particular the physical D-second and D-third labels m,n are legal. Let \(G=\{q,m,n\}\), \(R=L-G\). At each shared row and C, omit its cheaper of m,n. Its five-block contains the other and therefore pays the omitted pad, so its failed floor forces that five-block strictly below \(z_i\). Both five-blocks omitting m or n are consequently below \(z_i\) at *every* row. In particular \(q_i<z_i\) at A,B,C, and the low-five bound now gives \(M_i<z_i\) there, as also at D. Thus every pure set avoiding any one of G is strictly below z at every row. This includes every pure pair, and in particular the two-head of G.

The [mandatory-triple theorem](no-hall-high-b-three-mandatory-labels.md) already closes the case that G pays a shared favorite x, or G pays C's favorite y. Hence take \(G_A<x_A,G_B<x_B,G_C<y_C\). If \(G_D\le z_D\), the [pure payment cardinality theorem](no-hall-pure-four-cardinality-market.md) applies: no strict pure three-set can pay x at A, y at B (by the B cap), y at C, or z at D, so the least strict pure payment cardinality for its four thresholds is at least four. Thus suppose \(G_D>z_D\).

For d D-greatest in R, if \(z_D+d_D\ge G_D\), d would be a D-legal pad: \(d_D\ge\min_D(L-d)\), and G is the D-greatest pure triple in \(L-d\). But its residual five-block \(L-d\) contains G and cannot be below z at D. Consequently
\[
 G_D>z_D+\max_D R.
\tag{1}
\]
If either shared row has an actual charge \(z_i+r_i>x_i\) for an \(r\in R\), give it that pair, the other shared row x with one of the other R pads, C:y with the last pad, and D:G. Each observer reaches its own favorite floor. The only non-atomic head is G's pure pair, below z throughout. Thus assume both shared naked x floors buy every z-plus-one R mixed pair.

## A D cut with two pads on z

If \(G_D<z_D+\operatorname{Top}_{2,D}(R)\), use the cut \(U=G+t\mid Z=z+r+s\), where r,s are D's two greatest R labels and t is the remainder. At D, \(H_D(U)=G_D<Z_D\), while \(H_D(Z)=z_D+r_D<G_D\le U_D\) by (1). A:x and C:y buy H(U), since the only U head containing all three mandatory G labels is G itself, and all others are below their z-price. If these bare rows also buy H(Z), freeze them, let B whole-choose U or Z, and D take the other scalar side. Neither naked packet exposes an atom.

If A or C refuses Z, give the first such observer its expensive actual pair \(P\subset Z\), give D U and let \(w=Z-P\). For an A refusal give B:x+w and C bare y; for C refusal give B:y+w and A bare x. The new pair owner has an improved favorite floor and buys H(U) and all atoms. The other naked row already bought H(U). B pays every pure three-head from x or y, and buys all exposed atoms (on the y option, x is naked). D's U pays its favorite floor and thus both pairs' atoms. No assumption about the other guard's former Z veto is needed.

## The strong D wing: a two-row anchor market

Now take \(G_D\ge z_D+\operatorname{Top}_{2,D}(R)\), and keep \(D:G\). It buys every y- or z-plus-one or -two mixed head and every pure subset of R: both anchors are priced at most z on D's row, and \(R_D<z_D\).

For i=B,C, write \(\delta_i=y_i-z_i\ge0\). With a single pad t on y and the two other pads on z, define exact omission sets
\[
 S_i=\{t\in R:\delta_i+t_i\ge\max_i(R-t)\},\qquad
 T_i=\{t\in R:(R-t)_i\ge\delta_i\}.
\]
The y-pair owner i buys the z-triple's head iff \(t\in S_i\), since all R atoms are below z at i. The z-triple owner i buys the y-pair's exposed atoms iff \(t\in T_i\), since y is at least every R atom at i. These anchored receipts both pay the pure G two-head from z or higher. Thus any \(t\in S_B\cap T_C\) (B holds y) or \(t\in S_C\cap T_B\) (C holds y) gives EFX with A bare x: A buys the z-plus-one physical head and the y-pair atoms, and D buys all these heads from its strong price cap.

If a T-set is empty, its row has \(y_i>z_i+\operatorname{Top}_{2,i}(R)\), hence its S-set is all R. This yields a cross as above unless both T-sets are empty. With both T-sets empty, try \(A:x,B:z+R,C:y,D:G\). B's z receipt buys G's pure pairs, C's strict y gap buys the z-quartet head, and D buys the same head by its strong cap. If A pays, this is EFX. If not, its actual expensive head is mixed \(z+u+v\): the pure R triple is below \(z_A\le x_A\). Give it that paid triple, B:x with the omitted R atom, C bare y, and D:G. B buys A's mixed z-plus-one head from x by absence of a single z charge, and buys the G pure head. A's new receipt is above its favorite and buys the pair atoms and G head. C's strict gap and favorite floor pay every remaining head. D pays the diminished mixed head and pair atoms.

Otherwise both T-sets are nonempty and both crosses failed. Neither \(\delta_i\) can reach its greatest R atom, because that would make \(S_i=R\). Thus if r_i is i-greatest in R, \(T_i\) contains both physical omissions other than r_i: the retained pair contains r_i and alone pays \(\delta_i\). The failed crosses force \(S_B\subseteq\{r_C\}\), \(S_C\subseteq\{r_B\}\). Each S-set contains its own greatest atom, so both rows have the same greatest physical r and \(S_B=S_C=\{r\}\). Write \(R=\{r,s,t\}\). Because s,t both fail S at each of B,C,
\[
 z_i+r_i>y_i+\max(s_i,t_i)\qquad(i=B,C).
\]
Try \(A:x,B:y+s+t,C:z+r,D:G\). B's y-triple buys C's exposed atoms, C's z-pair buys B's actual head from the last displayed inequality, and both buy G's pure two-head from z. D buys both mixed and pure heads as above. Any A refusal must be an actual mixed pair \(y+u\), \(u=s\) or t: all pure pairs cost below z, and opposing pair atoms pay from x. Give A that actual pair, B:x with the other of s,t, C:z+r, D:G. A and B now buy G's pure heads and all pair atoms from their x floors; C's z+r beats its greatest y atom by the displayed inequality and does likewise. D buys every remaining pair atom from G. This exhausts the anchor market and the strong-B low-five branch.
