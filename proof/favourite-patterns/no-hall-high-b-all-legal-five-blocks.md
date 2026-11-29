# All D-legal five-blocks: crop or complete unless everyone underpays its floor

Let A and B have the physical favorite \(x\), C favor \(y\), and D favor \(z\), all three labels distinct. Let \(L\) be the six pure labels and let each valuation be finite, nonnegative, and additive. Write \(H_i(S)=\max_{a\in S}(S-a)_i\) for the literal physical deletion head (and \(H_i(\varnothing)=0\)). Suppose there is no four-paired-floor seed, so in particular any shared-observer pure pair costs less than its \(x\)-floor. Assume \(y_B\ge\max(z_B,\max_B L)\), D's pure-two cap \(z_D\ge\operatorname{Top}_{2,D}(L)\), and failure of the [shifted Hall entrance](three-anchors-shifted-hall-complete.md) with the same B high detached label \(y\).

Call a physical pure pad \(p\) **legal at D** if, for \(F=L-p\),
\[
 z_D+p_D\ge\operatorname{Top}_{3,D}(F),\qquad
 p_D\ge\min_{a\in F}a_D.
\]
The two physical second- and third-largest pure labels at D are both legal: the largest two pure labels together cost at most \(z_D\), and the third retained atom of any three-head of \(F\) is no greater than the omitted pad. For the second-largest omitted pad this estimate is also valid by taking the greatest remaining two-price sum (bounded by \(z_D\)) and the remaining atom priced at most the pad. Ties use arbitrary consistent physical order.

Fix any D-legal pad \(p\) satisfying \(y_B\ge\operatorname{Top}_{3,B}(F)\). A full EFX allocation exists unless all of the following hold:
\[
 H_A(F)\le x_A,\qquad
 F_i<\max(z_i,p_i)\quad (i=A,B,C),\qquad F_D<z_D.
\tag{1}
\]
In this residual, \(y_C>H_C(F)\) always holds. This claim includes the separate cases in which A refuses and when B cannot buy the exposed D pair atoms. It requires no cap on C's full six pure labels.

## The no-Hall C guard and an A refusal

For any physical quartet \(T\subset F\), let \(t=F-T\). The shifted entrance would hold if \(T_C\ge y_C\): its B budget \(y_B+t_B\ge H_B(T)\) follows from the imposed pure-three cap of \(F\), and its D budget \(z_D+p_D\ge H_D(T)\) from pad legality. Consequently no such quartet pays \(y_C\); in particular \(H_C(F)<y_C\).

If A refuses \(H_A(F)\), cut out its expensive actual four-head \(U\subset F\). Give \(A:U,B:x+t,C:y,D:z+p\), where \(t=F-U\). A's receipt beats its greatest atom; B's \(x\)-floor and D's legal padded receipt pay all pure three-heads of \(U\). C pays \(H_C(U)\le H_C(F)\) from its old \(y\)-floor. All three rows with anchors have receipts at their own favorite floors and hence buy every exposed pair atom. Thus assume \(H_A(F)\le x_A\).

## All three initial five-block custodians

If \(F_B\ge\max(z_B,p_B)\), arrange \(A:x,B:F,C:y,D:z+p\). Otherwise \(F_B<\max(z_B,p_B)\le y_B\), so B guards any head of \(F\) from either \(x\) or \(y\) bare. If \(F_C\ge\max(z_C,p_C)\), arrange \(A:x,B:y,C:F,D:z+p\); failing this, if \(F_A\ge\max(z_A,p_A)\), arrange \(A:F,B:x,C:y,D:z+p\). In each arrangement the two bare guards buy \(H(F)\) and every opposing pair atom (in the B:y option its high detached price suffices). The pure owner buys all exposed atoms by the relevant receipt test; the two bare packets have zero head.

Only D can still refuse. If D refuses, take an actual expensive pure four-head \(U\subset F\), write \(t=F-U\), and set \(Z=z+p+t\). Because \(t\) is D-cheapest in \(F\), pad legality gives \(t_D\le p_D\). Thus \(U\mid Z\) is scalar-EFX at D: \(U_D>z_D+p_D\ge H_D(Z)\), and \(Z_D\ge z_D+p_D\ge H_D(U)\). Both fixed bare budgets buy \(H(U)\) by the preceding arguments. If they also buy \(H(Z)\), the initial pure-block owner whole-chooses between \(U,Z\) and D receives the other. There is no outside exposed floor.

If a fixed shared row holding \(x\) refuses \(H(Z)\), its expensive actual pair is mixed \(z+v\), with \(v=p\) or \(t\), since every pure pair costs below \(x\) at that row. Give it \(z+v\), the other shared row \(x+v'\) with \(v'\) the remaining one of \(p,t\), C bare \(y\), and D \(U\). A buys \(H_A(U)\) from its old \(x_A\) cap and B buys \(H_B(U)\) from its old pure-three cap. C still pays the pure head from \(H_C(F)<y_C\). All exposed pair atoms are paid from favorite floors, and D's expensive U receipt beats its own favorite. This exit does not require the other bare guard to accept Z.

If the fixed naked \(y\) owner (C or B) refuses \(H(Z)\), give it its expensive actual physical pair \(R\subset Z\). Keep D on \(U\) and A naked \(x\); give the other of B and C \(y+w\), where \(w=Z-R\). The original \(y\)-owner's new pair receipt is above \(y\) on its row and buys the pure head (from the B pure-three cap or C no-Hall cap); the new \(y\)-owner also has its own corresponding cap. These two rows each buy all opposing pair atoms: the C favorite suffices at C, and y dominates z and all pure labels at B (A's x is bare). D's expensive U receipt has its own favorite floor. A pays the pure head and all higher pair atoms from its old x-floor. Every fixed-guard veto is covered.

## The displaced D owner

If all of A, B and C fail their pure receipt tests, but \(F_D\ge z_D\), place \(A:x,B:y,C:z+p,D:F\). C's whole \(z+p\) exceeds \(F_C\) because at least one of its exposed atoms does. D now buys those atoms from its \(z\)-floor. The two bare guards buy all these heads because A paid \(H_A(F)\) and \(F_B<\max(z_B,p_B)\le y_B\). This finishes the claimed reduction to (1).

## Additional exact consequences of the same guard

If \(y_B\ge\operatorname{Top}_{3,B}(L)\), the argument applies simultaneously to every D-legal pad. In the remaining high-B low-five branch every C-paid pure set of size at most four contains **all** D-legal pads: otherwise extend it (if necessary) to a C-paid quartet avoiding one such pad, a forbidden shifted entrance. Because both the second- and third-largest D pure labels are legal, and \(M_C<y_C\) for \(M=L-q\) with q D-greatest, no C pure pair can pay its favorite. Any C-paid pure triple is necessarily the physical \(\{q,m,n\}\), with m,n the D-second and D-third pure labels. If additionally some shared row has a pure triple paying its own x-floor, that shared row takes it and the other three each take their favorite x, y, z padded with one of the three leftover pure labels. Every padded pair exposes only one atom, and the only pure two-heads are bought from the three guards' favorite floors (shared pure-pair bound, the just-proved C pure-pair bound, and D's original cap). This even closes when the shared triple only ties its favorite floor.
