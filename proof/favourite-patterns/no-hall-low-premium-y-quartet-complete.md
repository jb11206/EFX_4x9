# Complete scalar y-quartet transfer with one pure-two-capped detached observer

**Theorem.** Four rows A,B,C,D on nine goods favor physical \(x,x,y,z\), with \(x,y,z\) distinct. The six other labels \(L\) are pure. Prices are finite nonnegative additive and heads are literal physical deletions, including at price zero. Assume there is no four-paired-floor seed and
\[
 y_B\ge\max(z_B,\max_B L),\qquad z_D\ge\operatorname{Top}_{2,D}(L).
\]
Let \(q\) be D-greatest pure, and suppose \(L-q=P+K\) with a physical pair \(P\) and a physical triple \(K\), satisfying
\[
P_B\ge y_B+\operatorname{Top}_{2,B}(K).
\]
Then complete literal EFX exists, with no further A or C price hypothesis, and no shifted-Hall premise. The inequality means \(P\mid y+K\) is scalar at B: the other direction is paid by \(y_B\) buying all exposed P atoms.

Absence of a seed implies every pure pair at a shared row costs strictly below its own \(x\)-price: otherwise pad the three remaining anchors \(x,y,z\) with distinct pure labels outside the paid pair. Write \(E(y)=\{t\in L:y_i+t_i\ge x_i\text{ for a shared row }i\}\). Every C-paid pure pair contains \(E(y)\): if it avoided an eligible physical \(t\), assign \(y+t\) to that shared row and use the other two distinct anchors with separate unused pads, making a seed.

At D the pair \(z+q\) buys every pure three-head (from pure-two cap and greatest pure pad) and every mixed \(y+\)one head (from its favorite and greatest pad). It pays every exposed atom. The two shared rows' greatest-atom floors buy all pair heads and their no-seed pure-two caps buy every pure two-head. At B in particular
\[
 y_B+\max_B K\le P_B<x_B,
\]
so mixed \(y+\)one heads using only K tails always pay from bare \(x\) at B.

If \(A:x,D:z+q\) both guard the original long head \(H_i(y+K)\), let C choose its greater whole from \(y+K\mid P\), and let B take the other scalar side. C's receipt reaches \(y_C\), both B receipts reach \(y_B\), and both pay the exposed D pair atoms. The following cases repair the guards when either fails.

## A pure-head refusal

Suppose \(K_A>x_A\). Choose physical \(P=\{\alpha,\beta\}\) with \(\beta\) C-dearer, and try
\[
A:K,\qquad B:x+\alpha,\qquad C:y+\beta,\qquad D:z+q.
\]
A's new receipt exceeds its own favorite and buys all opposing pair atoms; B buys the pure head of \(K\) and all pair atoms from \(x_B\); D buys that pure head from its pure-two cap and all other heads from its favorite. The C pair buys all exposed atoms, so the only remaining test is \((y+\beta)_C\ge H_C(K)\).

If it fails, an actual C-highest pure pair \(Q\subset K\) satisfies \(Q_C>y_C+\max_C P\), so \(Q\) is a C-paid pair and \(E(y)\subseteq Q\). Instead use
\[
A:x,\qquad B:y+P,\qquad C:K,\qquad D:z+q.
\]
At A each pure two-head pays, and the mixed \(y+\)one head from \(y+P\) is safe since \(P\) is disjoint from \(E(y)\). At B the pure head of \(K\) pays from its old \(P_B\)-budget, and its \(y_B\)-floor pays D's pair atoms. At C the new \(K\) receipt buys the mixed \(y+\)one head from the strict paid \(Q\) comparison and buys D's pair atoms. D buys the pure two-heads and mixed \(y+\)one heads as before. This closes every pure A refusal, including when both types of head are expensive.

## A mixed-head refusal

Suppose \(y+K'\), with \(K'\subset K\) a physical pair, costs strictly above \(x_A\) at A. Write \(t=K-K'\). Try
\[
A:y+K',\qquad B:x,\qquad C:P+t,\qquad D:z+q.
\]
At A the new \(x_A\)-floor pays every pure two-head and D's pair atoms. B pays the A mixed head because \(y_B+\max_B K'\le P_B<x_B\), and buys all pure two-heads and pair atoms as well. D pays all new pure and mixed two-heads. Thus this works if
\[
(P+t)_C\ge y_C+\max_C K',
\]
which also pays the D pair atoms from C's \(y_C\)-floor.

If this test fails, let \(d\) be C-greatest in K and put \(W=P+(K-d)\), a pure quartet. Then \((y+d)_C>P_C+t_C\ge P_C\); it buys every pure two-head of \(W\), since a two-head other than raw \(P\) contains a tail from \(K-d\) no dearer than \(d_C\), and the other pure atom is bought by \(y_C\).

Try \(A:x,B:W,C:y+d,D:z+q\). B's full receipt contains \(P\), which buys the exposed pair atoms from \(P_B\ge y_B\). D buys the pure three-head from its greatest-pad cap and the other pair atoms from its favorite. If A refuses \(H_A(W)\), let it take its actual expensive three-head, give B \(x\) with the omitted pure label, and keep both detached pairs. The C pair now pays the reduced pure two-head, D's already-paid head only shrank, B uses its pure-two cap and favorite, and A's expensive receipt buys all other pair atoms. Thus suppose A accepts \(H_A(W)\). If C accepts that head, the guarded \(W\) allocation works too.

Otherwise let \(V\subset W\) be a physical C-highest expensive triple, \(\ell=W-V\). Because \(|P|=2\), \(V\) contains a tail of \(K-d\), costing at most \(d_C\). Deleting such an atom leaves a C-paid physical pure pair \(\Pi\) (since \(V_C>y_C+d_C\)). Therefore \(E(y)\subseteq\Pi\subseteq V\), excluding \(d,\ell\). Also \(\ell_C\le d_C\), since the omitted atom is cheapest in a quartet containing two \(K-d\) atoms. At C,
\[
V\ \mid\ y+d+\ell
\]
is scalar: the pure receipt buys \(y_C+\max(d_C,\ell_C)=y_C+d_C\), while \(y+d\) already bought every pure two-head of \(W\). Bare \(A:x\) pays both active heads, since mixed \(y+\)one heads are uncharged for \(d,\ell\) and pure pairs pay. D retains its greatest-pad guard. Let B whole-choose, which gives at least \(y_B\) and buys the D pair atoms. C is safe either way and both C receipts paid its \(y_C\)-floor. This exhausts the mixed A refusal.

## If only D refuses: a C-cheapest crop removes the preference issue

Assume \(x_A\ge H_A(y+K)\) and \(z_D+q_D<H_D(y+K)\). Before moving D's pad, let \(t_0\) be C-cheapest among the three K labels, and try
\[
 A:x,\qquad B:P+t_0,\qquad C:y+(K-t_0),\qquad D:z+q .
\]
At A the C head is no larger than the old \(y+K\) head, and the B head is a pure pair. At B its old \(P_B\) pays the shorter shifted head, and its \(y_B\)-floor pays the D pair atoms. At D its native pair buys the pure B head and the mixed C two-head. At C its own favorite pays the D pair atoms. The C receipt pays every head of \(P+t_0\) that contains \(t_0\), because \(y_C\) pays one P atom and the two retained K tails pay \(t_{0,C}\). Thus only raw \(P_C\) can be owed. If the trial is refused, necessarily
\[
 P_C>y_C+\operatorname{Top}_{2,C}(K)=H_C(y+K).
\]
This supplies C's raw-P head and favorite floors, even if C still prefers the whole long \(y+K\).

D's original refusal must be a mixed actual head \(Y=y+K'\) with a physical pair \(K'\subset K\), because its old greatest-pad cap buys the pure three-head \(K\). Let \(t=K-K'\), \(Z=z+q+t\). The cut \(Y\mid Z\) is scalar at D: its expensive \(Y_D>z_D+q_D\) buys the \(z+q\) head since \(t_D\le q_D\); its original \(z_D+q_D\) budget buys every head of \(Y\) from the favorite and greatest pad.

* **C can guard \(H_C(Z)\) from \(P_C\).** Its raw \(P\) also buys \(H_C(Y)\) from the above strict bound. If \(A:x\) pays \(H_A(Z)\), keep \(A:x,C:P\), let B choose its greater whole \(Y\) or \(Z\), and give D the other scalar side. B gets at least \(y_B\) from option \(Y\), buying C's exposed atoms, and its choice buys D's head. D's two scalar options each reach \(z_D\), buying C's atoms, and C already buys both heads. A buys the actual heads (it had already paid the old \(y+K\) head) and C's exposed atoms.

  If A instead refuses \(H_A(Z)\), the refused head is a mixed \(z+v\) with \(v\in\{q,t\}\) (the pure pair is paid from \(x_A\)). Give \(A:z+v,\ B:x+\)the other of \(q,t\), \(C:P,\ D:Y\). Both shared receipts reach their \(x\)-floors and buy the D two-head: A had paid the old longer \(y+K\) head, and B has its scalar \(P_B\) bound. C buys \(H_C(Y)\) from raw P and every exposed atom from its favorite floor. D's expensive receipt buys every opposed atom. The pair heads pay at both shared rows.

* **C's raw \(P\) refuses \(H_C(Z)\).** The refused head must be \(z+q\), since the two heads containing \(t\) cost at most \(y_C+t_C\le H_C(y+K)<P_C\). Thus \((z+q)_C>P_C>H_C(y+K)\). Give \(A:x,B:P,C:z+q,D:y+K\). C pays D's head and B's exposed atoms from its receipt above \(y_C\). B's old scalar budget buys the D head and its \(y_B\)-floor buys the C pair atoms. D's whole \(y+K\) includes its expensive old \(Y\), which pays every opposed pair atom. A pays the long head by assumption and all opposed atoms from \(x_A\).

This exhausts D-only refusals and, together with the A crops, completes the theorem.
