# Shifted Hall transfer with no price-order assumption at the bare shared row

**Theorem.** Four rows A,B,C,D on nine physical goods favor \(x,x,y,z\), respectively, where \(x,y,z\) are distinct. The remaining six goods \(L\) are pure. The prices are finite, nonnegative and additive; every head is a maximum over actual physical deletions, including zero-price deletions. Assume only that B's chosen detached anchor buys its other detached anchor and every pure atom:
\[
y_B\ge\max(z_B,\max_B L).
\]
**There is no price-order requirement at A.** In particular A may rank \(z\) above \(y\) and all pure atoms. Assume there is no [four-paired-floor seed](four-paired-floors-complete.md). For distinct pure pads \(p,q\), put \(T=L-\{p,q\}\). The initial shifted Hall budgets are
\[
T_C\ge y_C,\qquad y_B+p_B\ge H_B(T),\qquad z_D+q_D\ge H_D(T).
\]
Then complete literal EFX exists, without any assumed pure-three cap at A or relative order of the two pads.

Write \(S_i=v_i(S)\) and \(H_i(S)=\max_{a\in S}(S-a)_i\). Absence of a seed implies every pure pair at a shared row costs strictly below its own \(x\)-price: otherwise give the other three rows their distinct physical anchors \(x,y,z\) with distinct pads outside the paid pair. For a detached anchor \(v=y\) or \(z\) define the physical market
\[
E(v)=\{a\in L:v_A+a_A\ge x_A\text{ or }v_B+a_B\ge x_B\}.
\]
A pure pair paying the detached owner's \(v\)-floor must contain every member of \(E(v)\). Otherwise combine the paid pair with \(v+a\) at an eligible shared row for an avoided \(a\in E(v)\), and give the other two rows their distinct anchors with separate unused pure pads. This is a prohibited paid seed.

## Initial actual head and a first whole transfer

If \(A:x\) already pays \(H_A(T)\), use \(A:x,B:y+p,C:T,D:z+q\). The initial budgets give all pure-head comparisons; the \(y\)-price at B also pays the exposed D pair atoms, and the other favorite floors pay all exposed pair atoms at their observers.

Otherwise fix an actual A-cheapest \(r\in T\) and \(U=T-r\), so \(U_A=H_A(T)>x_A\). If \((y+p)_C\ge H_C(U)\), use \(A:U,B:x+r,C:y+p,D:z+q\). A pays all opposing pair atoms from \(U_A>x_A\); B pays pure two-heads of \(U\) and the pair atoms from its own favorite; C pays the one pure hurdle by assumption; D keeps its budget on the smaller pure head \(H_D(U)\le H_D(T)\).

If C refuses, fix a C-cheapest \(s\in U\) and \(P=U-s\). Thus \(P_C>y_C+p_C\), \(E(y)\subseteq P\), and \(p,q,r,s\) are outside \(E(y)\). Let \(J=\{q,r,s\}\), \(W=P+q+r\), and \(\delta_i=P_i-y_i\). Here \(P_A+s_A>x_A>y_A+s_A\), so \(\delta_A>0\), and at C one has \(\delta_C>p_C\) and \(\delta_C\le\min_C P\).

If \(q\) is D-greatest among \(p,q,r,s\), choose \(t\) C-dearer in \(\{r,s\}\) and \(u\) the other. Use \(A:x,B:y+p+u,C:P+t,D:z+q\). A pays mixed \(y+\)one because the pure companions are outside \(E(y)\), and pays the pure two-heads. B's old budget pays \(H_B(P+t)\le H_B(T)\), and its favorite bill \(y_B\) pays the D pair atoms. At C, \(P_C+t_C>y_C+p_C+t_C\) buys \(y_C+\max(p_C,u_C)\) and the D pair atoms. At D old \(H_D(T)\) paid the pure head; \(z+q\) pays the shifted two-head because \(q\) buys both pure companions individually and \(z\) buys any atom individually.

## A greatest D pad in the actual crop remainder

If neither \(p\) nor \(q\) is D-greatest among \(p,q,r,s\), let \(b\) be D-dearer of the physical \(r,s\) and \(a\) its mate. In this section \(a,b\) are **not** atoms of \(P\). Fix \(A:x,D:z+b\), and first try \(C:P+a,B:y+p+q\). D's pad buys both shifted tails and its old pure-head budget buys \(H_D(P+a)\le H_D(T)\). A's mixed one-tail heads are safe by \(E(y)\subseteq P\); the pure two-heads pay from its favorite. At B, \(y+p\) already buys \(H_B(P+a)\) and its \(y_B\)-price buys the fixed D pair atoms. If C buys the mixed \(y+\)one head, its receipt also pays the D pair atoms, so this completes.

Otherwise \(q_C>\delta_C+a_C\), since \(P_C+a_C>y_C+p_C\) from the first crop refusal. Try \(C:P+q,\ B:y+p+a\). All A and D checks persist: the only different pure C two-head is either raw \(P\) (old budget) or mixed \(q+\)one P atom (D's favorite and its new pad buy it). C's new receipt pays the shifted head because \(q_C>\delta_C+a_C\ge a_C\) and \(P_C>y_C+p_C\). At B raw \(P\) was already paid by \(y+p\). If the shifted receipt fails, the sole possible bill is \(q_B+\alpha_B\), where \(\alpha\) is a B-dearer P atom. Thus the further residual has
\[
q_B+\alpha_B> y_B+p_B+a_B,\qquad
q_B>p_B+a_B,\qquad p_B\ge\delta_B+\max(a_B,b_B).
\]
The second bound follows from \(y_B\ge\alpha_B\); the third is the old \(H_B(T)\) guard, since \(P\) with either actual \(a,b\) is a head of \(T\).

Use the modified pure quartet \(T'=P+a+p\) with D still \(z+b\). D buys \(H_D(T')\le H_D(T)\) because replacing a physical atom \(b\) by the no-dearer atom \(p\) weakly lowers the multiset of its prices. Both \(y+q\) and the pure \(T'\) can be reassigned: \(T'\) pays \(y_C\) from its paid \(P\), and \(y_C+q_C>P_C+a_C\) bounds every pure two-head of \(T'\) because \(p_C<\delta_C\le\min_C P\).

* If A refuses \(H_A(T')\), give A that actual expensive physical triple, B \(x\) with the deleted atom, C \(y+q\), and D \(z+b\). A's receipt exceeds its favorite and pays the opposing pair heads. B's \(x\)-floor buys any pure two-head and opposing pair atoms. C buys the pure two-head from the just-given \(y+q\) bound, and D from its \(T'\) budget.
* If A accepts and \(y_B+q_B\ge H_B(T')\), give \(A:x,B:y+q,C:T',D:z+b\), retaining the pure C floor and both budgets.
* If A accepts but B fails that last test, the refused B head can only be \(P+p\). The head \(P+a\) paid from the old \(y+p\) budget and \(q_B>p_B\), and any head \(\alpha+a+p\) costs less than \(y_B+q_B\) from \(p_B+a_B<q_B\) and \(\alpha_B\le y_B\). Thus \(P_B+p_B>y_B+q_B\). If C's \(y+q\) buys \(H_C(T')\), swap the two active packets: \(A:x,B:T',C:y+q,D:z+b\). B's full pure receipt exceeds \(y_B+q_B\), buying the opposing pair atoms from its \(y\)-floor. The other budgets already check.

If neither \(y+q\) receipt at B or C buys the quartet, then \(P_i+p_i>y_i+q_i\) at both \(i=B,C\). At C this follows because \(H_C(T')=P_C+\max(a_C,p_C)\) and \(y_C+q_C>P_C+a_C\). Now \(P+p\mid y+q+a\) is scalar at both B and C. The pure side buys the shifted head \(y+q\) because \(q_i>a_i\) at either observer. The shifted side buys raw \(P\) because \(q_C>\delta_C\) and \(q_B>p_B+a_B\ge\delta_B\). It buys any mixed \(p+\)one head from \(y_i\) paying any atom and \(q_i>p_i\) at both rows. Both whole receipts pay their \(y_i\)-floor and hence buy the exposed D pair atoms. The bare A observer buys all pure and mixed two-heads from its favorite and \(E(y)\subseteq P\), and D buys the shifted head from \(z+b\), raw \(P\) from its old budget, and any mixed \(p+\)one head from \(z+b\). Assign the two scalar packets in either custody. This exhausts the D-remainder pad order, without assuming \(p_B\ge q_B\) or swapping the original pads.

## Greatest contested \(p\): fixed guards and a choice screen

It remains that \(p_D\ge\max(q_D,r_D,s_D)\), in the notation of the initial crop and C refusal. For \(t\in J=\{q,r,s\}\), put \(F=P+t\) and \(G=y+(J-t)\). A shared row holding \(x\) bare buys both triple heads regardless of its ranking of \(y,z\) or the other goods: each pure two-head is below \(x\), and a mixed \(y+\)one head uses a pure label outside \(E(y)\). Row D with \(z+p\) buys raw \(P\) from \(H_D(T)\le z_D+q_D\), and every other pure or mixed head of either triple from its favorite and its strategically placed pad.

Fix \(A:x,D:z+p\) and let C choose its greater whole between \(F,G\). It gets at least \(y_C\), pays the exposed D pair and buys the other active head. B can take the unchosen side whenever it buys the head of C's chosen packet: if B receives \(G\), its \(y_B\)-floor is automatic; if it receives \(F\), buying the shifted rival's actual \(y+\)one head gives at least \(y_B\). That floor buys the D pair atoms. Conversely, if a partition \(F\mid G\) is scalar at C, B can whole-choose; B obtains at least \(y_B\) from the side containing \(y\), and the C scalar inequalities likewise give at least \(y_C\) to either side.

## All C-price signatures except a strong raw-pair gap

If \(q_C+r_C\ge\delta_C\), use \(A:P+s,\ B:x,\ C:y+q+r,\ D:z+p\). At C the pure head is raw \(P_C\) since \(s\) was C-cheapest in \(U=P+s\), so the shifted receipt pays it. A's actual expensive old head exceeds \(x_A\) and pays the C triple head: its pure two-head is below \(x_A\), and its mixed \(y+\)one heads use uncharged labels. A buys the exposed D atoms from its \(x_A\)-floor. B and D's fixed guards have already been checked.

Suppose now \(q_C+r_C<\delta_C\), so each \(q,r\) at C costs less than either P atom. Write \(Q_C^\ast=\max(q_C,r_C)\). If
\[
\delta_C-Q_C^\ast\le s_C\le\delta_C+Q_C^\ast,
\]
there is a C-scalar \(P+t\mid y+s+u\) with \(\{t,u\}=\{q,r\}\). Indeed the shifted side must pay raw \(P_C\), or \(s_C+u_C\ge\delta_C\); the pure side must pay \(y_C+\max(s_C,u_C)\), or \(\delta_C+t_C\ge\max(s_C,u_C)\). If \(s_C\le\delta_C\), choose \(u\) C-dearer to meet the first test; the second already pays. If \(s_C>\delta_C\), choose \(t\) C-dearer to meet the second; the first already pays. Let B choose and keep A bare.

If \(s_C>\delta_C+Q_C^\ast\), then \(y+s\mid W\) is scalar at C, where \(W=P+q+r\). Its pure head is \(P_C+Q_C^\ast\) since \(q,r\) are below the cheaper P atom, and the pure whole buys the pair atoms from its \(y_C\)-floor.

Try the whole-choice screen above at \(t=s\), where C chooses \(P+s\), and at the B-dearer \(t\) of \(q,r\), where C chooses \(y+s+\)the other. If both fail, abbreviate \(Q_B^\ast=\max(q_B,r_B)\), \(L_B^\ast=\min(q_B,r_B)\), \(m_B=\max_B P\). Those literal failures give
\[
q_B+r_B<\max\{\delta_B,\ s_B-(y_B-m_B)\},\qquad
\delta_B+Q_B^\ast<\max\{s_B,L_B^\ast\}.
\]
If the first comparison fails by raw \(\delta_B>q_B+r_B\), the second forces \(s_B>\delta_B+Q_B^\ast\) and hence \(s_B>q_B+r_B\). If it fails by the mixed price \(s_B-(y_B-m_B)>q_B+r_B\), then \(s_B>q_B+r_B\) already because \(y_B\ge m_B\), and the second still forces \(s_B>\delta_B+Q_B^\ast\). Thus
\[
(y+s)_B\ge H_B(W)=\max\{P_B+Q_B^\ast,m_B+q_B+r_B\}.
\]
This is B's literal quartet budget.

* If D also buys \(H_D(W)\) and A bare buys \(H_A(W)\), give \(A:x,B:y+s,C:W,D:z+p\). B pays the pure head by the new budget and D's pair atoms from \(y_B\); C's pure whole pays both exposed pairs from its \(y_C\)-floor. If instead D buys the head but A bare refuses, give A its actual expensive triple in \(W\), B \(x\) with the omitted label, C \(y+s\), and D \(z+p\). A's receipt exceeds \(x_A\) so pays the other three pair atoms, B's own favorite pays the pure two-head and pair atoms, and C and D's old three-head budgets pay the reduced pure two-head.
* If D refuses, let \(U_D\subset W\) be its expensive actual triple. It must contain \(q\) since the triple \(P+r\) was budgeted in \(T\). Let \(Q=U_D-q\) and \(v=W-U_D\). The pair \(Q\) is D-paid because \(Q_D+q_D>z_D+p_D\), and \(E(z)\subseteq Q\). The D-cheapest \(v\) costs at most \(q_D\le p_D\). Choose \(h\) C-dearer of \(s,v\), \(k\) the other, and fix \(C:y+h\). The packets \(U_D\mid z+p+k\) are scalar at D: its expensive pure receipt pays the mixed head from \(z+p\), and the other side buys raw \(Q\) from \(H_D(T)\le z_D+q_D\), and mixed \(q+\)one heads from its favorite and \(p_D\ge q_D\). C's new pair pays \(H_C(U_D)\) from its old \(y+s\) receipt and the new mixed heads from \(h_C\ge\max(p_C,k_C)\) with \(z_C\le y_C\). At A bare \(x\) buys the mixed \(z+\)one heads because \(p,k\) are outside \(Q\supseteq E(z)\), and every other head has at most two pure labels or is a pair head. If B's greater whole of \(U_D,z+p+k\) reaches \(y_B\), let it choose, and D takes the other; B's floor buys C's exposed atoms. Otherwise \(z_B+p_B<y_B\). Use \(A:x,B:y+s,C:P+r,D:z+p+q\). A pays the mixed z-heads because \(p,q\) are outside \(E(z)\). C pays the \(z+\)one comparison from \(p_C,q_C<\delta_C\), and its P floor pays the B atoms; D's old \(z+q\) budget pays \(H_D(P+r)\), and z pays B's atoms. B pays \(H_B(P+r)\) from \(H_B(W)\); its D heads are \(z+p<y_B\) or at most \(y_B+q_B\le y_B+s_B\). That completes the high-C-price sector.

## Strong C-gap: both forms of a shared head refusal

The remaining C-price condition is \(s_C+Q_C^\ast<\delta_C\), so \(\operatorname{Top}_{2,C}(J)<\delta_C\). C's pure pair \(P\) buys every head of \(y+J\), since its gap buys the two-tail mixed addition and \(y_C\) buys any single pure atom. Consider \(A:x,B:y+J,C:P,D:z+p\). B pays every opposing atom from its \(y_B\)-floor.

If a shared observer refuses a **mixed** actual head \(y+K\) of \(y+J\), with \(K\subset J\) physical pair, assign that expensive triple to the observer, the other shared row bare \(x\), C the pure \(P+(J-K)\), and D \(z+p\). The head owner exceeds its own \(x\)-floor. The bare shared row and D buy both new triple heads from the fixed checks above, and C's raw P gap buys the new \(y+\)one head. Thus take such a mixed refusal whenever one is present.

If A refuses the **full pure** actual head \(J\), it can instead receive \(J\); split the fixed physical P pair between the other two anchors, using \(B:x+\alpha,\ C:y+\beta,\ D:z+p\) where \(P=\{\alpha,\beta\}\). A's \(J_A>x_A\) buys every opposing atom. B pays the pure head of \(J\) from its \(x_B\)-floor, C from \(\operatorname{Top}_{2,C}(J)<\delta_C\le y_C\), and D from its own favorite and greatest available pad \(p\). All other comparisons expose only one atom and are paid from the filled floors. A pure refusal at B is already a mixed refusal there since \(y_B\) is no cheaper than any J atom. This exhausts shared refusals without an A price-order condition.

## Strong C-gap: the remaining D refusal

Now both shared observers accept the full head of \(y+J\). If D does too, the guarded allocation above completes. Otherwise its actual expensive head is mixed \(y+K\), or pure \(J\).

* **D's head is mixed \(Y=y+K\).** Put \(t=J-K\), \(Z=z+p+t\). The cut \(Y\mid Z\) is scalar at D: \(Y_D>z_D+p_D\) buys \(Z\)'s head since \(t_D\le p_D\), and \(z_D+p_D\) buys \(Y\)'s head since \(z_D\) buys any atom and \(p_D\) buys each J atom. C's P pair buys both triple heads from \(\delta_C>\operatorname{Top}_{2,C}(J)\) and \(p_C<\delta_C\): at C a mixed head is at most \(y_C\) plus the maximum pure atom of the packet, and a pure two-head buys from \(y_C\) and that gap. If neither \(p,t\) is a charged z-pad at A, fix \(A:x,C:P\), let B choose greater whole \(Y\) or \(Z\), and D take the other scalar side. A buys both triple heads (mixed \(y+\)one by \(E(y)\), mixed \(z+\)one by the stated no-charge test), and B gets at least \(y_B\) so buys the C pair atoms.

  Otherwise choose a shared observer \(I\) and a physical \(v\in\{p,t\}\) satisfying \((z+v)_I\ge x_I\). Give that observer \(z+v\), the other shared row \(x+\)the mate of \(v\) in \(\{p,t\}\), C \(P\), and D \(Y\). Both shared receipts reach their greatest-atom floors and buy all pair heads and the \(Y\) two-head (pure heads paid by no seed, mixed by \(E(y)\subseteq P\)). C already buys \(H_C(Y)\) from its strong gap and buys all exposed atoms from its P floor. D's expensive \(Y_D>z_D+p_D\) buys every opposed pair atom. Thus a charged physical pad itself supplies the new y/z custody.

* **D's head is pure \(J\).** Thus \(J_D>z_D+p_D\), and \(y_D\) is no dearer than any J atom. The largest physical pure pair \(Q\) of \(J\) reaches \(z_D\), since subtracting a cheapest J atom costs at most \(p_D\). Hence \(E(z)\subseteq Q\subset J\). If \(E(z)\) is nonempty, choose an eligible shared row \(I\) and pure \(v\in E(z)\), and give \(I:z+v\), the other shared row \(x+y\), C \(P\), and D \(p+(J-v)\). The D pure triple still pays more than \(z_D+p_D\) because \(p_D\ge v_D\). It pays every exposed pair atom. At C the P floor buys every exposed atom and the pure D two-head: each of the latter's pure atoms costs at most \(\delta_C\), and \(2\delta_C\le y_C+\delta_C=P_C\). Both shared receipts reach their favorite floors, buying that pure two-head in their own prices and every other exposed pair atom.

  Finally if \(E(z)=\varnothing\), let \(t\) be a B-cheapest J atom and try \(A:x,B:y+(J-t),C:P,D:z+p+t\). A buys both mixed \(y+\)one and \(z+\)one because the former companions avoid \(E(y)\) and the latter all avoid \(E(z)\); it buys the pure two-heads from \(x_A\). C's strong gap buys both types and all exposed atoms. At D the head of \(y+(J-t)\) is its pure pair \(J-t\), because \(y_D\) is no dearer than a J atom, and \(z_D+p_D\) buys any such pair. D also buys C's exposed pair atoms. If B refuses the D triple, its receipt \(y_B+\operatorname{Top}_{2,B}(J)\) is below a head of cost at most \(y_B+\max(p_B,t_B)\). Hence \(p_B>\operatorname{Top}_{2,B}(J)\). Transfer that pad to B:
\[
A:x,\qquad B:y+p+t,\qquad C:P,\qquad D:z+(J-t).
\]
A and C have the same pure and mixed two-head budgets, now applied to the two new triples. B buys D's \(z+\)one and pure two-heads from \(y_B\) and its \(p_B\) above every J price, and buys the C pair atoms. At D the B triple exposes the pure \(p+t\) head because \(y_D\) is no dearer than any J atom and \(p_D\ge t_D\). Its revised receipt satisfies \(z_D+(J-t)_D>2z_D+p_D-t_D\ge p_D+t_D\) using the actual expensive \(J_D>z_D+p_D\) and \(z_D\ge t_D\). C's exposed atoms also pay from D's favorite. This completes.

These branches exhaust the original shifted Hall entrance with B's single price-order hypothesis, including the opposed costly-anchor case at A.

## A short dual entrance under four-head affordability

As a separate corollary, retain the no-seed assumption and suppose \(y_B\ge z_B\) and \(y_B\ge\operatorname{Top}_{3,B}(L)\), while \(z_D\ge\operatorname{Top}_{2,D}(L)\). Fix a D-greatest pure pad \(q\). If either C can pay \(y_C\) or B can pay \(y_B\) from a pure quartet of \(L-q\), there is complete EFX without an A cap.

If C can pay, choose such a pure quartet \(T\) for C, with its remaining pure label \(p\), and use the theorem. The B head budget follows from its pure-three cap. The D head budget follows because every three-head has one pure atom paid by the greatest pad \(q\), and the other two are bought from \(z_D\).

Otherwise every pure quartet of \(L-q\) costs below \(y_C\). Give B a pure quartet \(T\subset L-q\) paying \(y_B\), and give C \(y+p\), where \(p\) is the remaining pure atom outside \(T+q\). Keep \(D:z+q\). Both fixed detached rows buy \(H_i(T)\) by the just-given caps, and B buys their exposed pair atoms from its \(y_B\)-floor. If A buys \(H_A(T)\), give it \(x\) bare. If not, give A its actual expensive pure triple and B \(x\) with the omitted atom, keeping both detached pairs. A now pays their exposed atoms from its \(x_A\)-floor, B buys all pure two-heads from \(x_B\) (the no-seed cap), and all previously guarded detached heads only shrank. This is the dual paid-quartet entrance.
