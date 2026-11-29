# Three favorite labels with a shared row whose best pure atom pays the other anchors

**Theorem.** Four rows A,B,C,D with finite nonnegative additive prices have physical favorites \(x,x,y,z\), with \(x,y,z\) distinct. On the six pure labels \(L\) outside these anchors suppose that in at least one shared row, say B,
\[
\max_B L\ge\max(y_B,z_B).
\]
Then there is complete literal EFX on the nine physical labels. In particular, there is no condition on whether the detached rows' residual favorite labels coincide.

This is a direct extension of the third 3×8 method's favorite and scalar-cut transfers. The proof uses the [four-paired-floor completion](four-paired-floors-complete.md) for instances that have such a seed and deals below with its complementary case. Each deletion is of a physical label, including at price zero.

Write \(W_i=v_i(W)\) and \(H_i(W)=\max_{a\in W}(W-a)_i\). Select a greatest B-pair \(P=\{p,q\}\subset L\), where \(p_B\ge q_B\), and put \(R=L-P\). Write \(f_C=y,f_D=z\).

## No-seed budgets and two tools

If there is no four-paired-floor seed, each shared row values every pure pair strictly below its \(x\)-price. Otherwise the other three rows can be paired around their distinct \(x,y,z\), with distinct pure pads outside the paid pair.

For each detached anchor \(v=f_i\), define the physical paid-pad market
\[
E(v)=\{a\in L : v_A+a_A\ge x_A\text{ or }v_B+a_B\ge x_B\}.
\]
Every pure pair paying the detached observer's floor \(v_i\) must contain all of \(E(v)\). If a paid pure pair at \(i\) avoids \(a\in E(v)\), use that pair at \(i\), assign \(v+a\) to the shared row it funds, and pad the two remaining distinct anchors with different unused pure labels. This creates a four-paid-pair seed, a contradiction.

B's \(P\) pays every exposed atom, pure two-head in \(R\), and mixed \(y+r\) or \(z+r\) two-head with \(r\in R\). Indeed each residual atom costs at most \(q_B\), while \(p_B\) pays both detached anchors.

**Market guard.** Fix a detached observer \(i\) on its favorite \(v\) with a pad that pays every residual \(R\)-atom in its price. Suppose \(a\in E(v)\cap R\). Then its receipt pays any pure head of at most two labels from the shared pool, and any pure three-head that contains an \(R\)-atom, provided the residual \(R\)-atoms in that head are all within the pad's budget. If the head contains \(a\), use the pad for \(a\); the other two labels, if present, form a pure pair that avoids \(a\) and costs less than \(v_i\). If a three-head does not contain \(a\), use the pad for any of its \(R\)-atoms and buy the remaining pair from \(v_i\). A head of at most two labels avoiding \(a\) is already paid by \(v_i\).

**Shared quartet cut.** Fix the two detached favorite-plus-pad pairs, and let \(W\subset L\) be the other four pure labels. Suppose each detached receipt buys all pure heads of up to three atoms in \(W\), and \(W_B\) buys both favorite-plus-pad pairs' exposed atoms. Keep \(A:x,B:W\) if \(x_A\ge H_A(W)\). Otherwise let \(T\subset W\) be an actual pure triple with \(T_A=H_A(W)>x_A\) and \(r=W-T\). This gives a scalar cut \(T\mid x+r\) at A, since the pure two-heads are below \(x_A\) and the \(x\)-pair exposes only atoms of price at most \(x_A\). Let B choose the greater whole at B. Both resulting receipts pay their \(x\)-floors and therefore buy the detached pairs' exposed atoms. The detached rows buy every former pure head and every single atom of the \(x\)-pair from their existing budgets; they pay each other's pair heads from their own favorites.

## Both markets meet the residual four tails

Let C and then D each choose a greatest available physical atom in \(R\); give them their favorite plus that chosen pad. Their two pads pay each of the two unpicked \(R\)-atoms at their respective observers. Give these two unpicked labels and \(P\) to the shared quartet \(W\). Every pure three-head in \(W\) contains an unpicked \(R\)-atom, so both detached observers are paid by the market guard. At B the quartet contains its pure greatest atom \(p\), which pays both anchors and all pads. Apply the shared quartet cut.

## Exactly one market meets the residual four tails

Suppose it is C's market. Give C its favorite plus a C-greatest \(r\in R\), and put \(S=R-r\). Let \(t\in S\) be D-cheapest. If
\[
P_D\le z_D+\operatorname{Top}_{2,D}(S),
\]
use \(A:x,\ B:P+t,\ C:y+r,\ D:z+(S-t)\). B pays the augmented two-heads from \(P\). At A the pure two-heads are below \(x_A\), the C pair exposes only an atom, and the D packet has no expensive mixed head because \(E(z)\cap R=\varnothing\). At C the market guard buys B's two-heads and \(y+r\) buys both atoms of any D head (the favorite buys one and the greatest \(R\)-pad pays any tail for the other). At D its receipt buys \(P_D\) by the displayed budget and pays any mixed \(P+t\) head from \(z_D\) and \(\operatorname{Top}_{2,D}(S)\ge t_D\). C's pair exposes only atoms bought from \(z_D\).

If that inequality fails, \(q_D>\operatorname{Top}_{2,D}(S)\), since \(p_D\le z_D\). Give C \(y+r\) and D \(z+q\), and use the shared quartet \(W=p+S\). C still pays its pure heads by the market guard; D buys at most two \(S\)-atoms from \(q\), and another atom from \(z\). B's \(p\) pays both pairs' exposed atoms, so the shared quartet cut applies.

## Neither market meets the residual four tails

If C,D can make a literal EFX \(2/2\) split of \(R\), add \(y,z\) at their respective sides. Two-tail EFX lifts: for a tail deletion the observer's favorite buys the other favorite, and for the rival favorite deletion use the same tail comparison with an actual tail atom bought by the observer's favorite. Give \(A:x,\ B:P\). A pays pure two-heads and the mixed ones because neither market hits \(R\); B has its already stated two-head budget; the detached favorites buy the exposed atoms of \(P\).

A tail \(2/2\) split exists unless C,D have a common physical greatest label \(d\) in \(R\) and both strictly prefer \(d\) to any two of the other three. Indeed distinct physical greatest choices can be padded arbitrarily. Otherwise there is a unique common greatest label \(d\). If it is not strictly dominant at one observer, that observer's scalar \(2/2\) cut puts \(d\) with its cheapest mate against the two other labels, and lets the other observer choose.

In the common strict-dominance case write \(S=R-d\). If some detached row \(K\) has \(q_K\ge\operatorname{Top}_{2,K}(S)\), give \(f_K+q\) to it and give the other detached row its favorite with \(d\). In both rows the pad buys any two atoms of \(S\), so their receipts guard all heads of \(W=p+S\), and \(p_B\) buys the exposed atoms of both pairs. Apply the shared quartet cut. Otherwise \(q_i<\operatorname{Top}_{2,i}(S)\) at both detached rows. Use the exactly-one-market construction with C padded by \(d\), D long on two S tails, and \(t\) D-cheapest in \(S\). The long-side budget holds because \(P_D\le z_D+q_D\). C does not need a market guard: \(P_C\le y_C+q_C<y_C+d_C\), and its pad \(d\) buys every mixed \(P+t\) head with its favorite. All other comparisons are identical to that construction.

These three market signatures exhaust the no-seed profiles and prove the theorem.
