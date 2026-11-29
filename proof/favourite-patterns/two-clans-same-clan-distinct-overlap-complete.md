# Same-clan distinct intersecting unique overpairs: the funded-private entrance is complete

Four original nonnegative additive rows \(A,B,C,D\) select physical native labels \(x,x,y,y\), with \(x\ne y\). The pure labels are \(L=\{r,p,q\}\sqcup S\), \(|S|=4\). The only pure overpair at A is \(E_A=r+p\), at B is \(E_B=r+q\), and C,D have no pure overpair. “Overpair” means strict above the row's true native favorite. \(H_i(U)\) always maximizes over deletion of one physical label, even if the label costs zero. A block is funded at a row if it weakly buys the true native favorite.

This manuscript completes the entrance where at least one X row funds its *own private plus two tails*. Its mirror is identical. The separate manuscript [the no-funded-private proof](two-clans-same-clan-distinct-overlap-no-funded-private.md) closes the exact complement. Together they prove the entire same-clan distinct intersecting **unique**-overpair sector; this does not imply multiple-overpair families.

At each X row its two overpair atoms are both strictly dearer than every other pure atom; otherwise replacing one of the overpair atoms would give another strict overpair. A native receipt buys all exposed atoms and all pure2 except the row's unique bad pair. At a Y row it buys all pure2.

## Three preliminary exact exits

Assume A has funded \(T=p+a+b\) with physical tails a,b; write \(u,v\) for the two unused tails. At B let \(\sigma_B=(E_B)_B-x_B>0\). These exits hold for **every** selection of a funded T, and also after interchanging A/B and p/q.

1. If a Y row buys its native from \(x+s\) for some \(s\in\{u,v\}\), give it that pair, give the other Y its native y with the other unused tail, give A T and B \(E_B\) bare. All rows buy native and the only non-atomic heads come from clean T, which omits r.
2. If either unused tail, say u, satisfies \(u_B\ge\sigma_B\), try \(A:T,B:E_B+v,C:y,D:x+u\). A and B buy all rivals' pure2 (A's rp is split, B's rq internal); atoms bought from native. C buys all heads from native. If D owes, choose its greatest actual pure2 veto from T or \(E_B+v\); give it that whole packet, and let the former X owner take \(x+u\). That moved X buys native. If A moved, rp is still split; if B moved, its own \(E_B\) exposed at D is explicitly paid by \(x_B+u_B\ge(E_B)_B\). All other heads are legal pure2 or atomic. The new D whole buys the other head and exposed x,u by its greatest veto. Thus this entire branch completes.
3. If neither unused tail buys B's surplus and \(T_A\ge x_A+\max(u_A,v_A)\), use \(A:T,B:E_B,C:y,D:x+u+v\). If Exit 1 did not apply, both Y natives pay \(x+\)either unused tail; C therefore buys the mixed x heads. B \(E_B=x+\sigma_B\) also buys them; A pays them by assumption. Pure spare pair and other pure2 are safe from native. If D owes a head, it is a pure2 of T or an atom of \(E_B\); take the whole packet of its greatest veto and give the original X owner the now-native \(x+u+v\). Both old X pure packets had safe pure2 (E_B remains bare as a pair). The stationary X still buys the mixed x heads by its original budget, the moved X is native and only sees atoms of E_B, or pure2 of the clean T. D buys all other rival heads including H(x+u+v) because its greatest veto exceeded that whole x triple. C retains native guard. This completes Exit 3.

Consequently in any residual every A-funded \(T=p+\)two tails has both unused B prices strictly below \(\sigma_B\) and has \(T_A-x_A<\max(u_A,v_A)\), and the mirror statement holds for every B-funded \(q+\)two.

## Thin width at the funded X and the other X's single possible overage

Choose a,b as A's two most expensive tails, preserving T's funding, and label the unused tails so \(u_A\ge v_A\). Put \(W=T+v\). Because v is an A-minimum of W, including physical ties,
\[
 H_A(W)=T_A<x_A+u_A.
\]
Let \(m_B=\min(r_B,q_B)\). Every pure label \(g\notin E_B\) has \(g_B\le m_B-\sigma_B\): its pair with the larger atom of E_B is not an overpair. Meanwhile \(v_B<\sigma_B\). Consequently each actual W-head containing v has price at most \(2m_B-\sigma_B\le x_B\). The only remaining head is T itself:
\[
 H_B(W)\le\max(x_B,T_B).
\]
We also have \(T_B\le (E_B)_B\) in a residue. Otherwise (indeed even if equality) B funds \(T'=q+a+b\), by replacing foreign p by strictly dearer q. Its native surplus \(T'_B-x_B>\sigma_B>\max(u_B,v_B)\). If the mirror Exit 2 applies to this T', it is solved; if it does not, the mirror Exit 3 applies (or mirror Exit 1). Thus in a residue the paid bare \(E_B\) buys **every** actual H_B(W).

Both Y natives buy \(H(W)\). If a Y row funds any actual width head, it is a clean pure3 contained in \(p+S\), disjoint from \(E_B=r+q\). Give that Y the funded triple, B paid \(E_B\), and the remaining X and Y rows their native anchors each padded once by the remaining pure goods. All receipts are native-funded, and every pair head of the paid pure3 is clean. Thus such a Y veto is independently complete and can be excluded.

## A single greatest actual veto finishes

Try \(A:W,B:E_B,C:y,D:x+u\). A and B buy native; B's width payment was just proved. C buys width and all pair atoms from native. D's only possible objections are \(H_D(W)\) and the two individual atoms of \(E_B\). Pick the greatest of these actual heads if it exceeds \(x_D+u_D\).

- If the greatest veto is \(H_D(W)\), give D W, A native \(x+u\), leaving B E_B and C y. A's thin-width budget \(H_A(W)<x_A+u_A\) buys it, and B's paid E_B also buys it. D whole buys exposed E_B atoms by the greatest veto and exposed x,u because it exceeds their old whole pair. C still buys width and atoms from native.
- If the greatest veto is an E_B atom, give D that whole bare E_B pair. D's new receipt buys \(H_D(W)\) and both x,u atoms by the greatest veto. Keep C y. If \(x_B+u_B\ge H_B(W)\), give B x+u and A W; both are native, and B pays the width explicitly. Otherwise all actual heads with v were at most native, so \(T_B\ge H_B(W)>x_B+u_B\). Give B W and A x+u instead. B is now native-funded from T, A buys \(H_A(W)\) by its thin-width guard, and both buy all exposed pair atoms from native. C stays guarded.

If D did not owe, the original trial passed. This exhausts the funded-private entrance, for either X row and independently of the other row's tail-pair graph. In particular no cross-intersection classification, Y scalar position, supplemental native cone, solver, or synthetic prices are assumptions.
