# Five low tails, crossed hard 3+1: complete unpaid C+t at S

Four agents hold bare physical marks C,D,F,G, every mark weakly dominating each of five finals at each observer. The fixed-base Pareto-maximal exactly-four-used literal EFX state is
\[
S:C+u+w+s,\quad T:D+t,\quad I:F,\quad J:G,\qquad v\text{ free}.
\]
S,T are the two sources; nonsource I strictly wants C+v above its old receipt and nonsource J strictly wants D+v. Let \(A=\{u,w,s\}\), \(P=C+t\), \(E=D+v\). This exact sector assumes
\[
P_S>G_S.
\]
No price guard such as C+t+original is imposed at S or J. Then complete literal EFX exists, with arbitrary nonnegative low-tail prices and ties/zero-price deletions included.

A bare mark has zero deletion head, one attached final exposes its raw mark, and two attached finals expose the mark plus the dearer final. These statements use mark dominance and every physical deletion.

## Old crossed arcs and small prices

The old strict graph is acyclic by cycle rotation. J cannot be T-reachable: D's strict one-slot replacement by v along that path would preserve its raw head and four used, contradiction. I cannot be S-reachable either: give it C+v along its strict S path and drop the three old C originals, keeping D+t. Both raw heads are old-paid, all movers strictly gain, and the [receipt-preserving restoration](five-low-tail-four-used-restoration.md) from this two-used state to four would contradict maximality. Thus the old graph is exactly S→J,T→I; I,J pay all old physical wholes at their own rows, S buys F whole and T buys G whole. The sources C+A,D+t are unenvied as wholes. At I D+v is old-paid by its T reachability, whereas C+v strictly desired; hence
\[
 D_I<C_I,\qquad v_I>\sum_{a\in A}a_I.
\]
The second follows because \(C+v>R_I\ge C+A\). At S and J old C+v is paid: a hard such row would be S-reachable, already ruled out. Thus \(v_S\le\sum_{a\in A}a_S\), and \(v_J>t_J\) since J strictly wants D+v but old pays D+t.

I and T buy C+t old: a strict excess gives that desired single on the T path and J:D+v via S→J (S gets G), with raw C,D paid; restore four from two singles and contradict maximality. J buys C+t by old C+v and \(v_J>t_J\). Every row buys C+x for every x∈A from the old C+A whole.

The strict entrance gives \(t_S>\sum_{a\in A}a_S\), since \(C_S+t_S>G_S>R_S=C_S+\sum_{a\in A}a_S\). Also \(t_T>\max(v_T,u_T,w_T,s_T)\): otherwise give S its strictly desired C+t, replace T's t by a weakly dearer member of A∪{v}, keep I:F,J:G; raw C,D were paid, and the two-used reset restores four with strict improvement. Consequently S and T old buy D+v and D+x separately for every x∈A.

## A low G exit at I

If \(G_I\le (C+A)_I\), use
\[
S:G+t,\quad I:C+A,\quad J:D+v,\quad T:F.
\]
I buys exposed G and raw D (D<C), and the C triple exposes only C plus two originals, bought from old C+A at the other rows. S,J,T strictly gain, buying the G head respectively as owner, from original own G, and from old nonenvy; F bare. Complete.

Hence assume \(G_I>(C+A)_I\). Let p be I-dearest physical original in A and \(M=(G+p)_I\). Partition the remaining comparisons among M, P_I, E_I.

## G+native at I covers both P and E

If \(M\ge\max(P_I,E_I)\), with x,y the other two originals, use
\[
 S:C+t+x,\quad I:G+p,\quad J:D+v+y,\quad T:F .
\]
I buys C+t by cutoff, C+x since G_I>C+A, and the actual D-double head D+v since v_I>\sum A_I. S's C+t+x exceeds G, paying exposed G and the two possible D heads from old D+t with its t dominance. J gains over G and buys C+t/C+x old, and raw G (old own). T gains over D+t, pays G old whole, C+t/C+x and D+v/D+y old by its t dominance. Complete.

## E maximal at I, strictly above G+native

If \(E_I\ge P_I\) and \(E_I>M\), choose x to be S-dearest physical original in A and let y,z be the other two. Try
\[
 S:C+t+x,\quad I:D+v,\quad J:G+y+z,\quad T:F .
\]
I buys both C terms and the literal G-double head from \(E_I\ge P_I,\ E_I>(G+p)_I>(C+A)_I\). S buys that G+max(y,z) head from P_S>G_S and x S-dearest, and D raw. J retains and pays C+t/C+x,D old. T improves and pays old C terms and D; only its G+max(y,z) invoice can fail.

If T fails, choose rho its dearer of y,z and sigma the other. Spend the failed \(G+\rho\) physical single at T and instead use
\[
 S:C+t+x,\quad I:F+\sigma,\quad J:D+v,\quad T:G+\rho .
\]
I retains and buys raw G and both old C terms, D old. J strictly gains, buying exposed F from old sink whole nonenvy, raw G (old own), and both C terms old. S pays raw G because P_S>G_S, F from old disjoint nonenvy, D old. T's G+rho strictly exceeds F_T and hence old R_T, so it buys exposed F and old C terms/D. Complete.

## P maximal at I, strictly above G+native

The remaining comparison is \(P_I\ge E_I,\ P_I>M\). Choose y J-dearest of A and let x,z be the other two. Try
\[
 S:G+x+z,\quad I:C+t,\quad J:D+v+y,\quad T:F .
\]
I buys the G-double head and D+v from its P comparison (v_I dominates y), and T's bare F exposes no positive head. J buys the G-double head because its D+v strictly exceeds old G and its added y is J-dearest; raw C old. S gains from old desired G and pays D+v/D+y using old D+t and its t dominance, plus C raw. T also buys these D terms from old D+t and C raw. Only its new G+max(x,z) invoice can fail.

If T fails, rho=T-dearer of x,z and sigma other. Use
\[
 S:C+t,\quad I:F+\sigma,\quad J:D+v+y,\quad T:G+\rho .
\]
T takes the strictly desired failed head with only one padding, paying exposed F by that strict gain over F_T, and old D+v/D+y and C. I retains and pays raw G, C, and D+v from its old budgets. J gains, pays raw F and G from old sink whole bills, C old. S strictly gains because P_S>G_S>R_S, buys raw G from the entrance and old F whole, and D+v/D+y from t dominance. Complete.

The three comparisons exhaust all ties as weak successes. The only strict transfers spend actual G+one invoices, then expose only raw G at the new owner. No global \(C+t+\)one-original budget is assumed. This closes the whole unpaid-S-C+t branch with two nonsource crossed vetoers.
