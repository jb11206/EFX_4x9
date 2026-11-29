# Five low tails, two sources 3+1: hard crossed nonsource endpoints with paid small heads

Four agents have bare physical marks C,D,F,G such that each mark weakly dominates each of the five final labels at every observer. There is a fixed-base Pareto-maximal exactly-four-used literal EFX state
\[
S:C+u+w+s,\quad T:D+t,\quad I:F,\quad J:G,\qquad v\text{ free}.
\]
S and T are its only sources. I is a nonsource strictly wanting C+v above old receipt, and the other nonsource J strictly wants D+v above old receipt. Set \(A=\{u,w,s\}\). Assume the small mixed-head guard:
\[
G_S\ge (C+t+x)_S\quad\text{and}\quad G_J\ge (C+t+x)_J
\qquad (x\in A).
\]
Under that guard complete literal EFX exists. No ordering/sum condition on the five lows is imposed. This is a five-low extension of the crossed hard price argument, with a new triple-head guard, not an invocation of an existing 4×9 proof.

After nonempty finals are appended to a mark, the greatest actual deletion head deletes its cheapest final. A bare mark has head zero. All statements below include ties and zero-priced deletions.

## Disjoint arcs and forced small heads

Rotate strict envy cycles at the old maximum; thus the graph is already acyclic and source wholes C+A and D+t are unenvied. J cannot be T-reachable, since D's one-slot replacement by v along such a path would strictly increase with unchanged raw head and four used. I cannot be S-reachable: send it C+v along the strict S path, release the three old C originals, keep D+t, and obtain two used with strict gains and old-paid raw heads C,D. The [receipt-preserving restoration](five-low-tail-four-used-restoration.md) from at most three to four used preserves these gains, contradiction. Hence the two old arcs are exactly S→J,T→I, I and J sinks. In particular S buys F and T buys G whole; I/J old buy all whole packets. Direct one-slot maximality gives \(v_T\le t_T\). At I old D+v is paid (otherwise a D one-slot improvement), hence \(D_I<C_I\) by its hard C+v desire.

Both S and J buy D+x for every original x∈A. If not, assign the strict D+x vetoer along its S path and give I hard C+v along T→I (T receives F); the two singly padded heads are only D,C, old-paid. Restore four with strict gains, contradiction. Thus \(v_J>x_J\) for all originals x because J wants D+v; also v_J>t_J from old D+t.

At I and T old C+t is bought. A strict excess would allow that row C+t via its T path, J:D+v via S→J (S receives G), two used only and changed heads C,D old-paid. Restore four, contradiction. Next I and T old buy every \(C+t+x\) for x∈A. Otherwise perform the same cross reset with their desired C+t+x instead of C+t. The new actual C-double heads C+t,C+x are bought at S by its new G (guard for C+t and old C-whole/gain for C+x); at J by its new gain from old G (guard and C-whole); and at I/T by old C+t and old C-whole. D head raw. This is strict improvement with three used; restore four, contradiction. Thus all stated smaller C terms are bought at I,T by old receipts, at J by old G, and at S from G or any receipt at least its G.

## Crossed quad trial and spending its failed head

Try
\[
 I:C+A+t,\quad J:D+v,\quad S:G,\quad T:F.
\]
I may lose its old receipt but buys raw D<C and the other old bare heads (zero). The other three strictly gain. A potentially failed actual C-quad head is \(L=C+t+p+q\) for a two-label subset \(\{p,q\}\) of A; the original-only \(C+A\) part was old-paid. The new head cannot fail at T: if one of these L values exceeds T's new F, it exceeds old D+t, so give T that desired C triple, J:D+v and S:G, keep I:F. Four used. Its actual small C heads \(C+t+p,C+t+q,C+p+q\) are paid by the established guards and old C-whole, and D raw is old-paid. Strict gains contradict old maximality. Thus only S or J may veto the trial. If none, complete.

Given a failure, write \(L=C+t+p+q\) and r for the other original in A. Let \(Q=G+r\). Whenever I faces a choice between L against an outside Q and Q against an outside L, give it L if \(L_I\ge G_I\), otherwise Q. In the first case L pays exposed G and D (D<C); in the second Q exceeds L and pays its literal C triple head, plus D. The original F is bare.

### Failure at S

If \(L_S>G_S\), use the preceding orientation between I and S on L,Q. Keep J:D+v and T:F. S taking L buys exposed G, and S taking Q buys the small C-head terms because G+r≥G and the stated guard covers C+t+p/q and its old C-whole covers C+p+q. J buys exposed G from its D+v gain and the small terms from its old guard. T buys exposed G from old opposite nonenvy and all small terms from forced bills. Other physical heads are D raw and F bare. Complete.

### Failure at J

Now \(L_J>(D+v)_J\). Necessarily \(r_T<t_T\): otherwise give J:L, S:G, T:D+r, I:F, with v free. S,J strictly gain and T weakly retains; new literal small C heads are bought from the guards/old C-whole, D raw, four used. That contradicts maximality.

If \(G_S\ge(D+v)_S\), keep S:G,T:F and give I its preferred **whole** of L and \(D+v+r\), J the other. I pays the opposed actual head by whole choice; the other F,G heads are both bare. J receiving L buys D+v (the D double's actual head at J since \(v_J>r_J\)); J receiving D+v+r improves from its old G and pays the literal C small terms old. S and T buy all small C words (guard at S, forced at T); S buys D+v by cutoff and D+r from old bills; T buys both D+v and D+r using \(v_T\le t_T,\ r_T<t_T\). Complete.

If \(G_S<(D+v)_S\), give S:D+v, T:F and use the stated I-orientation on L,Q between I,J. S buys exposed G by gain and all small C terms from its old G guard. T pays G by old opposite nonenvy and the small terms from old. J receiving L exceeds even D+v>G, buying exposed G; J receiving Q retains its old G and buys small C terms old. I is safe by its orientation and D<C. Complete.

This exhausts every large actual crossed C-quad invoice after the stated small mixed-head guards are available. It leaves the case where those guards themselves fail at S or J, not the entire 3+1 five-low geometry.
