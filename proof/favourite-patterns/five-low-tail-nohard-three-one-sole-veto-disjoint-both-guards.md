# No-hard sole-veto disjoint 3+1 with both small guards

Four marks C,D,F,G weakly dominate all five finals. Fixed-base old exactly-four-used Pareto-maximal state is S:C+A,T:D+t,I:F,J:G, A three originals, v free, exact arcs S→J,T→I. Only S strictly wants E=D+v; no row is hard for C+v. A minimum-depth actual C append veto \(C+v+Z\), |Z| one or two, is attained at nonsource I over old F. Assume S's E and J's old G each buy all \(P+s\) (P=C+t, s∈A). Under these assumptions a complete literal EFX allocation exists. The argument uses [receipt-preserving four-used restoration](five-low-tail-four-used-restoration.md).

All old buy C+A,D+t and C+v. S wants G and buys F, T wants F and buys G, I/J pay every old whole. Since S wants E, \(v_S>t_S\), so S buys plain P from old C+v. I/T buy plain P via a strict opposite C+t/D+v two-used reset and coordinatewise restore to four. Then I/T buy all P+s by the analogous crossed three-used reset (only C+t,C+s,D actual heads, with J plain P paid). Old I also buys E; its deeper C veto implies \(C_I+\sum Z_I>D_I\). Finally S/J each buy D+z for any original \(z\notin Z\): otherwise give the desired D+z along S (J if needed), cross with I:C+v+Z along T, all literal heads old-paid by minimal C depth, and restore up to four with strict gains. Both source wholes old paid, \(v_T\le t_T\).

Try \(S:E,I:C+t+A,T:F,J:G\). Bare F/G zero, I pays raw D from C+Z>D. Any other unpaid C-head term is \(L=P+a+b\) with omitted r, because all buy C+A. T cannot reject: exactly four-used S:E,T:L,I:F,J:G strictly improves S and T if F_T also failed L, with only the paid small C-head terms and raw D.

## J vetoes L above old G

Choose r J-cheapest among originals, so L is its largest P+two term. Since some z outside Z exists, \(r_J\le z_J\) and forced D+z at J give old D+r. Also r_T<t_T: otherwise S:G,J:L,T:D+r,I:F is a strict exactly-four-used improvement when S's G buys H(L). In fact this last comparison is needed only when G_S≥E_S; then H(L)≤E_S by small guards, so it holds. In E_S≥G_S below no r_T cutoff is required.

When \(G_S\ge E_S\) and S's G buys \(H(E+r)=D+\max(v,r)\):
- If \((E+r)_I\ge H_I(L)\), assign S:G,I:E+r,J:L,T:F. I pays C head by cutoff, S pays both mixed heads from G guards and tested cutoff, J gains above G and buys D+v,D+r old, T pays C small and D mixed from v_T≤t_T,r_T<t_T.
- Otherwise assign S:E+r,I:L,J:G,T:F. I's C whole exceeds E+r and pays D mixed, S uses E small guards and old C+A to pay C small, J buys D+v,D+r and C small old, T as before.

When \(G_S\ge E_S\) but S's G rejects H(E+r), the failed term is D+r. Choose the applicable weak maximum at I among L_I,G_I,D_I:
- L highest: use S:D+r,I:L,J:G+v,T:F.
- G highest: use S:D+r,I:G+v,J:L,T:F.
- D highest: use S:G+v,I:D+r,J:L,T:F.
In the first two S gains above G, buying exposed G and H(L) from G≥E and its small guards. In the last S G+v buys H(L) from old G≥E and its guards, and raw D old. The I recipient pays the opposing raw or C head by its max test, J receiving G+v buys C small and D raw old, J receiving L gains and buys exposed G and D. T F pays C small,G,D old. All D and G exposures in these cuts are raw.

When \(E_S\ge G_S\) and \(\max(L_I,G_I)\ge D_I\), keep S:E,T:F and split L versus G+r between I and J, giving I L if L_I≥G_I, otherwise G+r. I pays opposing actual C or G and raw D by max; S E buys exposed G by comparison and C small by old guards; J either gains and buys exposed G, or retains and buys all C small, and T old buys everything. Otherwise D_I is greater than both L_I,G_I, and use S:G+v,I:D+r,J:L,T:F. The I D receipt pays H(L) and G raw via D_I dominance; S G+v buys both P+a,P+b because v_S>t_S and old G buys C+a,C+b, and buys C+a+b and D raw old. J L gains and pays exposed G,D; T old buys all. This completes every J veto.

## If only S vetoes L above E

Choose r S-cheapest so \(L_S>E_S>(C+A)_S\) implies \(t_S>r_S\), hence \(v_S>r_S\). Also r_T<t_T: otherwise S:L,T:D+r,I:F,J:G strictly improves S and weakly retains all, exactly-four-used with all small C heads old-paid. If J buys D+r, let I whole-choose L vs E+r, S other, J:G,T:F bare. I pays opposing head by choice, S L buys D+max(v,r)=E at S via gain, and S E+r buys C small via guards. J/T buy both actual heads from old D+v,D+r (at T t dominance) and C small guards.

## Alternate witness resolves the S charge

In the prior S charge \(L=P+a+b\), with r omitted, we proved \(v_S>t_S>r_S\). Keep D+t and the old F,G, and replace S's \(C+a+b+r\) by \(C+v+a+b\). Exactly four tails are used and S strictly gains. Its only possibly unbought C-head terms are C+v+a or C+v+b (C+a+b is old-paid). Thus at least one of these two terms is strictly desired above its old receipt by some row W. Since C+v is universally bought, this is necessarily a minimum-depth-one C veto; its physical double C+v+u, u∈{a,b}, has only the old-paid C+v,C+u heads. The vetoer W cannot be S-reachable (send that double by its S path and restore four from the three-used state), and is therefore T-reachable. W may be T itself, or I; it need not be the original I witness, and does not use r.

If J strictly wanted D+r, give J that requested single along S→J and give W its actual desired C+v+u along the T-path. The physical finals r,v,u are distinct. The only changed heads, raw D and C+max(v,u), were already universally bought. The three-used state strictly improves the old vector and restores coordinatewise to four, contradiction. Hence J old buys D+r regardless of membership in any originally chosen witness; the already-checked S/I whole-choice between L and E+r now applies.

More generally in this no-hard topology, whenever an original r satisfies r_S<v_S, using the other two old originals to make this self-replacement forces a T-reachable minimum-depth-one C witness *not using r*; therefore every S-reachable old row buys D+r, by the same crossed argument. This lemma is independent of both small guards. **All both-small-guard sole-S disjoint instances with a minimum-depth nonsource I witness are complete.**
