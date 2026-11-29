# Exact five-low crossed hard 3+1: the only-S guard failure is complete

Four bare marks C,D,F,G weakly dominate all five final labels at every row. At the four-used fixed-base no-floor Pareto maximum, the physical packets are
\[
S:C+x+y+z,\quad T:D+t,\quad I:F,\quad J:G,\qquad v\text{ free}.
\]
There are exactly two sources, S,T. Nonsource I is a hard C+v veto, nonsource J wants D+v, and the strict graph is exactly S→J,T→I. Write \(A=\{x,y,z\}, P=C+t,E=D+v\). Suppose \(G_S\ge P_S\), J's old G buys every P+a, a∈A, and S's prospective G fails some such term. This note closes the entire case. This note treats the S-only small-guard failure; the other guard patterns use separate arguments. Nothing here covers a sole D-vetoer S or a different end topology.

All expressions represent physical packets except within the observer's scalar comparisons. A bare mark has literal head zero, one padding good exposes the mark, two expose the mark plus their dearer padding good, and three expose the mark plus their two dearest padding goods. This applies unchanged at ties and zeros.

## Old budgets and ordered reduction

The common crossed premises imply: the two sinks I,J buy all old wholes, S buys F and strictly wants G over its old whole, and T buys G and strictly wants F. Any row buys each raw mark when that mark is relevant below; in particular I,J old buy all marks, S buys C,D,F and uses only alternatives that buy G, and T's F buys C,D,G. I and T old buy each P+a: if one strictly wanted that physical C double, route it via T and route J:D+v via S→J, then [restore four used](five-low-tail-four-used-restoration.md) from three with strict gains. The only new heads are C+t and C+a, already bought after these moves. The bare C+t budgets follow in the same way from a two-used crossing and restore; J and prospective S both buy C+t by the stipulated guards.

At I hard \(C+v>F\) consequently gives \(v_I>t_I+\max A_I\), and also \(v_I>x_I+y_I+z_I\) from its old C-whole budget. The former implies v_I weakly exceeds both small finals irrespective of labels. At T, \(v_T\le t_T\) by the source's one-slot optimum, so its F buys D+v. S and J old buy D+a for each original a∈A: otherwise give that desired D-single along S's path and give I hard C+v along T's path, then restore four from two. In particular \(v_J>\max A_J,t_J\), since J wants D+v. At I old buys D+v because I is T-reachable, and the hard C+v inequality therefore yields \(C_I>D_I\).

Choose x S-native among originals, so \(P_S+x_S>G_S\). For each physical omitted \(r\in A\) put \(L_r=P+(A\setminus\{r\})\). Keep J:E and T:F. If \(L_{r,I}\ge G_I\) and \((G+r)_S\ge [P+\max(A\setminus\{r\})]_S\), put I:L_r and S:G+r. I buys raw G and D; S buys the stipulated max and the old two-original C term. If instead \(L_{r,I}\le G_I\) and \(L_{r,S}\ge G_S\), reverse, with I:G+r now buying the opposing C head via L_r. T/J buy all small C head terms from the preceding budgets, and raw G from old or gain. The other head is raw D. These are complete allocations.

For r=x the S padding guard holds since G_S≥P_S. Thus total failure gives \(L_{x,I}<G_I,\ L_{x,S}<G_S\). For r=y,z the proposed C whole strictly exceeds G at S because it includes x; both failures therefore imply \(L_{y,I},L_{z,I}>G_I\) and both S padding guards fail. Precisely,
\[
P_S+y_S+z_S<G_S<P_S+x_S-\max(y_S,z_S),\qquad
P_I+y_I+z_I<G_I<P_I+x_I+\min(y_I,z_I).
\]
Let \(L=C+t+x\). At S this buys \(G+\max(y,z)\) and also exceeds its old C+x+y+z, since \(G_S>(C+x+y+z)_S\). At S, G buys C+x from the old strict graph and C+t by hypothesis.

If \(E_S\ge L_S\), close directly with \(S:E,\ I:C+t+x+y,\ J:G+z,\ T:F\). I's receipt exceeds G by the ordering above and buys raw D because it exceeds C at I; S strictly gains over G and buys all C-triple terms (C+t+x by premise, C+t+y by x_native, and C+x+y from the old receipt); J/T buy all C terms from their old budgets. Thus from now on \(E_S<L_S\).

## Eliminate T's mixed-head gates and let I choose

If \(D+r>F\) at T for either r∈{y,z}, give
\[
S:L,\quad T:D+r,\quad I:F+v,\quad J:G+( \{y,z\}\setminus\{r\}).
\]
Only S has two padding goods, so the only nonraw head is C+max(t,x). I and J buy it old; T buys it (and raw G,F) from its gain over F. S buys raw D,F,G from its old or ordered gains. This closes. Hence assume T's F buys D+y,D+z,D+v.

Now let I whole-choose between L and Q=G+y+z; S takes the other, J:E,T:F. At I both alternatives weakly exceed C_I>D_I, the G alternative by the strict ordered lower bound on G_I. Whole choice pays the opposite physical head. At S both orientations work: L buys H_S(Q), while Q buys C+max(t,x) because G buys both terms. Both S receipts exceed its old whole, hence buy raw D. T/J buy all C+t,C+x from old. The only potential vetoes are T or J rejecting G+max(y,z). If T rejects, let rho be T's dearer of y,z, sigma other, and instead put S:L,I:F+sigma,J:E,T:G+rho. T strictly raises over F and buys raw F,D and C+t,C+x from that gain; I and J buy raw G,D/F and C+t,C+x old or from gain; S buys all raw D,F,G from its ordered/old gains. This closes. Hence assume T buys \(G+\max(y,z)\) and J rejects.

## Spend J's only remaining mixed bill

Let rho now be J's dearer of y,z and sigma the other; so \((G+\rho)_J>E_J\). Since \(v_J>\max(y_J,z_J)\), the receipt G+rho buys any new D+max(v,small) head at J. J's old G buys C+max(t,x) and raw D,F; its alternative E plus any padding also buys them and raw G since E_J>G_J.

1. If \(E_I>\max(L_I,G_I)\), use \(S:L,\ J:G+\rho,\ I:E+\sigma,\ T:F\). At I its receipt pays raw G and C+max(t,x). At J G+rho pays the D mixed head by the rejection just identified and v_J dominance, and the old C terms. At S L pays the D mixed head by \(L_S>E_S\) and its old D+sigma budget, and raw G by the ordered gain. At T F pays that D mixed head by the eliminated T gates, raw G and C terms old. F remains bare.
2. If \(E_I\le\max(L_I,G_I)\) and \(G_I\ge L_I\), use \(S:L,\ I:G+\sigma,\ J:E+\rho,\ T:F\). I buys C head because G≥L and D head because G≥E and v_I dominates rho. S buys raw G and the D head from its L>E plus old D+rho. J and T are covered above.
3. Otherwise \(L_I>G_I\) and \(E_I\le L_I\). If \(E_S\le(G+\sigma)_S\), use \(I:L,\ S:G+\sigma,\ J:E+\rho,\ T:F\). I buys raw G and the D head because L≥E and v_I dominates rho. S buys C+max(t,x) through its G guard and old C+x, and D+max(v,rho) through the case cutoff and old D+rho. J and T are covered above.
4. If instead \(E_S>(G+\sigma)_S\), use \(I:L,\ S:E+\sigma,\ J:G+\rho,\ T:F\). S buys raw G and both old C head terms because E+sigma exceeds G, which already buys those terms. I buys the D head from L≥E and v_I dominance of sigma, plus raw G. J pays the D head from its failed old comparison and v_J dominance as above, and T pays it from the cleared gates. Both buy the C head old.

These dispositions exhaust the J veto. Every exhibited completion assigns all five physical finals and four original marks, with every actual deletion head checked. No inequality about the sum of all tails, rank genericity, or solver argument is used.
