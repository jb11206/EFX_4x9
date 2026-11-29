# Five low finals, sole source D veto, disjoint cones: an exact both-guarded 3+1 subtheorem

Four bare marks C,D,F,G weakly dominate each of five finals at every observer. In the fixed-physical-base Pareto maximum among exactly four used, let
\[
 S:C+A,\quad T:D+t,\quad I:F,\quad J:G,\quad A=\{a,b,c\},\quad v\ {\rm free}.
\]
The only sources are S,T; I is hard for C+v; S is the sole D+v vetoer; J is outside the T cone. Thus the strict graph is exactly S→J and T→I. Write \(E=D+v,\ P=C+t\). Suppose J's old G and S's prospective E buy all three physical small terms P+s for s∈A. Under these two stated small guards a complete EFX allocation exists, including when neither direct cutoff handles J's large C-head veto.

Use the [receipt-preserving four-used restoration lemma](five-low-tail-four-used-restoration.md). A packet with 0/1/2/3/4 low pads has deletion head respectively 0, its mark, its mark plus the dearest pad, its mark plus the two dearest pads, or its mark plus the three dearest pads. All claims below use physical deletions, even when a deleted good is valued zero.

## Forced old prices

Source wholes C+A and D+t are unenvied. I,J buy all old wholes; S buys F, strictly wants G; T buys G, strictly wants F. At S and J the old receipt buys C+v (a strict desired C+v could be routed from S, with D+t unchanged, and then restore four from two). Any fixed C+v/ D+t reset exposes raw C,D only. At T, v_T≤t_T by one-slot maximality. Any T-reachable row wanting C+t could receive it along T, while S gets its strict D+v; all heads raw and restore four. Thus T,I old buy C+t. In particular T old buys C+v. At S/J old buy every D+s, s∈A: otherwise let that row take D+s along S and give I its hard C+v along T, restoring four from two. Hence
\[
 v_S>\max(A\cup\{t\})_S,\quad v_S\le A_S,\quad D_S>C_S .
\]
Indeed E_S exceeds its old receipt C+A, while D+s and D+t and C+v were old-paid. S therefore buys C+t from its old C+v budget. I old buys D+v by the sole-veto assumption; its hard C+v then implies \(D_I<C_I,\ v_I>A_I,\ v_I>t_I\). In particular v_I exceeds each original.

At I and T the old receipt buys all P+s: otherwise route the desired physical C double P+s along T and give S:D+v. C's new head C+max(t,s) is paid outside the two receivers from the old C+s and C+t (including at J by its given guard; at S from its gain), and the remaining D head is raw. Restore four from three, contradiction. In short all four usable receipts (S:E or G if G is dearer; T:F; I:F until recut; J:G) buy all P+s and all old C+two-original terms.

## Initial true C-fourfold invoice

Try \(S:E,\ T:F,\ I:C+t+A,\ J:G\). I buys the only outside positive head, raw D, since D_I<C_I. Any failure outside I must be a physical term \(L=C+t+a+b\) with two distinct originals, because C+A was old-paid. Let c be the omitted original.

- **T vetoes.** Give T this L, with S:E,I:F,J:G and c still free. This is an exactly four-used state with strict T and S gains; every actual C head is one of P+a,P+b,C+a+b, all paid from the standing small guards. Raw D was old-paid. Contradiction to maximality. T cannot veto.
- **S vetoes.** Necessarily c_T<t_T. Otherwise the exactly four-used \(S:L,T:D+c,I:F,J:G\) weakly retains T and strictly raises S, whose L exceeds even E; all C head terms are paid from the standing small guards, all D heads raw. Contradiction. Now I whole-chooses between L and E+c; S gets the other, T:F,J:G. At I the whole choice buys the opposing head. At S either L pays D+v and D+c through its veto and old budget, or E+c buys all actual C small terms from the standing guard. At T the D double's actual head is paid by v_T≤t_T and c_T<t_T; at J it is paid by the sole-veto assumption for D+v and the forced D+c payment. Both buy the C terms from the standing guards. F/G are bare. Complete.

Hence only a J veto can survive. If J wants L above G and \(E_S\ge G_S\), give S:E,T:F and split L versus G+c between I and J, giving I L when \(L_I\ge G_I\) and G+c otherwise. I pays raw D because it receives at least L≥C, and pays the opposing head (G in the first orientation, at most L in the second). J either gains by L and buys exposed G, or retains via G+c and pays the small C terms. S pays exposed G from cutoff and the C terms via its guard. T buys G and C terms old. Complete.

It remains \(G_S>E_S\). A J veto \(L_J>G_J\) forces \(c_T<t_T\) here also: otherwise the exactly four-used \(S:G,J:L,T:D+c,I:F\) gives strict gains at S/J and retains all others. The C-small terms are paid at S from G>E and the guards, and at T/I old; D head is raw. Contradiction.

Thus the only additional condition needed for a direct completion is the exact I cutoff
\[
(E+c)_I\ge H_I(L)=\max\big((C+t+a)_I,(C+t+b)_I,(C+a+b)_I\big).
\]
If it holds, use \(S:G,\ T:F,\ I:E+c,\ J:L\). I pays the only nonraw outside head by cutoff (G/F are bare). S buys both actual C and D heads from its gain, its guards, and old D+v,D+c; J's L gains over G, whose old receipt pays D+v,D+c. T buys both D terms through v_T≤t_T and c_T<t_T and both C terms through its standing small budget. In particular the stronger label-free sufficient condition \(E_I\ge C_I+\operatorname{Top2}_I(A\cup\{t\})\) makes this entire both-guarded disjoint topology complete. This leaves exact cases if J vetoes with G_S>E_S and the I cutoff fails, or if either input small guard is missing.

### Symmetric spend strengthening

The preceding actual-head cutoff can hold at either I or T: if \((E+c)_T\ge H_T(L)\), give \(T:E+c,\ I:F,\ S:G,\ J:L\) instead. I's old F buys H_I(L) from the standing small guards and buys D+max(v,c) because v_I>c_I and D+v was old-paid at I. S and J's invoices are unchanged. In particular the T cutoff always holds when \(v_T+c_T\ge t_T\), since then E+c weakly retains T's old D+t receipt, which already buys all actual terms of H_T(L). Hence the residual after both direct spends satisfies \(t_T>v_T+c_T\) as well as \((E+c)_i<H_i(L)\) at each \(i\in\{I,T\}\).

### Final complement: the both-guarded theorem is complete

The apparent remaining I cutoff failure actually closes by keeping G bare. In the only unresolved pricing branch above, \(G_S>E_S\), \(L_J>G_J\), and \(c_T<t_T\). If \((E+c)_I\ge H_I(L)\), use the earlier \(S:G,\ I:E+c,\ J:L,\ T:F\). Otherwise give
\[
  S:E+c,\qquad I:L,\qquad T:F\text{ bare},\qquad J:G\text{ bare}.
\]
At I the receipt L dominates H_I(L) and strictly exceeds the whole E+c, so pays its actual D-double head. At S E+c buys the three actual C-head terms P+a, P+b, and C+a+b, using its E guard for the first two and old C-whole budget for the third. T/F and J/G also pay these small terms from the standing guards. T pays D+v,D+c because both v_T≤t_T and c_T<t_T. J buys D+v by the sole-veto premise and D+c by the earlier forced crossed restore. F and G remain bare, so no other invoice exists. All five physical finals are assigned.

This exhausts the remaining branch. The full hard 3+1 **sole-S D-veto, disjoint cones, both-small-guards** theorem is complete. The small-guard failure sectors and the in-cone topology are not included.
