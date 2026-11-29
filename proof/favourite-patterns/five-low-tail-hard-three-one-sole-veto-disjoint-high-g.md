# Hard 3+1 with five low finals: sole-S disjoint, J-small-guard failure and high G at S

Four bare physical marks C,D,F,G each weakly dominate every final at every observer. The fixed-base Pareto-maximal exactly-four-used literal EFX allocation is
\[
  S:C+A,\quad T:D+t,\quad I:F,\quad J:G,\quad A=\{a,b,c\},\quad v\text{ free}.
\]
S,T are the only sources, only S wants D+v strictly above its old receipt, I is hard for C+v, J is outside the T cone, and the strict graph is S→J,T→I. Write \(E=D+v,\ P=C+t\). This note proves complete EFX if \(G_S\ge E_S\) and J's old G fails at least one of the three P+s (s∈A). Neither S's E nor S's G need pay any small P+s. No other stopping case is claimed.

## Standing and forced prices

Write the old source receipts as R_S=C+A and R_T=D+t. Both source wholes are unenvied. I,J buy all old wholes, S buys F and strictly wants G, T buys G and strictly wants F. The two-cross reset and [four-used restoration from at most three](five-low-tail-four-used-restoration.md) imply: S,J old buy C+v and every D+s (s∈A); T,I old buy C+t; T has v_T≤t_T and hence old buys C+v. Explicitly a hard C+v in S's cone resets via S and restores with D+t kept; a T-reachable desired C+t goes through T along with strict S:D+v; a desired D+s in S's cone goes through S along with strict I:C+v through T. These resets use two pads and expose only raw C,D. Thus \(v_S>\max(t_S,A_S^{\max})\), \(v_S\le\sum A_S\), and \(D_S>C_S\). S old also buys C+t via C+v. At I, old F buys E (sole-veto assumption) and C+t; hard C+v implies \(C_I>D_I\), \(v_I>\sum A_I\), \(v_I>t_I\). At J old buys E by sole-veto assumption.

If T's prospective F+t buys D+Top2_T(A), there is a universal completion regardless of the small guards and of E versus G at S. Try \(S:D+A,\ T:F+t,\ I:C+v,\ J:G\) with G bare. S gains because D>C there and pays exposed F/C; I hard gains and buys exposed F and the D pair-head from D_I<C_I,v_I>\sum A_I; T buys the D pair-head by cutoff. If J alone fails an actual D+p+q, give J that double, S:G+r (remaining original), T:F+t,I:C+v. J gains over G and buys F,G,C; S buys D+max(p,q) from the old individual D+p,D+q budgets and buys F/C old; I and T still buy those heads and exposed G from old opposite budgets. Thus assume
\[
 \mathrm{Top2}_T(A)>F_T+t_T-D_T>2t_T.
\]

## The sole physical offender

If J wants C+t above old G, then for any s∈A with s_T≥t_T the allocation S:G,J:C+t,T:D+s,I:F gives strict S/J gains, retains T/I and only raw C,D heads. Four-used restoration yields contradiction. Thus all originals T-small and the previous universal completion applies. Hence J old buys C+t. Now T and I old buy every P+s (s∈A): otherwise spend that desired C double along T and give S its strict D+v, J:G retained, then restore four from three (the only C head is C+max(t,s), already paid at S/J). At T this means \(D_T\ge C_T+\max A_T\).

If J strictly wants P+s, any other original r with r_T≥t_T would similarly permit \(S:G,J:P+s,T:D+r,I:F\), and restoration from three. The only mixed-head terms C+t,C+s are paid at every outside row. Also v_T<t_T by the same contradiction with r=v. Two different J offenders would force every original T-price strictly below t_T and the universal completion would apply. Thus there is a unique physical offender, called a, and b_T,c_T,v_T<t_T. If D+a≤F at T then Top2_T(A)≤F_T−D_T+t_T and the previous universal completion again applies. Consequently
\[
(D+a)_T>F_T,\quad a_T>t_T,\quad D_T\ge (C+a)_T .
\]
At J, \(P+a>G\ge C+a+b+c\) implies \(t_J>b_J+c_J\), so \(D+b+c<D+t\le G<P+a\).

## The trial and all three vetoes

Try
\[
S:G\text{ bare},\quad J:P+a,\quad I:F\text{ bare},\quad T:D+v+b+c.
\]
T's D packet buys J's C+max(t,a) head, since t_T<a_T and D_T≥C_T+a_T. S/I buy those C terms from old. F/G are bare. A sole possible unpaid invoice is D+Top2(v,b,c) at S,I,J. Here any such failed term contains v: at S/I v is individually above b,c, and at J the remaining D+b+c is below its new P+a receipt. Let m be the offending original in {b,c} at the relevant row and n the other.

- **I vetoes.** Give I:D+v+m, T:F+n, J:P+a, S:G bare. I strictly raises over F and buys newly exposed F as well as C+t,C+a. T pays D+max(v,m), since v_T,m_T<t_T, and C terms old. J's gain buys exposed F and its old D+v,D+m; S's G buys them via G_S≥E_S and its forced D+m price, plus F and C terms old.
- **S vetoes.** Keep J:P+a and I:F bare. T whole-chooses E+m versus G+n; S gets the other. Any chosen T receipt is at least E+m in its own value, hence at least D and pays C+max(t,a), and the choice pays the other actual D-double or G-single head. At S E+m strictly beats G, so buys exposed G; G+n pays D+max(v,m) from G≥E and the old D+m. Both buy C+t,C+a from old G. I old F buys exposed G, C+t,C+a and D+max(v,m) from its E budget and v_I dominance. J's gain above old G buys the same via its old E,D+m and G bills.
- **J vetoes.** First consider the C triple \(L=P+a+n\) against the D double \(B=E+m\), leaving S:G,I:F bare. Let T choose L or B by comparing its L receipt to H_T(B): give T L if it pays H_T(B), else T B. If T takes B, it exceeds L and pays its head. J either gets B, which strictly beats even P+a by the veto and buys all of H_J(L) (P+a from gain, P+n by uniqueness, C+a+n old), or takes L, which exceeds old G and buys E,D+m. I buys H(L) from P+a,P+n and old C+a+n and buys H(B) via E and v_I dominance. S buys H(B) from G≥E and old D+m, and C+a+n old. Thus if S buys P+a and P+n this is complete.
  
  If instead S's G rejects one of those physical terms P+r, r∈{a,n}, spend S:P+r. Keep I:F bare. Let T whole-choose between B=E+m and \(G+\ell\), where ell is the other of {a,n}, and J gets the other. S's gain above G buys exposed G and both D+v,D+m. J with B strictly beats P+a>G and buys exposed G; J with G+ell buys D+max(v,m) from its old E and D+m. Both J alternatives buy C+t,C+r old. T by whole choice pays the opposing D-double or G-single head, and since its value is at least B≥D≥C+a and a is T-high among t,A, it pays both C+t,C+r. I buys all these old actual terms from F, including the D head by E and v_I dominance.

Thus every veto closes with all five physical finals assigned. Ties are weak comparisons except where a stated strict veto or Pareto gain is needed. Heads always mean deletion of any physical good, including zero-priced goods.
