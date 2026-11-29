# Five lows, crossed hard 3+1: exact singleton collision of the two small-head spends

Four agents hold bare physical marks C,D,F,G. Each mark weakly dominates all five final labels at every observer. The fixed-base no-floor Pareto-maximal, exactly-four-used literal EFX state is
\[
S:C+x+y+z,\quad T:D+t,\quad I:F,\quad J:G,\qquad v\text{ free}.
\]
S and T are the only sources. Nonsource I strictly wants C+v above old F; the other nonsource J strictly wants D+v over old G. Put \(A=\{x,y,z\}\). S's prospective G pays C+t. At J some \(C+t+a\) exceeds old G, and at T some \(D+b\) reaches or exceeds its desired old opposite F. The [distinct-label cross spend](five-low-tail-hard-three-one-crossed-distinct-spend.md) closes whenever \(a\ne b\). Here close the only remaining collision: x is the same sole physical eligible label for both tasks, i.e.
\[
(C+t+x)_J>G_J,\quad (D+x)_T\ge F_T,\quad
(C+t+a)_J\le G_J,\ (D+a)_T<F_T\quad(a=y,z).
\]
Under these hypotheses complete literal EFX exists. No sums condition, no strict genericity, and no solver proof. A bare mark exposes zero, one appended final exposes the mark, two appended finals expose the mark plus their dearer final, and three expose the mark plus their two dearer finals. All comparisons are literal, including physical zero-valued deletions.

## Old price and exact forced inequalities

The crossed graph is exactly S→J,T→I. Indeed D's one-slot veto cannot be T-reachable; hard I cannot be S-reachable (giving it C+v by that strict path resets to two used and the [receipt-preserving restoration](five-low-tail-four-used-restoration.md) contradicts maximality); sources' strict graph is acyclic. Thus S buys F old, T buys G old, both I,J buy all old wholes. S and J also buy C+v because no S-reachable row can be hard. All old rows buy raw C,D and each unpadded C-original price from the old unenvied source wholes. Each of S,J buys old D+x,D+y,D+z: if one strictly wants such single, route it via its S path and give I hard C+v along T→I, then restore four from two with strict retained gains. Hence \(v_J>\max(t_J,x_J,y_J,z_J)\), since J wants D+v and buys all those old D singles. Also \(D_J>C_J\), because \(D_J+v_J>G_J\ge C_J+v_J\).

Direct one-slot maximality gives \(v_T\le t_T\), and at I \(D+v\) is old-paid because it is T-reachable, so \(D_I<C_I\). At I and T old C+t is paid: otherwise cross a desired C+t at the T-path endpoint with J:D+v and S:G, both raw new heads old-paid, then restore four from two. J buys C+t from its old C+v and v_J>t_J. S prospective G pays C+t by hypothesis.

At I and T every \(C+t+a\) for a∈A is also old-paid. Otherwise assign that desired physical C double along T's path, J gets D+v via S→J (S receives G), and restore four from three with strict gains. The actual C heads are only C+t and C+a, already paid (including at S from G and J's gain), and D raw is paid. This proves those small budgets. In particular hard I has \(v_I>t_I+\max(x_I,y_I,z_I)\) and \(v_I>x_I+y_I+z_I\) (old C-whole). Thus at I any one or two originally assigned labels among x,y,z,t have sum at most v_I, and their D-plus-price is paid from old D+v.

At T, \(F_T>D_T+t_T\) and collision D+x≥F>D+y,D+z imply \(x_T>\max(t_T,y_T,z_T)\). Two sharper **forced** T prices are
\[
 (F+y)_T,(F+z)_T<(D+x)_T.
\]
Indeed if \((F+a)_T\ge(D+x)_T\) for a=y or z, give S:G bare, T:F+a, I:C+v, J:D+t+x. Four used. J strictly gains because \((C+t+x)_J>G_J\ge(C+v)_J\) implies \(t_J+x_J>v_J\), and J wanted D+v. The actual D mixed head \(D+\max(t,x)\) is paid at T by its cutoff (x_T>t_T), at S from its old D+t,D+x, and at I from its old D+v and v dominance. F is exposed only raw, old-paid at S,I,J; C raw is old-paid. All four rows strictly gain, contradiction. A parallel diagnostic consequence is \(x_S>t_S\), because otherwise \(S:C+t+y+z,T:D+x,I:F,J:G\) weakly retains S and strictly gains T with all small C triple head terms paid (y,z guards at J, forced small terms at I/T, and old C+y+z).

## Start with I hard gain and T at F+x

Try
\[
 S:G\text{ bare},\quad I:C+v,\quad T:F+x,\quad J:D+t+y+z.
\]
T and I strictly gain, S strictly gains, and the only nonraw new head is \(D+\operatorname{Top2}(t,y,z)\). I buys it from old D+v and its v dominance. C,F raw are bought at S,I,T old or as own. At J its receipt buys C because D>C, and its only other possible bill is raw F. Thus the three possible failures are:
- S does not buy \(D+\operatorname{Top2}(t,y,z)\) from G;
- T does not buy that invoice from F+x;
- J's D+t+y+z does not buy exposed F.

### S fails the D pair-head

Choose p,q the S-two dearest labels of \(\{t,y,z\}\) and r remaining. Give \(S:D+p+q,\ J:G+r,\ I:C+v,\ T:F+x\). S strictly desires the former over G, pays exposed G from gain, and F,C old. J retains, buys F,C and the D-double D+max(p,q) from old individual D+t,D+y,D+z. I buys that mixed term from D+v and v dominance, and raw F,G old; T buys it because x_T dominates p,q and F_T>D_T, and raw G,C old. Complete.

Henceforth S's G buys the D pair-head.

### T fails the D pair-head

Because \(F_T>D_T+t_T\) and \(x_T>t_T,y_T,z_T\), the failed T price must be \(D+y+z>F+x\); any D+t+other term is paid. Keep S:G bare, I:C+v. Try T:D+y+z,J:F+x+t. T gains and buys F+max(x,t) from \(D+y+z>F+x\) and x_T>t_T. J is safe if its proposed F+x+t buys both C and D+max(y,z). If not, **swap** these two physical packets: J:D+y+z,T:F+x+t. At J D+y+z exceeds F+x+t because it exceeded its C or D+max(y,z) cutoff and D_J>C_J; hence it buys F+max(x,t), plus raw C. T's F+x+t buys D+max(y,z) since F_T>D_T and x_T dominates y,z.

In either orientation, S buys the D-double head by its surviving D-pair-head budget, and I buys it from D+v old. The only possible outside failure is \(F+\max(x,t)\), at S or I. If I rejects, let rho be I-dearer of x,t, sigma other, and use
\[
 I:F+\rho,\quad J:C+v+\sigma,\quad T:D+y+z,\quad S:G\text{ bare}.
\]
I strictly raises beyond C+v and buys C+v/C+sigma because v_I dominates sigma, and D's actual double term old. J strictly gains since \(C_J+v_J+\sigma_J>C_J+t_J+x_J>G_J\) (v exceeds each of x,t), so it buys D mixed and F raw old. T gains by its failed D+y+z comparison and pays both C terms and exposed F; S pays Dmixed by the surviving budget, exposed F old, and old C+v/C+sigma (C+t by its G guard). If S instead rejects F+max(x,t), let rho be its dearer x,t, sigma other, and use
\[
 S:F+\rho,\quad J:G+\sigma,\quad T:D+y+z,\quad I:C+v .
\]
S strictly improves from G and buys exposed G and Dmixed from its already-paid D pair-head; J retains and pays F,C,D mixed old. T gains and pays F (it exceeds F+x), G,C old; I hard gains and buys F,G and Dmixed old. All heads are paid. Thus all T-veto possibilities close.

### J alone fails raw F in the initial trial

Now \(F_J>(D+t+y+z)_J\), and S/T buy the first D pair-head. Below use these two reusable repairs for an outside F+max(y,z) failure. They require no new guard:
- If I rejects F+rho from its current C+v or C+v+t, choose rho its dearer of y,z, sigma other. Give \(I:F+\rho,\ J:C+v+t,\ S:G+\sigma,\ T:D+x\). I strictly gains above C+v and buys C+v/C+t (v_I>t_I), G,D old. J strictly gains because \(v_J>x_J\) and C+t+x>G old, pays raw F,G,D by sink budgets. S retains and pays F,D, C+v old and C+t by its G guard. T strictly gains over old (D+x≥F), buying exposed F/G old or by cutoff and C+v/C+t old.
- If S rejects F+rho from G, choose rho its dearer of y,z, sigma other. Give \(S:F+\rho,\ J:G+\sigma,\ I:C+v+t,\ T:D+x\). S gains over G, pays raw G,D and both old C terms via its G guard. J retains, pays raw F,D and both C terms old; I hard gains and buys F,G,D old; T buys F by D+x≥F and G/C/D terms old.

Both repairs expose only raw D,F,G and C+max(v,t).

If J's F+y+z buys D+x, try \(S:G\text{ bare}, I:C+v, T:D+x+t,J:F+y+z\). The J receipt also buys D+t and C from \(F_J>D_J+t_J+y_J+z_J\) and D>C. T buys the F head using the forced F+y,F+z cutoffs; S/I buy D+max(x,t) old (I from v dominance). Only S or I can veto F+max(y,z); the repairs apply.

If J's F+y+z buys C+v, try \(S:G\text{ bare},I:C+v+t,T:D+x,J:F+y+z\). J also buys C+t (v_J>t_J) and D, T pays F mixed by the forced cutoffs, and S/I are the only possible vetoers of that F mixed head. Same repairs.

Otherwise J's F+y+z is below both D+x and C+v. In particular \(x_J>t_J\) since F itself exceeds D+t+y+z. If at J \(D+x\ge C+v\), give \(S:G\text{ bare},I:C+v+t,T:F+y+z,J:D+x\). J buys F mixed from its D+x preference and C+v/C+t by comparison; T retains and buys the C terms, D raw. Same repairs for possible S or I F mixed veto.

Finally if J \(C+v>D+x\), give \(S:G\text{ bare},J:C+v,T:D+x+t,I:F+y+z\). J pays D+max(x,t) because x_J>t_J, and F+max(y,z) because C+v exceeds F+y+z. T buys Fmixed from the forced cutoff, I retains and buys Dmixed from v dominance, and S pays Dmixed old. The only possible veto of Fmixed at S uses its same S spend above.

These cases exhaust the J high-F residual, so the physical singleton collision is entirely complete. Together with the distinct-original spend, this proves the full crossed 3+1 **paid-S-C+t with J small-guard failure and at least one T-eligible D+original** sector. Nothing here claims the paid-C+t case with no T-eligible label, or with only an S-side small-guard failure.
