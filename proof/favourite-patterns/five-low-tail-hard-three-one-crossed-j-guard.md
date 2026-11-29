# Paid C+t at S: any J small-guard failure is complete in the crossed five-low hard 3+1 case

Use four bare high marks C,D,F,G and five lows u,w,s,t,v, with each mark dominating each low at every observer. The literal fixed-base Pareto-maximal old four-used state is
\[
S:C+u+w+s,\quad T:D+t,\quad I:F,\quad J:G,\qquad v\text{ free},
\]
S,T sources, I hard for C+v, J vetoes D+v. The crossed graph is exactly S→J,T→I (D one-slot veto excludes T-reachability of J; hard C+v excludes S-reachability of I by restoring a strict two-used reset to four). Suppose \(G_S\ge(C+t)_S\) and \(J\) has an original \(x\in A=\{u,w,s\}\) for which \((C+t+x)_J>G_J\). Then complete literal EFX exists, regardless of S's small-head guards or of the I receipt rank. This note is the wrapper over three physical spend cases.

The old sources' physical wholes C+A and D+t are unenvied. S,J buy old D+x for every original x: if some strictly wants it, assign that desired single along its S path and assign I hard C+v along T→I, then [restore four](five-low-tail-four-used-restoration.md) from two used, contradiction. Both I and T buy C+t: otherwise cross a T-path to C+t and J to D+v via S→J, restore four with strict gain. The same reset also forces each C+t+x at I/T using the desired C double (three used), whose actual heads C+t/C+x are paid at S from its new G guard, J from its gain over G and old C+v with \(v_J>t_J\), and I/T from forced C+t and old C+A. Thus \(v_I>t_I+\max_{x\in A}x_I\) by hard I C+v; and I buys D+v because I is T-reachable. At J old C+v is paid because J is S-reachable and hard C+v cannot be S-reachable.

## When \(D+x\) is purchased by F at T for some J offender x

Let y,z be the two other physical originals. Give
\[
 S:G+y,\quad I:C+v,\quad T:F+z,\quad J:D+t+x .
\]
Their literal heads are G,C,F,D+max(t,x), respectively. J strictly gains: \(C_J+t_J+x_J>G_J\ge C_J+v_J\) implies \(D_J+t_J+x_J>D_J+v_J>G_J\). Its other three raw heads are old-paid. S strictly gains (wanted G) and buys D+t/D+x old, F by opposite nonenvy and C old. I strictly gains (hard C+v) and buys D+max(t,x) via v dominance and old D+v, plus raw G,F old. T strictly gains because it wanted F, buys D+t old and D+x from the present F threshold, and G/C old. Complete.

## Otherwise

Every offending x at J then satisfies strict \((D+x)_T>F_T\). If there are distinct physical originals satisfying the J breach and the T eligibility \((D+\text{original})_T\ge F_T\), use the [distinct cross spend](five-low-tail-hard-three-one-crossed-distinct-spend.md): \(S:G+\)remaining, \(I:F+v,\ J:C+t+\)offending original, \(T:D+\)distinct eligible original. If no distinct pair exists, both eligibility sets are the same singleton x. The [coincident-original theorem](five-low-tail-hard-three-one-crossed-coincident-spend.md) closes that case with its exhausted S/T/J literal-price router. Their weak boundaries pose no problem because equality D+x=F is already the first case above.

Therefore every paid-S-C+t state with a J small guard failure completes, without regard to whether S also fails another small guard. The only remaining paid-C+t guard-failure type in this bare crossed 3+1 setting is **S alone fails a small guard while J buys all C+t+old-original terms**.
