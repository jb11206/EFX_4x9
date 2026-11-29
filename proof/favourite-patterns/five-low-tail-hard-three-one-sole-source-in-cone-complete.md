# Five low tails: complete hard 3+1, sole-S D veto, both nonsources in T's cone

There are four bare physical marks C,D,F,G. At every observer every mark weakly dominates every one of five physical low finals. In the fixed-base Pareto maximum over exactly-four-used literal EFX states, suppose
\[
 S:C+A,\quad T:D+t,\quad I:F,\quad J:G,\qquad A=\{a,b,c\},\quad v\text{ free}.
\]
S,T are the only sources of the strict whole-envy graph. A hard nonsource I strictly wants C+v above its old receipt; S is the only row strictly wanting D+v above its old receipt; J is reachable from T. Put \(P=C+t,\ E=D+v\). There is a complete literal EFX allocation, without any tail-sum, rank, or genericity condition.

This proof uses the [same-base restoration to four used](five-low-tail-four-used-restoration.md) from any at most three used, weakly retaining given receipts. Final recuts use physical allocations of original marks/finals. The two other old physical marks F,G always remain bare, including when their owners move along a strict path; hence they expose zero, and no raw F/G budget is assumed.

## Old price budgets

The strict graph is acyclic at the Pareto maximum; each row is reachable from a source. Source wholes C+A and D+t are unenvied, so every old receipt buys them. If a C+v hard row were S-reachable, give it C+v along the strict S-path with D+t unchanged, then restore four from two; the only literal positive heads in the reset are C,D, and all moved receipts improve. Contradiction. Thus I is T-reachable, S is not hard, and under the hypothesis all three rows other than S are T-reachable.

Similarly every T-reachable old row buys C+t. If not, give S its strictly desired E and route C+t along the strict T-path to the offender, then restore from two; all heads raw C,D and all moved receipts improve. This T-path never intersects S, a distinct source. At S, \(v_S>t_S\) because it strictly wants D+v yet old buys D+t. Since S buys old C+v and v_S>t_S, all rows buy C+t. A one-slot replacement on D gives \(v_T\le t_T\).

For every \(s\in A\), S's old receipt buys D+s: otherwise give S that D single and I its hard C+v along the T-path, and restore from two with strict gains. It follows \(v_S>\max(t,A)_S\), and at I old buys E (only S vetoes it), so \(C_I>D_I\) by hard C+v. At I old buys C+A and C+t, which also gives \(v_I>(\sum A)_I\) and \(v_I>t_I\). Every old row buys each C+s and each C+two-original term via C+A.

Every T-reachable old row buys every P+s (\(s\in A\)). Otherwise give the desired physical C double to the T-path endpoint and give S:E. The actual C head is C+max(t,s), already paid old at every observer; the D head is D. It is a strict three-used improvement and restoration to four contradicts the maximum. This statement for the T cone requires no S prospective small guard.

## Case 1: S's E buys all P+s

Then every T-cone old receipt buys every P+p+q (distinct originals). Otherwise pair the desired C triple on the strict T-path with S:E; exactly four finals are used, with literal C head the max of P+p,P+q,C+p+q. All these were just shown paid in old T-cone receipts, and are paid from S's E by the premise and old C+A. D exposes only raw D. Strict gains contradict maximality.

Try S:E and I:C+t+A along the strict T→I path, moving only the old bare marks along the path. I buys raw D from C_I>D_I. F/G are bare. All T-cone old receipts buy the only new large C head, whose terms are C+A and P+two-original. If S also buys it, done. Otherwise an offending term is \(L=P+a+b\); let c be the omitted original. Every T-reachable old receipt buys D+c, or the desired D single on its strict T-path and S:L would strictly improve in an exactly-four-used state with all new heads paid. The same direct replacement at T gives \(c_T<t_T\), since otherwise S strictly improves and T also weakly retains.

Let I whole-choose between L and \(E+c\), S taking the other, again using the strict T→I path for the bare marks. I pays the opposing actual head by choice. At S, receiving L beats E and buys D+v, and buys D+c old; receiving E+c pays all C-small terms from the assumed E guards and old C+A. Every other T-cone row buys both new heads from old P+a,P+b,C+a+b and old D+v,D+c, weakly retaining along the path. Every final is placed. Complete.

## Case 2: S's E fails some P+s

Choose a S-dearest original (tie permitted), so \((P+a)_S>E_S\), and call the others b,c. All T-cone old rows buy D+b,D+c. If one strictly wanted D+m (\(m=b\) or c), spend S:P+a and hand D+m to that row via its strict T-path. C exposes only C+t,C+a and D raw, all paid old; restore from three and contradict strict improvement. All T-cone old rows also buy D+v by the sole-veto hypothesis.

In fact every T-cone row old buys **each physical D+p+q**, with p,q distinct in \(\{v,b,c\}\). Otherwise give S:P+a and the strict T-path endpoint the desired D double. Four finals are used. The only heads are C+max(t,a) and D+max(p,q); all old T-cone options buy both from the preceding deductions, and S's P+a pays D+v from its strict advantage over E and the other D singles from its old budgets. F/G bare. Strict improvement contradicts maximality.

Let \(U=P+a\) be the C double and \(W=D+v+b+c\) the D triple. If \(U_S\ge H_S(W)\), let I whole-choose between U and W, S taking the other, and rotate the bare marks along the strict old T→I path. At I whole choice buys the other actual head. At S, taking U pays the D head by condition, while taking W beats E and buys C+t,C+a through old budgets. All retained or improved T-cone rows buy the actual D triple head from the established three D-pair terms, and buy C+t,C+a old. No F/G exposure. Complete.

If \(U_S<H_S(W)\), the actual offending term is \(B=E+m\) for some \(m\in\{b,c\}\), since \(v_S>\max(b,c)_S\). Let n be the other original and \(L=P+a+n\). Keep I:F,J:G bare. Try S:B,T:L if \(L_T\ge H_T(B)\), else give S:L,T:B. In the first placement T pays by cutoff and S's B exceeds U, hence buys P+a and P+n (a S-native), and buys C+a+n from the old C+A budget. In the second placement T's B exceeds L, so buys the entire actual C head, while S's L beats E and pays D+v,D+m (the latter was old-paid). At I,J the two opposing actual heads are bought from their old P+a,P+n,C+a+n and D+v,D+m. F/G remain bare. Every final is assigned.

This exhausts the in-cone topology for sole-S D veto. The exact disjoint J-outside-T-cone proofs are separate. All heads are physical; ties and deletions of zero-priced finals use the stated weak cutoffs exactly.
