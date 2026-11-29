# A cross-paid scalar transfer for the weak-D three-favorite case

The nine goods are physical favorites $x,x,y,z$ for rows $A,B,C,D$ and six other labels $L$. Prices are finite nonnegative additive. Write $H_i(X)$ for the greatest price left after deleting one physical good from $X$ (zero for a singleton). Assume:

- Both shared (x) receipts can buy every pure two-label head and every (z+s) with (s) outside D's native pure pair (P).
- (y_C\ge \operatorname{Top}_{2,C}(L)) and (y_B\ge\max(z_B,\max_B L)).
- (P) consists of D's two greatest physical labels in (L), with (P_D\ge z_D). Put (\delta=P_D-z_D) and (S=L-P).

Take a physical C-maximal label (a\in S) with (\gamma=y_C-z_C<a_C). Suppose the three labels in (S-a) admit a physical ordering (d,e,f) satisfying
$$
e_C\ge a_C-\gamma,\qquad
\delta+d_D\ge\max(a_D,f_D),\qquad
a_D+f_D\ge\delta.
$$
Then full literal EFX exists.

Write (T=z+a+f), (W=y+e) and (N=P+d). At C, (T\mid W) is a scalar EFX cut. The first displayed inequality makes (W) buy both (z+a) and (z+f), since (a_C\ge f_C); C's pure-two cap buys (a+f). Conversely (T_C\ge y_C) and so buys both atoms of (W). Both (T,W) buy (H_C(N)), a pure two-head. At D, (T\mid N) is a scalar EFX cut: the second inequality, together with the native pure-pair budget, makes (N_D\ge H_D(T)), while the third makes (T_D\ge P_D=H_D(N)). Both (T,N) attain D's maximum singleton price (z_D). A's bare (x) pays all rival heads: the non-atom heads are pure two-label heads or (z) with a physical label outside (P).

Fix A on (x) and D on (N). If B's greater whole among (T,W) costs at least (H_B(N)), let B choose it and give C the other. The chooser attains (y_B) from the option (W), its own whole pays the other option's head, and the tested comparison pays D. C pays the opposite head and (H_C(N)). D pays either C/B option's head by its (T) guard and its greatest-atom floor on (W).

Otherwise give (A:x, B:N, C:W, D:T). B's whole (N_B\ge H_B(N)\) is strictly higher than both old choices, paying the new heads. C's (W) buys (H_C(T)) and (H_C(N)), and D's (T) buys (H_D(N)) and the exposed pair atoms of (W). This covers both B signs without assuming raw (P) buys an exposed (y) atom.

In particular, if (a) is D-maximal and (a_D>\delta), the last inequality is automatic and the middle one reduces to (d_D\ge a_D-\delta). All comparisons count physical deletions, including ties and observer-zero items.
