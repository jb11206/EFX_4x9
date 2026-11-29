# The three-against-one favorite pattern

**Theorem.** Four agents with finite nonnegative additive values on nine physical goods have a complete EFX allocation if three agents choose the same favorite and the fourth chooses a different favorite. EFX here means the literal weak inequality after deletion of every physical good from another bundle, including a good worth zero.

Use the same-route [common-favorite custody reduction](three-plus-one-common-favorite-custody-reduction.md) and [four-to-three source reduction](three-plus-one-four-two-reduces-to-three-three.md). To recall their complete interface: approximate the original values by positive prices at every atom with the originally chosen favorite strictly highest in each row. At the modified positive instance raise only the minority \(D\)'s quote for \(x\) to its quote for \(y\), with \(x\) the shared favorite and \(y\) the minority's original favorite. The [all-shared proof](all-shared-proof/README.md) applies to a common weak favorite. The custody proof transfers the modified allocation back or, by the reductions \(5/1\to4/2\to3/3\), leaves a modified complete EFX allocation
\[
 A:Y=\{y,s\},\qquad B:P,\qquad C:Q,\qquad D:\{x\},
 \qquad |P|=|Q|=3.
\]
Neither price change nor physical reduction requires a different full four-agent theorem. Suppose the original positive instance has no complete EFX allocation, so each earlier tested return fails. Below all receipts and heads are measured at the original prices, unless explicitly referring to the modified allocation. Write \(H_i(L)=\max_{g\in L}v_i(L-g)\).

Let \(r\) be an \(A\)-cheapest atom of \(Q\) and \(q\) a \(C\)-cheapest atom. Put \(R_A=Q-r\), \(R_C=Q-q\). The custody reduction provides the following facts for this surviving \(3/3\):
1. \(Y_A>x_A\), \(v_A(R_A)>x_A\), \(v_C(R_C)>x_C\), and \(P_D<y_D\).
2. All majority rows pay every pair of \(T=P+q\) from their \(x\) floor. Both \(A\) and \(B\) also pay every physical triple of \(T\) from that floor. These are respectively the disjoint native-pair and omitted-atom exchange, and the native source holder's cut with the old minority pad.
3. \(q_D<s_D<r_D\) and \(v_A(s)>v_A(q)\). These follow from the two possible minority pad choices in the custody proof.
4. The old modified allocation gives \(P_B\) enough to buy the atoms of \(Y\) and the maximum literal pair of \(Q\) at \(B\). At the modified \(D\), bare \(x\) has value \(y_D\) and pays every old competing literal head.

In particular \(r,q\) are different physical goods, and we write \(Q=\{r,q,z\}\).

## One reverse cut proves the source holder can buy the quartet

Try the complete physical allocation \(A:x,\ B:T,\ C:R_C,\ D:Y\). Here \(A\)'s bare \(x\) buys all heads of \(T\) by fact 2, and also buys each of the remaining exposed atoms. \(B\)'s larger \(T\) buys the atoms of \(R_C\) and \(Y\) from the old \(P\)-guards. \(C\) and \(D\) both receive their true favorite floor; their only possible shortfall is an actual triple head of \(T\).

If \(D\) has a strict shortfall, give \(D\) that actual triple \(W\subset T\), \(A:Y\), \(C:R_C\), and \(B:x\) with the unique refunded atom of \(T\). All four receipts now buy their true favorite atoms. The only additional non-atom heads are the actual pairs of \(W\), bought by all three majority rows by fact 2. This completes immediately. Thus, under the supposed failure, \(D\) has no shortfall, and \(C\) must have one:
\[
 H_C(T)>v_C(R_C)>x_C.
\]
In particular \(v_C(T)>x_C\).

## The final allocation

Give
\[
 \boxed{A:\{z,s\},\quad B:\{x\},\quad C:P+q,\quad D:\{y,r\}.}
\]
The packets are disjoint and cover the nine goods. At \(A\), \(z+s\) is more valuable than \(z+q=R_A\), by fact 3, so it pays every opposing exposed atom, and fact 2 buys every head of \(T\). At \(B\), bare \(x\) buys the two opposing pairs' atoms and all heads of \(T\) by the same fact. At \(C\), the whole \(T\) buys its true favorite, as just proved, and every opposing nonempty head is an atom. At \(D\), \(y+r\) buys every atom. A head of \(T=P+q\) is either the whole \(P\), strictly below \(y_D\), or \(q\) with two of its atoms, whose value is at most \(q_D+P_D<r_D+y_D\). Thus all literal comparisons hold, a contradiction.

For general nonnegative valuations, at each row add a vanishing positive increment to all atoms and another such increment to its selected favorite. Apply the positive strict-favorite theorem and take an infinite subsequence with the same complete physical allocation. The inequalities for all physical one-good deletions are closed; they survive the limit even at zero prices and at tied favorite values. This finishes the entire \(3+1\) pattern.
