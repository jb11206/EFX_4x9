# One pure-pair defect: opposite disjoint paid triples, complete

Four original nonnegative additive rows \(A,B,C,D\) select physical favorites \(x,x,y,y\). Only \(C\) may exceed its favorite on a pure pair; the other rows cap every pure pair. There are seven pure goods. Suppose disjoint pure triples \(T,U\) belong to opposite clans and pay strictly more than their receivers' favorite. If \(C\) is an owner, assume its receipt also buys the other triple's actual head; there is no extra assumption if \(C\) is not an owner. Then there is a complete EFX allocation in the original rows. Write \(H_i(S)=\max_{g\in S}(S-g)_i\) for the actual deletion head, including zero-valued goods. In the synthetic-disjoint application, \(C\)'s receipt exceeds \(\operatorname{Top}_2^C(L)\), so this condition is automatic. The principal scope is the case where \(C\) is not a triple owner: that case uses precisely the other rows' ordinary favorite floors and no synthetic valuation.

## The case with \(C\) not a triple owner

Orient so \(A:T\) and \(D:U\), and let \(t\) be the seventh pure good. Try \(A:T,B:x,C:y+t,D:U\). Only \(C\) may owe, and its greatest offending actual head is a pure pair. If that head \(E\) lies in \(U\), writing \(u=U-E\), give \(A:T,B:x,C:E+t,D:y+u\). \(C\)'s \(E\) buys \(H_C(T)\) by maximality and covers both exposed atoms of \(y+u\) because \(E_C>(y+t)_C\) and \(y\) is its original favorite. All other receipts cover their heads by native favorite and pure2.

Now the greatest offending head is \(P=\{p,q\}\subset T\), with \(a=T-P\). Thus at the original \(C\),
$$
P_C>y_C+t_C,\qquad H_C(U)\le P_C,\qquad
a_C\le \min(p_C,q_C),\qquad t_C<\min(p_C,q_C).
$$
The last inequality follows by subtracting the other atom, priced at most \(y_C\). Put \(R=U+a+t\), five pure goods. We may freely switch which shared row is active; write it \(i\), and \(j\) for its native \(x\)-mate.

## Exact initial ports and hard prices at both \(x\)-rows

At \(i\), orient \(q\) as its dearer atom of \(P\) and \(p\) as the other. If \((q+a+t)_i\ge\max\{y_i,p_i,H_i(U)\}\), give \(C:y+p,i:q+a+t,j:x,D:U\). \(C\)'s receipt is at least \(P_C\), which buys all rival heads because both \(a,t\) are no dearer than either atom of \(P\) at \(C\). The other two guards buy all pure two-heads and exposed atoms. Failure at both \(i\) forces
$$
M_i:=\max(y_i,H_i(U))>\max(p_i,q_i)+a_i+t_i.
$$
Consider two further ports:
1. \(C:P+t,D:U,i:y+a,j:x\) if \((y+a)_i\ge\max(H_i(P+t),H_i(U))\).
2. \(C:P+t,D:y+a,i:U,j:x\) if \(U_i\ge\max(H_i(P+t),y_i,a_i)\).

These are literal EFX: \(C\)'s receipt at least \(P_C\) buys \(H_C(U)\) and any pair atoms; capped/native \(D,j\) buy all other rival heads; \(i\) has the stated test. If \(H_i(P+t)\le M_i\), port 1 passes when \(M_i=y_i\) and port 2 passes otherwise (\(U_i\ge H_i(U)=M_i> a_i\) in the second case). Thus, after failure of all these ports, \(H_i(P+t)>M_i>\max(p_i,q_i)+a_i+t_i\). This implies \(\min(p_i,q_i)>a_i+t_i\) and \(H_i(P+t)=P_i\). Port 2 failure then gives \(P_i>U_i\), since \(P_i>y_i,a_i\); port 1 failure gives \(P_i>y_i+a_i\).

The symmetry port \(C:P+a,D:U,i:y+t,j:x\) works if \((y+t)_i\ge P_i\), since now \(H_i(P+a)=P_i>U_i\); the original \(C\) budget still holds. Hence the final \(x\)-price conditions are
$$
\min(p_i,q_i)>a_i+t_i,\qquad
P_i>U_i,\qquad P_i>y_i+\max(a_i,t_i)\quad (i=A,B).
$$

## A short native restore or an all-pair cap at \(C\) off \(P\)

Let \(\eta=P_C-y_C>0\). If \(a_C\ge\eta\), give \(C:y+a,i:P+t,j:x,D:U\). The actual \(C\) receipt pays \(P_C=H_C(P+t)\) and \(H_C(U)\). At \(i\), \(P_i\) already buys \(U_i\) and the pair atoms, and the other guards use native floor and pure2. Otherwise \(a_C<\eta\), while \(t_C<\eta\) was the original strict veto. Every pure pair in \(R\) then costs at most \(P_C\): a pair in \(U\) is capped by \(H_C(U)\), and every other pair contains \(a\) or \(t\), whose atom costs less than \(\eta\), while the other atom costs at most original \(y_C\).

If any physical \(Q\subset R\) of size three has \(Q_i>P_i\) at either \(x\)-row \(i\), it gives a complete spend even if \(Q_i<x_i\). At least one omitted \(s\in R-Q\) costs at most \(\min(p_i,q_i)\): if it is \(a\) or \(t\) this is immediate; if both spare atoms lie in \(Q=\{u,a,t\}\), then \((U-u)_i<a_i+t_i\) follows from \(U_i<P_i<Q_i\). Give \(i:Q,j:x,C:P+s,D:y+(R-Q-s)\). At \(i\), \(H_i(P+s)=P_i<Q_i\), and every exposed atom on \(D\)'s pair costs less than \(P_i\) (each \(R\)-atom and \(y_i\) do). \(C\)'s base \(P_C\) buys the two-head of \(Q\) and the exposed pair atoms. \(j,D\) buy all pure two-heads and pair atoms by native favorite. Hence assume \(P_i\) buys all pure triples on \(R\) at both \(x\)-rows.

## Endpoint: the \(y\)-rows cut the reserve

Keep \(A:P,B:x\); divide \(y+R\) between \(C,D\). If \(D\) has a scalar \(2/4\) cut \(y+s\,|\,R-s\) for any physical \(s\in R\), let \(C\) choose its greater whole. Both possible \(D\)-receipts reach \(y_D\) since the width at a scalar cut pays the \(y\) exposed on the pair. \(C\)'s choice reaches its actual \(y_C\). Thus both active rows buy the atoms of \(P\). Both \(x\)-rows buy every possible width head by the strict-\(P\) spend reduction, all pair atoms by the hard prices, and the bare \(x\) is invisible.

It remains to produce a different admissible scalar cut if none of the \(2/4\) cuts exists. Write \(r_1\ge\cdots\ge r_5\) for ranked scalar prices of \(R\) at \(D\), and note \(r_1+r_2\le y_D<\operatorname{Top}_3^D(R)\) (the latter from paid \(U\)). With \(s\) the third-ranked atom, \(y+s\) buys the opposite head \(r_1+r_2+r_4\); hence the failed \(2/4\) must mean \(r_1+r_2+r_4+r_5<y_D\). With \(s\) the fourth-ranked atom, its opposite whole contains the top three and strictly pays \(y_D\); hence the failed \(2/4\) must mean \(r_1+r_2+r_3>y_D+r_4\). The first inequality shows the physical \(D\)-top triple is its only possible paid triple in \(R\), so equals \(U\); \(a,t\) are ranks four and five. The second inequality shows \(U_D> y_D+\max(a_D,t_D)\). Therefore \(U\,|\,y+a+t\) is scalar: \(U\) buys the two-head of the mixed triple, and the mixed triple buys the pure two-head of \(U\) by the pure-pair cap. Let \(C\) select the greater whole, \(D\) other, again \(A:P,B:x\). Both \(y\)-rows reach their original favorite values and guard the atoms of \(P\). Both \(x\)-rows buy every mixed head \(y+a\) or \(y+t\) and the pure two-heads by the hard price bounds.

All conditions use original valuations and are weak unless strict from an actual veto. If \(C\) itself owns one of the opposite paid triples and its receipt buys the other's pure two-head, the direct allocation of the two paid triples, native \(x\) bare, and native \(y\) paired with the last atom already suffices.
