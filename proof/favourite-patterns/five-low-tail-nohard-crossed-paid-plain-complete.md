# Complete no-hard crossed 3+1: paid bare P, all small-guard signs and witness depths

Four bare high marks C,D,F,G weakly dominate five physical finals. At the fixed-base exactly-four-used Pareto maximum, old packets are \(S:C+A,T:D+t,I:F,J:G\), \(A=\{x,y,z\}\), v free, strict graph exactly S→J and T→I. All old buy C+v, J strictly wants \(E=D+v\), and S's prospective G buys \(P=C+t\). Then a complete literal EFX allocation exists. This note proves the S-small-failure branch without any I witness ranking or depth restriction; combine with the [no-hard crossed nonsource both-guards chapter](five-low-tail-nohard-three-one-crossed-both-guards.md) when all S small terms are paid. The latter can use a minimum-depth nonsource I witness; if a minimum witness is at source T under both guards it is impossible, as shown below.

## Old budgets and S-ordering without alignment

If the C append succeeds, finish. Its failed head is of form C+v+two original; choose globally minimum size of an original subset witnessing a strict desired C+v+subset: one or two, since no hard C+v. Its actual new head only uses C+old originals and strictly smaller-depth terms, all old-paid. Such a witness cannot be S-reachable (send it via S, keep D+t and [restore four](five-low-tail-four-used-restoration.md) if needed). Thus it is at T or I. Separately each S-reachable row buys every C+v+single original whether global depth one or two, by the same S-side reset.

All old buy source wholes C+A,D+t; both I/J sinks, S wants G and buys F; T wants F and buys G. J's E veto gives v_J>t_J, hence J buys every P+original from old C+v+original. Old I/T buy C+t via J:E along S and T-path desired C+t, raw changed heads, restore four from two. Then I/T old buy P+any original by that strict cross using a C double and restore from three. The only extra literal C+t is paid at S via prospective G and J via v_J>t_J and its gain. T itself cannot be a global depth-one witness since v_T≤t_T by the D one-slot argument and P+original old paid. If S and J both small-guard, T cannot global depth two either: a T-desired C+v+two requires its \(P+\)two weakly dearer at T as v_T≤t_T; pair that C triple with J:E via S and exactly four used, all small C terms paid at S/J/I/T. Contradiction. Thus the [both-small-guards proof](five-low-tail-nohard-three-one-crossed-both-guards.md) applies whenever S buys all small terms.

Assume S's prospective G fails some P+original. Choose S-native x, let \(U=P+x>G_S\), y,z others. Then S old buys E, or else v_S>t_S would buy all P+original from its already paid C+v+original budget. Since \(U_S>G_S>(C+A)_S\), \(t_S>y_S+z_S\), so S old buys D+y,D+z from its old D+t budget. I/T old buy D+y,D+z by crossing S:U strictly above old and desired D+y or D+z along T, three used with actual heads C+t,C+x,D paid old at those rows; restore contradiction. I/T old buy E by T reachability (a D+v veto could be one-slot replaced along T with exact four). Every prospective F observer in T/I retains all these old small bills.

For omitted \(r=y,z\) set \(L_r=P+(A-\{r\})\) (C triple), so \(L_{r,S}>G_S\). Keep J:E,T:F as follows. If \(D_I>\max(L_{r,I},G_I)\), instead put I:E,S:L_r,J:G+r,T:F. I buys H(L_r) and raw G by D dominance; S L_r buys exposed G,D by gain; J G+r buys all small C terms and raw D old; T F buys all terms. If \(\max(L_{r,I},G_I)\ge D_I\) and \(G_I\ge L_{r,I}\), give I:G+r,S:L_r,J:E,T:F. I pays the C head and D through G≥L_r and max≥D; S L_r pays exposed G,D by its gain; J/T pay G and C small old or from gain. Otherwise \(L_{r,I}>G_I\) buys raw D and G, so if S G+r buys H(L_r), use I:L_r,S:G+r,J:E,T:F. The two remaining S pad-guard failures imply
\[
 U_S>(G+\max(y,z))_S ,
\]
since at S every actual H(L_r) term other than U is either ≤U by x native or old C+two-original. All uses of G+r at S retain its G purchase and old D/raw C budget.

If prospective T F fails a D+r for r=y,z, give \(S:U,T:D+r,I:F+v,J:G+\text{other}\). T gains above F, buys raw F,G and C atoms; S U gains and buys F,G,D raw; I F+v and J G+other buy all old actual raw/atomic costs. This optional early exit is only needed if the corresponding D+single had not already been forced; the earlier forcing in fact gives T's F these bills.

## One G head and actual F/J spends

Let \(Q=G+y+z\). If max(U_I,Q_I) buys raw D, let I whole-choose U or Q, S other, J:E,T:F. The I chooser buys opposing head and D; S U pays H(Q) by threshold, S Q pays C+t,C+x by old G, both D raw. J E and T F pay C atoms/raw D old or from gain. If the max at I fails raw D, use I:E,S:U,J:Q,T:F instead: I E funds both heads from D dominance, S U pays H(Q), J Q buys C atoms/D raw from old G, F as before.

In either arrangement any T F veto \(G+\rho\) (rho T-native of y,z, sigma other) spends \(T:G+\rho,I:F+\sigma,S:U,J:E\). T's strict gain buys raw F and C/D atoms; I F+sigma buys exposed G and C/D old; S U and J E gain above G and buy raw F/G and C/D old. Complete. If no T veto and J was on Q, complete. Otherwise only J at E may veto H(Q).

Let \(K=G+\rho\) be J's actual desired G+one above E (rho J-dearer of y,z, sigma other), and \(B=E+\sigma\). If J K pays its actual counterpart \(H(B)=D+\max(v,\sigma)\), let I take greatest whole among U,B,K, T:F. If I U, use S:K,J:B; if I B use S:U,J:K; if I K use S:U,J:B. S U gains above G and buys all Dsmall and raw G; S K buys all small C/D from old G and S's exposed D-single budgets. J B gains above old G and buys C atoms, raw G; J K pays Dmixed by test and C atoms old. I's max pays opposed actual heads and T pays all old. No domination of sigma by v at I is needed.

## J's G+rho cannot pay its last D+sigma

If J K fails H(B), it strictly wants D+sigma above K>E>G. Since rho is J-native, J also wants D+rho above old G. **Every global minimum C witness must use both rho and sigma**: if it omits one, cross J:D+that-omitted along S (S:G) with the actual T-path C+v+subset. These are physical disjoint replacements, their C-small and raw D heads all old-paid by minimality; at most four used and coordinatewise restore yields contradiction. Thus this can only be global depth two, with all actual minimizers containing y,z.

Moreover old J G buys C+v+y+z: otherwise let it take that C triple on its S path, retain D+t, exactly four used and depth-two heads universally paid, contradiction. The failing mixed head also implies both y_J,z_J>v_J>t_J (since D+sigma>K>E). Put
\[
 H=C+t+x+v,\qquad B^*=D+y+z .
\]
J's B* strictly beats its old G. Its old G already buys every term of H(H): P+x and C+x+v old, and \(P+v\le C+v+y+z\) at J. S H gains above U>G and buys D+y,D+z old. Therefore the candidate is S:H,J:B*, plus bare G and F at I/T.

Any prospective F at i∈{I,T} may only fail P+v among the candidate's heads (all other terms old-paid). Spend it \(i:C+t+v,\ S:G+x,\ J:B^*,\text{other}:F\). The i recipient gains above F and buys raw G, D+max(y,z), S G+x buys both D singles and C+t,C+v old, J B* gains above G and pays exposed G and C atoms, other F old. If no such F veto, both F observer prices buy all candidate heads. If either i bare G also buys both actual H(H) and H(B*), use S:H,J:B*,i:G,other:F, complete.

Otherwise at either i choose the larger among the two actual maximal physical head prices \(H_i(H),H_i(B^*)\); it exceeds G_i. If that is D+rho' (rho' i-dearer of y,z), spend \(i:D+\rho'\) singly, \(S:H,J:G+\sigma'\) (sigma' other), other:F. The i recipient buys raw G and all C-head terms by its max; S H pays exposed G and raw D through its gain; J G+sigma' buys H(H) and raw D old, F same. If the maximum is a C head instead, assign that physical C double at i (one of P+x,P+v,C+x+v), give S the G mark with the omitted member of {t,x,v}, keep J:B*, other:F. i buys exposed G and H(B*) from its max. S G+one pays D+y,D+z old and small C atoms through old G (including C+t paid by premise); J B* gains above G paying exposed G and small C atoms, F observer old. All five finals placed.

This exhausts the final J veto in both depths. Together with the separate both-guard case, the exact crossed paid-bare-P no-hard graph is fully solved. No ranking assumptions, no hard C+v premise, and no solver are used. Literal greatest deletion heads include ties and physical zeros.
