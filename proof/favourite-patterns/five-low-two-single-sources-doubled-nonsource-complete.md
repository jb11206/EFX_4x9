# Two singleton strict sources and a doubled nonsource: complete

Let the four physical marks \(C,D,F,G\) each weakly dominate every one of five physical low goods \(x,y,t,p,v\) at every finite nonnegative additive observer. Work at a fixed-priority receipt-lexicographic maximum over literal EFX allocations with one premium per bundle and exactly four of the five lows assigned. The premiums and lows can change owners in this comparison class. Literal deletion includes deleting each physical good, including those of price zero. Suppose the two strict sources hold the two singleton-padded marked packets in
\[
S:C+x,\qquad T:D+y,\qquad I:F+t+p,\qquad J:G,\qquad v\text{ free}.
\]
Here “strict source” means indegree zero in the strict whole-envy graph, so every old row buys its entire source packet. The doubled I is not a source. There is a complete literal EFX allocation. The proof uses no restriction on how the fixed priority was chosen and no peak or lower-price ranking assumptions.

Write \(U=F+t+p\) and \(H_i=(F+\max_i(t,p))_i\) for its actual deletion head price at observer i. Every old row buys \(H_i\) and the two source wholes \(C+x,D+y\); in particular raw C,D,F are old-paid. The strict graph is acyclic at a lex maximum, because rotating a strict cycle preserves physical bundles and strictly improves all rows of the cycle. Thus every vertex is reached from a strict source.

## Hard opposite witnesses and the exact indispensable old price banks

An append of v to S exposes \(C+\max(x,v)\) at each observer. The old source whole C+x is already paid. Consequently a blocking observer strictly desires \(C+v\), relative to its own old receipt. Analogously a blocked T append requires a strict \(D+v\) desire. If either has no such witness, it completes directly.

No \(C+v\) witness can be S-reachable. Send its desired \(C+v\) along the strict S path to it, move the old predecessor receipts intact, and keep the other physical source \(D+y\) and the physical U (possibly rotated on that path). The old x is freed and v assigned; actual positive heads are still just raw C,D and H. Exactly four assigned, all changed rows strictly improve. The D-side argument is identical with roles swapped. Thus the two kinds of witnesses are exclusively opposite-cone reachable.

The singleton same-mark swaps at the sources give \(x_S\ge v_S\), \(y_T\ge v_T\), since a strict change would keep all the old literal heads. If S itself is hard for \(D+v\), give S \(D+x\), its strict price, and give the actual \(C+v\) witness that packet along its opposite T path. Keep U intact, possibly moving it along the path. Exactly four distinct lows \(x,v,t,p\), with only old-paid raw C,D and H, and all changed rows gain. The analogous case of hard C at root T is likewise excluded. With both appends blocked the two witnesses are therefore the two distinct nonsources in opposite cones. Without loss of generality label the sources and their markers/tails so that the actual witnesses are I:D+v and J:C+v. Their exclusivity forces the exact arcs \(S\to I,\ T\to J\) and no others. If the orientations are reversed, only the labels S/T, C/D and x/y are interchanged; the physical goods do not change.

At I, old \(C+v\) is paid by the own-cone exclusion; at J old \(D+v\) is paid similarly. Hence \(D_I>C_I,\ C_J>D_J\). Old D+y and C+x already imply \(v_I>y_I,\ v_J>x_J\). If also \(x_I\ge v_I\), use \(S:U,\ T:G,\ I:D+x,\ J:C+v\). If \(y_J\ge v_J\), instead use \(S:U,\ T:G,\ I:D+v,\ J:C+y\). Each is exactly four used with all four strict gains and only old H and raw C,D bills. Therefore
\[
v_I>\max(x_I,y_I),\qquad v_J>\max(x_J,y_J).
\]

There are two further **source** prices:
- Old S pays \(D+x\). Otherwise \(S:D+x,\ T:G,\ I:U,\ J:C+v\) gives three strict gains and keeps I, with exactly four lows x,t,p,v and only literal raw C,D,H. Therefore it also pays \(D+v\) via \(x_S\ge v_S\).
- Old T pays \(C+y\). Otherwise \(S:U,\ T:C+y,\ I:D+v,\ J:G\) gives three strict gains and keeps J, with exactly four lows y,t,p,v and only old raw C,D,H. Old T pays \(D+v\) via its actual old D+y and \(y_T\ge v_T\).

Also old I buys \(C+y\) because \(y_I<v_I\) and it pays old C+v. The source C+x pays old raw C at all rows, and old D+y pays raw D. Do not infer a raw G budget at T: T strictly envies G. A new actual T:G is a gain, with G genuinely bare in every construction below.

## A complete two-packet swap whenever prospective U buys C+y at S

Assume \((F+t+p)_S\ge(C+y)_S\). Always keep \(T:G\) bare and \(I:D+v\), both strict gains. Compare at J the value of \(Q=C+x+y\) with \(H_J\).
- If \(Q_J\ge H_J\), give S U and J Q. At S U beats old C+x and buys C+y by assumption, hence buys the literal C+max(x,y); raw D is old-paid. J on Q buys H by test and raw D from \(C_J>D_J\).
- If \(Q_J<H_J\), give S Q and J U. At S Q keeps or improves C+x and pays the old H and raw D. At J \(U_J\ge H_J>Q_J\), so it buys C+x,C+y and raw D because \(C_J>D_J\).

In both orientations T on gained G and I on gained D+v buy the C+x/y prices from the old explicit banks and H/raw D from old or their own packet. The only heads are C+max(x,y), raw D, and H; G emits zero. All five physical lows assigned.

## High T-native automatically satisfies the swap premise

If \((D+x)_T>G_T\), then \(x_T>y_T\) because \(G_T>(D+y)_T\). If \(y_S>x_S\), just swap the two physical old singleton source pads, obtaining \(S:C+y,\ T:D+x,\ I:U,\ J:G\). This leaves all actual positive heads unchanged (raw C,D,H) and exactly four used, but both changed rows strictly gain. Impossible. Hence \(y_S\le x_S\), and S's strict envy of U gives \(U_S>(C+x)_S\ge(C+y)_S\). The preceding two-packet swap completes. No relative-priority inference is used.

## Lower T-native: three exact price cases at J

Now assume \(G_T\ge(D+x)_T\), including equality. In addition to old D+y and D+v and the old C/H budgets, T on bare G can buy \(D+x\) by this explicit test. Let \(\ell\) be J-dearer of the two physical natives x,y (break a tie arbitrarily), \(k\) the other.
1. If \(U_J\ge(C+\ell)_J\), use
\[
S:C+x+y,\qquad T:G,\qquad I:D+v,\qquad J:U .
\]
J buys both C single quotes by test and raw D via \(C_J>D_J\). S retains C+x and pays old H, raw D; I/T gain and pay old C+x/y and H. Only old H, raw D, and C+max(x,y) expose.
2. If \(U_J<(C+\ell)_J\le(D+v)_J\), use
\[
S:C+x+y,\qquad T:G,\qquad I:U,\qquad J:D+v .
\]
J on D+v buys C+x/y through the inequality, and H because \(H_J\le U_J<(C+\ell)_J\). I retains U and pays C+x/y and raw D from its old cross banks, S retains/gains and pays H and raw D, T gains and pays all positive heads. The same three actual head types appear.
3. If \(U_J<(C+\ell)_J\) and \((D+v)_J<(C+\ell)_J\), use
\[
S:U,\qquad T:G,\qquad I:D+v+k,\qquad J:C+\ell .
\]
Only H, raw C, and \(D+\max(v,k)\) are positive heads. S strictly gains on U and buys D+x and D+v from its forced old source prices and D+y from the other old source whole. T on G buys both D individuals from the lower-wing test for x, and from old D+y and D+v otherwise; it buys raw C and H from its gain. I strictly gains via its actual \(D+v\) desire and buys the old H/raw C prices. J on C+\(\ell\) buys H because it is greater than U, and the D head because \(v_J>\max(x_J,y_J)\) makes its head exactly \(D+v\) at J. All tails specifically t,p,v,k,\(\ell\) occur once.

Either high or lower branch applies. Every allocation declared complete assigns all nine physical objects and all comparisons allow weak equalities; arithmetic heads are computed by deleting one actual low of minimum price from its physical marked packet. There is no remaining selection test in this source shape.
