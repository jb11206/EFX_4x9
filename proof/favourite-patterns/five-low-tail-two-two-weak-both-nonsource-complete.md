# Weak-raw 2+2: both nonsource vetoes, unrestricted prices

Four distinct physical marks C,D,F,G weakly dominate all five final lows at every observer. At a fixed-base Pareto maximum among partial literal EFX states using exactly four finals, two strict sources have old packets \(S:C+a+b,\ T:D+c+d\), the other two packets are bare, and v is free. All old receipts buy C+v and D+v. Suppose both source append vetoes are attained at nonsources, meaning a nonsource wants some C+v+native C tail and another nonsource wants some D+v+native D tail. Then complete literal EFX exists, without a lower-pair floor, priority, common low rank, or any further old price hypothesis.

We use the [coordinatewise four-used restoration](five-low-tail-four-used-restoration.md) from each literal EFX seed using at most three finals. All source wholes C+a+b,D+c+d are unenvied and thus old-paid, and so are both raw C,D and all own native C and D singleheads. Any such C depth-one vetoer cannot be S-reachable: move it along its S path, retain old D+c+d, and use exactly four; the only modified literal C heads are C+v or C+native, already old-paid. Similarly no D depth-one vetoer is T-reachable. Since the strict-envy graph is a DAG (cycle rotations improve), each row is source-reachable. Hence the two nonsource vetoers are distinct, and after naming them \(I:F\) for C and \(J:G\) for D, the strict old arcs are exactly S→J and T→I. No arc between I and J would preserve these exclusive cones, and no strict arc enters a source.

Choose a I-native among the old C tails and c J-native among the old D tails, so
\[
L=C+v+a\text{ is strictly wanted at I},\qquad
V=D+v+c\text{ is strictly wanted at J}.
\]
Here b and d are the respective native complements. Old purchases of C+a+b at I and D+c+d at J imply \(b_I<v_I\), \(d_J<v_J\). Also J old buys both C+v+a,C+v+b by own S-side reachability and the exact safe spend just noted; similarly I old buys D+v+c,D+v+d.

## At least one offmark single is universally paid

Every T-cone row T,I already buys C+d. Any strict desire for it along T crosses opposite J:V via S→J, using three physical tails (d versus v,c). The literal heads are raw C and D+max(v,c), old-paid. All paths retain old receipts and the terminals gain, so coordinatewise restoration contradicts maximality. J also pays C+d old, since d_J<v_J and J buys C+v. Thus only S could fail C+d.

Symmetrically every S-cone row S,J old buys D+b by opposite I:L, and I buys it because \(b_I<v_I\) and D+v is old-paid. Thus only T could fail D+b. If both of these possible old source failures occurred, give \(S:C+d,\ T:D+b,\ I:F,\ J:G\). Both sources gain, all actual heads are raw C,D, universally old-paid, and the physical pads d,b are distinct. This is a two-used Pareto improvement that restores to four, contradiction. Therefore at least one of C+d and D+b is universally old-paid. Interchange the two sides if necessary so C+d is universally paid.

## The C triple and two clean orientations

Let \(Q=C+a+b+d\). Every T-cone row buys both C+d+a and C+d+b old: if any is strictly desired, put that physical C double along T opposite actual J:V via S→J. The two doubles use exactly four disjoint tails and have old-paid heads (C+d universal, C+native old, D+max(v,c) old). Every moved row keeps its old receipt or gains, with strict gains, contradiction. Thus T and I buy H(Q) old. J buys it old too: old C+a+b pays the native pair, and \(d_J<v_J\) bounds C+d+a,C+d+b by the old-paid C+v+a,C+v+b. All old also buy \(H(V)=D+\max(v,c)\).

First suppose prospective S G buys H_S(Q). If I's Q buys H_I(V), use \(S:G,\ T:F,\ I:Q,\ J:V\). S,T gain along their old bare arrows, I pays the opposing active head by cutoff, J gains and retains the C head budget, F/G remain bare, and both bare rows pay the two active heads. If instead \(Q_I<H_I(V)\), use \(S:Q,\ T:F,\ I:V,\ J:G\). At I, \(V_I\ge H_I(V)>Q_I\ge H_I(Q)\). S's Q keeps old C+a+b and pays H_S(V), and T/J pay both active heads through their old paid budgets and T's gain. Bare heads zero.

## A failed actual C head at S is a physical paired spend

If prospective S G fails H_S(Q), select its actual maximum failed \(P=C+d+p\) with \(p\in\{a,b\}\): the pure native C+a+b is already old-paid. Let n be the other of a,b. There are two physical disjoint active doubles P (tails d,p) and V (tails v,c), leaving precisely tail n. Their actual heads C+max(d,p),D+max(v,c) are universally old-paid. S strictly wants P over even its prospective G, and J strictly wants V over G. Keep T:F bare, and first try \(S:P,\ J:V,\ I:G+n\). S/J buy exposed raw G and the other active head through their strict improvements over G and old bills. T F gains and buys both active heads from old, and raw G from the absence of old T→J. If I G+n buys the two active heads, complete.

Otherwise give I its greater whole of P or V. That price exceeds its G+n because some actual head was unpaid, hence pays exposed raw G as well as the other active head. Give G+n to the displaced S or J and leave the other winner on its strictly desired active packet. The displaced bare-side recipient buys both active literal heads: S's G strictly exceeds its old receipt and already would pay both small heads, and J's G is its old receipt. It owns G+n and so does not need to pay its own raw G, though it does. The other active owner pays exposed G from its unchanged strict gain. T F remains bare and retains all invoices. This assigns all five distinct physical lows and checks every literal deletion.

Thus the whole both-nonsource weak-raw geometry is complete, even when a raw offmark singleton fails at exactly one source and when both prospective source mixed-pair debts would physically overlap. Equality is treated as payment, and every maximum used is an actual physical deletion including a zero-valued tail.