# Two favorite pairs: both groups have disjoint funded pairs

Four finite nonnegative additive rows select favorites \(x,x,y,y\) on nine physical goods, with \(x\ne y\). A pure pair excludes \(x,y\) and is funded at a row if it reaches that row's favorite price. Suppose each group's union of funded pure pairs contains two physically disjoint pairs. Then a complete literal EFX allocation exists.

## Reduce to a four-label core

If four disjoint pairs fund four distinct rows, use [four-funded-pair completion](four-paired-floors-complete.md). Otherwise, every X-funded pure pair intersects every Y-funded pure pair: a disjoint opposite-group pair selection could be assigned to its actual funders, leaving the two native favorites and distinct pads for their mates.

Fix disjoint X pairs \(ab,cd\). Each of two disjoint Y pairs must meet both, so after relabeling the Y pairs are \(ac,bd\). Every funded pair lies within the physical core \(R=\{a,b,c,d\}\), since it meets both disjoint pairs of the other group. Every pure pair containing one of the three outside goods \(O\) is therefore strictly below the native floor at every row. Also both displayed opposite-group pairs are below the native floor at each observer: each of these two pairs is disjoint from another funded pair in its own group, so it cannot itself be funded by the opposite group. No single row can fund both disjoint pairs of its own group. Otherwise their additive sum is at least twice its favorite, and one of the two displayed opposite-group pairs on the same four atoms would also be funded there. Thus each displayed pair can be given to a different native owner within its group; the mate's raw pair is strictly below the native floor. Finally the foreign favorite plus any one outside good is strictly below the native floor at each row. Otherwise assign that foreign favorite plus an outside pad to the row, give its mate its native favorite plus a distinct outside pad, and give the two opposite rows their funded pure pairs. This would be a four-pair seed.

## Dispose of large outside receipts

If some row funds a pure triple using at most one core good, give it that triple and give the opposite group one of its funded pairs avoiding the triple. The two other rows take their native favorites, one remaining pad each. The triple only exposes pure pairs containing an outside good, universally capped by the native floors, and every other head is atomic.

Otherwise every head of a one-core quartet is below every native floor. If any row values its highest core atom plus all of \(O\) at least as highly as its foreign favorite, give it that quartet. Its mate receives bare native favorite. Give a funded opposite owner its physical pair avoiding the quartet's core atom, and give the remaining opposite row its native favorite padded by the unused core atom. The quartet recipient buys the exposed foreign favorite by test and all exposed core atoms by maximality. The other rows afford its pure deletion heads from their native floors. This completes.

We may thus assume at each row that its foreign favorite costs strictly more than its highest core atom plus all of \(O\).

## One final switch, without a surplus condition

Choose a row \(i\) of the X group and give its mate bare \(x\). Let \(H,J\) be the native Y pairs, ordered \(H_i\ge J_i\).

- If \(y_i+\max_i O\ge H_i\), give \(i\) the bundle \(y+t\) for its favorite \(t\in O\). Give each native Y owner its old pair padded with a different remaining outside good. At \(i\), all opposing pair heads are raw \(H,J\) or a core atom with an outside good, paid by its receipt. At either Y owner, the other raw Y pair is below its own native floor, and so are pure heads with an outside good. The exposed \(y,t\) are also paid from the favorite. The bare X mate buys all opposing pure heads from its caps and the exposed atoms \(y,t\) from its favorite.
- If \(y_i+\max_i O<H_i\), give \(i\) unpadded \(H\). Give the native owner of \(J\) its \(J+t\), where \(t\) is its favorite outside good, and give the former native \(H\) owner \(y+u+v\) for the remaining two outside goods. At \(i\), the raw \(J\) is at most \(H_i\); all other heads are core plus outside, two outside goods, or \(y\) plus one outside. Each is at most \(y_i+\max_i O\) by the foreign-high inequality and the favorite \(y\)'s value at this row exceeding the whole outside pool. At \(J+t\)'s owner, its funded \(J\) and favorite outside pad buy \(y\) plus either other outside good, and its native floor buys the pure pairs and exposed \(H\) atoms. At \(y+u+v\)'s owner the raw \(J\) and all pure outside pair heads are below its native favorite, and the exposed atoms of \(H\) are also paid. Bare \(x\) buys the mixed \(y+\)outside heads from the cross-anchor bound and all pure heads from its pair caps.

Every physical good is assigned in either case, and all comparisons include literal zero-valued deletions. This settles the both-groups-disjoint-pairs entrance, not every \(2+2\) instance.
