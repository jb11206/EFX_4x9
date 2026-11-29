# Complete three-favorite collision stratum: physical pattern \(x,x,y,z\)

## Statement

Let four rows have finite nonnegative additive values on nine distinct physical goods. Suppose one can choose physical maximizing labels for the four rows in the pattern \(x,x,y,z\), with x,y,z pairwise distinct. Then there is a complete allocation satisfying literal EFX, counting every one-good deletion including a physical good valued at zero.

Here "physical pattern" refers to the **selected labels**. Individual rows may have arbitrarily many tied favorites. The result does not assume unique maximizers at a row, and does not cover every 4×9 favorite pattern. Write A and B for the rows choosing x, and C,D for those choosing distinct y,z; L is the six other physical labels. Put \(H_i(T)=\max_{g\in T}v_i(T-\{g\})\) with empty head zero.

## Orientation and earlier complete entrances

Use the [four-paid-pair theorem](four-paired-floors-complete.md) if four physically disjoint pairs pay their owners' favorite floors. Its signature is nine goods, four disjoint pairs reaching each own favorite price; it permits one free physical label. Otherwise both shared x floors buy every pure pair: if a pure pair reached one row's x, give that pure pair to that row and separately pad physical x,y,z for the other three, giving the forbidden four pairs.

If some shared row i has \(\max_i L\ge\max(y_i,z_i)\), use the [shared pure-price theorem](three-anchors-shared-pure-atom-complete.md). This includes exact ties. Otherwise orient the detached labels so \(y_B\ge z_B\) at a chosen shared B (swap C and D with y,z together if necessary). It follows that \(y_B\ge\max(z_B,\max_B L)\). This is merely relabeling two detached rows and their already selected physical favorites, not asserting that a row has a unique favorite or changing which two rows chose x. No price order at A is inferred from B's price order.

If \(z_D\ge\operatorname{Top}_{2,D}(L)\), use the [lower-detached-cap theorem](three-anchors-detached-two-cap-complete.md), whose signature is the above B ordering and the displayed cap on the lower detached D row. If \(y_C\ge\operatorname{Top}_{2,C}(L)\), use the [higher-detached-cap theorem](three-anchors-higher-capped-ordinary-weak-d-complete.md), whose signature is the same B ordering and the displayed cap on C. Both caps include equality. In particular the C/D orientation is valid even if both shared rows have the same detached price ordering: the proof has both possible capped positions, and does not assume that one may always swap roles and retain the B ordering.

## Both detached rows strictly uncapped: physical native routing

Now each detached row has a pure pair strictly above its favorite. Say a physical pair at C is **paid** if its C value is at least y_C (including equality). Choose two physical D-top pure labels \(d_1,d_2\), with \(d_{1,D}\ge d_{2,D}\) and all remaining D pure prices at most \(d_{2,D}\). Pair ties choose arbitrarily. The common general [padded D theorem](three-anchors-both-uncapped-padded-native-complete.md) has the following signature: choose a physical pure pad r of D, and let P be C's physical top pair after r is removed. Require P paid at C, and
$$
 z_D+r_D\ge\operatorname{Top}_{2,D}(L-r),\qquad
 r_D\ge\max_D(L-(P+r)).
\qquad(G)
$$
Then the full proof applies, including its two wide-cut arities, at every remaining price. The first test is the actual pure-two D guard, and the second pays each active mixed y+one head outside C's physically protected P. This theorem does not require D to retain its native pure pair.

* If some C-paid pure pair avoids \(d_1\), take \(r=d_1\). Its residual C-top pair wins at least the original paid witness. D's largest pure atom r and its own favorite z buy both tests (G).
* If every C-paid pure pair contains \(d_1\) and some paid pair avoids \(d_2\), take \(r=d_2\). The newly chosen residual C-top pair is paid and physically contains \(d_1\), by the stipulated universality. Every other active pure atom is at most \(d_{2,D}\). Any active pure pair costs at most \(d_{1,D}+d_{2,D}\le z_D+d_{2,D}\), since z is D's selected favorite. Hence both weak tests (G) hold. This line applies equally if \(d_1,d_2\) tie at D and if multiple C residual top choices tie.
* Otherwise every C-paid pure pair contains both \(d_1,d_2\), so the **only physical** such pair is \(P=\{d_1,d_2\}\), also D's selected top pair. This conclusion uses equality as paid: an equal-priced physical alternative avoiding either native mark would already have entered above. Put \(S=L-P\) and \(\delta=P_D-z_D>0\). If \(\delta\le\max_D S\), choose r physically D-greatest in S. C's residual paid top pair remains exactly P. Then \(z_D+r_D\ge P_D=\operatorname{Top}_{2,D}(L-r)\) and the second (G) is D-maximality within S. This includes \(\delta=\max_D S\) and all possible external D rank ties.
* In the only remaining case, C has the unique common physical paid P and \(\delta>\max_D S\). Use the [complete common-native large-surplus theorem](three-anchors-common-native-large-surplus-complete.md). Its signature is precisely unique paid C:P = D-top P, D margin strictly exceeding every outside atom, and the above B ordering/no-seed branches. It divides at \(\eta=P_C-y_C\le a_C=\max_C S\) versus \(\eta>a_C\). The first uses C's physically padded y+a paying even raw P, native D scalar ranks and exact mixed C veto. The second uses an actual two-row tail 2/2 cut or common dominant tail h, and spends every A/C actual wide-head veto into a complete separated-anchor recut. No C cap on raw P is assumed except where its new physical receipt actually pays that price.

The four exits are exhaustive for any physical top choices. They do not count distinct numerical prices as distinct physical labels and neither silently moves a tied native label into both sides. All referenced proofs certify actual deletion heads, including ties and zero-valued atoms. Thus the entire selected physical \(2+1+1\) collision stratum is proved, independently of any other 4×9 track.
