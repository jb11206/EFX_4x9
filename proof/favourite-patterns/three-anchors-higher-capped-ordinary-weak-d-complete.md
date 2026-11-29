# Higher capped detached favorite: complete ordinary weak-D price range

## Result and notation

Let four rows have finite nonnegative additive prices on nine physical goods and favorites x,x,y,z respectively, with x,y,z pairwise distinct. The six other physical goods are pure, forming L. Let $H_i(Q)=\max_{w\in Q}v_i(Q-{w})$ over **every physical deletion**, with empty head zero. Assume
$$
 y_B\ge \max(z_B,\max_B L),qquad y_C\ge \operatorname{Top}_{2,C}(L).
$$
Then a complete literal EFX allocation exists in this entire higher-capped orientation. This is not a general 4×9 theorem: it requires the displayed orientation and price assumptions, though it imposes no B purchase of a native pure pair and no C-scalar-price interval.

Let P be a physical D-top pure pair, $S=L-P$. If $P_D\le  z_D$, D is pure-two capped at its lower detached anchor, so the [capped lower theorem](three-anchors-detached-two-cap-complete.md) already applies. Otherwise let $\delta=P_D-z_D>0$. The arguments below also admit $\delta=0$ where tested.

If there is a [four-paired-floor seed](four-paired-floors-complete.md), complete it there. Otherwise neither shared x-floor can be reached by a pure pair (use the paid pair at that shared row and give separately padded native x,y,z to the three other rows). Neither shared x-floor can be reached by (z+s) with s∈S either: that mixed paid pair, D's paid physical P, and separately padded x,y for the other two rows would be a seed. Thus both shared x floors buy every pure pair and every ordinary outside-P mixed z+s. These arguments preserve literal physical goods, including ties.

For shifts of a native mixed A charge from z+p to y+p, we may take $y_A\ge  z_A$. If not, either a pure atom at A reaches z_A and the [shared pure-price entrance](three-anchors-shared-pure-atom-complete.md) applies, or relabel old A as the higher-priced shared row and swap detached anchors. Old A now has old z priced above old y and every pure atom; old C is the capped lower detached row, so the [capped lower theorem](three-anchors-detached-two-cap-complete.md) applies with the new labels.

## Exhaustive router

Write $\gamma=y_C-z_C\ge 0$. Choose a physical C-maximal label (ain S); among C-maximizing labels, **choose a D-maximizing label whenever an intersection exists**. Put $R=S-a$. A physical e∈R is C-guarding if $e_C\ge  a_C-\gamma$; it is C-cheap if $e_C\le  a_C-\gamma$. At equality it can serve either purpose; choose according to the actual recut. The router does not require selecting an old C scalar split; in particular it covers all points of the usual 3/3 scalar intervals and their endpoints.

1. **One-pad D margin.** If $\delta\ge max_D S$, use the existing [one-pad-margin theorem](three-anchors-higher-capped-one-pad-complete.md) at every C price. Its lower/internal/upper scalar subrouter is exhaustive. This includes equality at the D margin threshold.
2. **Weak D, but C pays every outside mixed atom head.** If $\delta<\max_D S$ and $\gamma\ge  a_C$, use the [weak one-atom theorem](three-anchors-weak-d-ordinary-one-atom-gap-complete.md). This treats all D rank bands; its reverse mixed C complementary price uses the actual scalar $T\mid  y+k+g$ when both physical spares are too cheap to purchase the old head. The boundary $\gamma=a_C$ is included here.
3. **Weak D, small C gap, common physical maximum.** Now $\gamma<a_C$ and $\delta<\max_D S$. If a is D-maximal, $a_D>\delta$. Use the [common-maxima theorem](three-anchors-weak-d-ordinary-common-maxima-complete.md). It distinguishes:
   * Any distinct physical C-guarding e and D-funded d $(d_D\ge  a_D-\delta)$: the [two-scalar hinge](three-anchors-weak-d-ordinary-two-scalar-hinge.md) applies.
   * An individually D-funded mark exists, but no distinct pair exists: either no C guard exists, so all three pads are cheap and choose a D-greatest reserve in R, or the guard and funded sets are the same sole physical label, leaving two cheap pads. In both cases the [stable native z+a swap](three-anchors-weak-d-ordinary-cheap-pair.md) pays the actual B tariff without a B floor inference from raw P.
   * No R mark is individually funded: D's physical z+a buys every pure **three**-head on (P+R). Use the [no-funded pure-size router](three-anchors-weak-d-ordinary-no-funded.md) together with the [common-maxima replacement of its W-dearer B case](three-anchors-weak-d-ordinary-common-maxima-complete.md#no-r-label-is-individually-d-funded). The latter explicitly removes the earlier C-wide-poverty premise and hence handles the paid pure triple consisting of all of R (both omissions native). Paid C pure-three, paid pure-four with no paid three, and no paid four are exhaustive and include equality as paid.
4. **Weak D, small C gap, opposed physical maxima.** Otherwise choose any physical D-maximum g distinct from a. It satisfies $g_D>\delta$. If either physical label e outside {a,g} C-guards, use the [opposed-maxima theorem](three-anchors-weak-d-ordinary-opposed-maxima-complete.md). It first tests the two possible physical hinge orientations in D; if both fail, the exact gap $a_D+f_D<\delta<g_D-f_D$ ensures raw P already pays H_D(z+a+f). B's actual pure tariff is then either native-plus-g or raw P, both explicitly exhausted. If neither outside label C-guards, both are C-cheap, and the [complete opposed two-cheap fallback](three-anchors-weak-d-ordinary-cheap-pair-complete.md) handles every B tariff; it never assumes raw P buys an exposed y atom.

This proves the entire stated higher-capped orientation without importing any other 3×8 or 4×9 proof method, without a solver, and including physical labels whose observer price is zero. In particular, it closes the old ordinary C-scalar weak-margin interval after the previously resolved lower, internal, and upper gaps.
