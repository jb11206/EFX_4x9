# Complete EFX for four agents and nine goods: the third-method extension

**Theorem.** Every profile of finite nonnegative additive valuations for four agents and nine physical goods has a complete EFX allocation. This means every good is assigned, and for each observer \(i\), every other agent \(j\), and every physical \(g\in X_j\), \(v_i(X_i)\ge v_i(X_j-g)\). A price of zero at the observer does not exempt a deletion.

Fix one total order of the nine physical goods for ties. At each row select the first good of greatest price. The five multiplicity patterns of the resulting favorite labels exhaust all four-row profiles.

| Favorite multiplicity | Hand proof |
|---|---|
| \(1+1+1+1\) | Give each row its selected favorite. Three rows, in sequence, take their greatest still-available tail. The remaining row receives the last two tails. A row with one tail pays any exposed atom from its own favorite. Its favorite also pays the triple's favorite atom, and its tail is worth at least either of the two unchosen tails. Thus it pays every two-head of the triple, including the two tails together; each is worth at most its chosen tail, and its own favorite is worth at least that much. The triple holder pays all rival atom heads from its favorite. |
| \(2+1+1\) | [Three-favorite router](three-anchors-all-2plus1plus1-complete.md), including its linked correction to the high minority-price branch. |
| \(2+2\) | [Two-clan proof](two-clans-complete-2plus2.md), including the scalar and opposite-root repairs. See the [two-clan reading map](two-clan-reading-map.md). |
| \(3+1\) | [Three-against-one proof](three-plus-one-complete.md): one-sided common-favorite lift, exact width reductions, and the final balanced-source recut. |
| \(4\) | [Common-favorite proof](all-shared-proof/README.md), including the local width-seven/eight insertion proofs and the second-favorite routing. |

Each nontrivial row links to its proof and needed in-route modules. The three-against-one argument uses the common-favorite case, which is established independently and does not depend on the first-favorite three-against-one case. The combined theorem does not use another complete \(4\times9\) proof, a solver certificate, or a black-box general three-agent theorem.

All five cases and the unrestricted theorem have been checked in Lean 4.36.0 at pinned Mathlib. The independent importing audit checks the exact expanded statement, including the unique physical owner of each good and every deletion. This is not a claim of external peer review. It asserts \(4\times9\), not \(5\times10\) or the variable-\(n\) theorem.
