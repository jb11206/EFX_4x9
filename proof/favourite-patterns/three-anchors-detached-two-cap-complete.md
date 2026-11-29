# Complete three-favorite sector with one detached pure-two cap

Four finite nonnegative additive rows A,B,C,D on nine distinct physical goods choose respective favorites \(x,x,y,z\), with \(x,y,z\) distinct. Let \(L\) be the six other physical labels. Assume
\[
y_B\ge\max(z_B,\max_B L),\qquad z_D\ge\operatorname{Top}_{2,D}(L).
\]
Then there is a complete EFX allocation counting every actual one-good deletion, even when that good has value zero. The price-order condition at B and the pure-two bound at D are substantive; this is not all three-favorite profiles.

Use the [four-floor-pair result](four-paired-floors-complete.md) if four separate pairs buy their owners' greatest atoms. If the original [shifted Hall entrance](three-anchors-shifted-hall-complete.md) applies, use its analytical recut. Otherwise let \(q\) be D-greatest physical pure label, \(M=L-q\) and start from D's pair \(z+q\), which buys all needed pure three-heads drawn from M. There is no C or A price restriction except their selected favorites.

## If \(y_B\le\operatorname{Top}_{4,B}(M)\)

There is a scalar cut at B of the six labels \(y+M\) with each side containing at least two physical goods and each whole paying \(y_B\). For a floor seed, give one side \(y\) plus a B-cheapest M label and the other the four remaining M labels. Among cuts with both cardinalities at least two, maximize the smaller whole receipt, and then the cardinality of the poorer side for unequal receipts. If equal receipts can attain the maximum, that cut is already scalar. Otherwise, if the poorer side owes a literal deletion head, the dearer side cannot be a pair, since any singleton price is at most \(y_B\). Move the physical omitted atom from that side to the poorer one. The donor's new price is strictly above the old poorer receipt. A positive moved price strictly improves the old minimum, and zero preserves it while enlarging the poorer side. Both outcomes contradict maximality. Thus the cut is scalar.

If the side containing \(y\) has size two or three, use the \(2/4\) or \(3/3\) transfers in the [bare and crop analysis](no-hall-bare-crop-reduction.md). These transfers only use the scalar guard and both B prices reaching \(y_B\) after the cut has been obtained: the rule used to construct the cut is not invoked again. If the \(y\) side has size four, use the [complete y-quartet theorem](no-hall-low-premium-y-quartet-complete.md).

## If \(y_B>\operatorname{Top}_{4,B}(M)\)

The [high-price reduction](no-hall-bare-crop-reduction.md#a-high-b-price-two-underpaid-quartets-reduce-to-a-five-block) handles the C-paying quartets by shifted Hall and handles all failed naked guards and paid five-block residues. Its remaining case has \(M_D<z_D\) and \(M_i<\max(z_i,q_i)\) at each \(i=A,B,C\). If \(y_B\ge\operatorname{Top}_{3,B}(L)\), the [strong-B low-five proof](no-hall-high-b-low-five-complete.md) closes this case.

Otherwise, \(y_B<\operatorname{Top}_{3,B}(L)\). Let \(p,n\) be the second- and third-greatest physical pure goods at D, using one tie order. The three tests below exhaust the comparison with \(y_B\):
1. If \(\operatorname{Top}_{3,B}(L-p)>y_B\), use the [second-pad scalar crossing](no-hall-high-b-second-pad-scalar.md).
2. Otherwise, if \(\operatorname{Top}_{3,B}(L-n)>y_B\), use the [third-pad scalar crossing](no-hall-high-b-third-pad-scalar.md).
3. Otherwise use the [both-native-mandatory theorem](no-hall-high-b-both-native-mandatory.md).

These are exhaustive cuts of this particular price-ordered, capped three-favorite sector. No solver or pre-existing 4×9 proof is used.
