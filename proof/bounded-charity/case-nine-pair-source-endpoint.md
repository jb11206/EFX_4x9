# Closing the final separated-edge pair endpoint in Case 9

This file completes the residual pattern identified after PC4–PC5 in
[the pair-endpoint cuts](case-nine-pair-cuts.md). The reductions and the
other favourite branch are proved in
[the separated-edge continuation](case-nine-separated-edges.md).

Work at the extremum (6) on positive profiles. The old allocation is

\[
B_D=\{y,c\},\qquad B_J=\{x,f,g\},\qquad
B_R=V,\qquad B_H=\{h\},
\]

with pool good \(p\), exactly the envy edges \(D\to R\) and
\(J\to H\), and minimal offers

\[
y+p\text{ witnessed by }J,
\qquad x+p\text{ witnessed by }R.
\]

Agents \(D,R,H\) are capped, while \(J\) is deficient. In particular
\(v_J(y+p)>u_J\) and \(v_D(V)>u_D\ge m_D\).

## Theorem PC11: a favourite in the witnessed offer gives an immediate improvement

If \(x\) is a favourite of \(R\), the displayed pattern cannot occur
at the extremum (6).

**Proof.** Use the disjoint partial allocation

\[
J:\{y,p\},\qquad D:V,\qquad
R:\{x\},\qquad H:\{h\}.
\tag{PC11.1}
\]

Every target has size at most two. The singleton targets have empty
deletions. The two pair targets consist of goods from old nonsingletons
or the old pool, so every singleton remaining after their physical
deletions was affordable at every old utility. Agent \(J\) now has
more than its old utility. Agents \(D,R,H\) all attain their caps and
therefore afford every singleton. Thus (PC11.1) is partial EFX.

Agent \(J\) strictly improves from below its cap. Agent \(D\) remains
capped on \(V\), agent \(R\) remains capped on its favourite singleton
\(x\), and \(H\) keeps its old capped singleton. If \(J\) becomes
capped, the capped-agent count increases. Otherwise the count remains
three and the sum of capped utilities strictly increases. Either way
(6) increases, irrespective of the possible fall in \(R\)'s raw
utility. This is a contradiction. \(\square\)

The argument only needs \(J\) to improve from deficiency; it does
**not** require \(y+p\) to reach \(J\)'s cap. Extra goods may remain
in the pool because (6) is maximized over all partial EFX allocations.

## Corollary PC12: the separated-edge residual is closed

Lemma PC8 proves that every favourite of \(R\) lies in
\(\{x,h\}\). A favourite \(h\) is covered by Theorem PC9, and a
favourite \(x\) is covered by Theorem PC11. This also handles a tie
between the two goods: either applicable theorem suffices.

These alternatives exhaust the residual graph. Combined with PC4 and
PC5, they close every one-edge witness path ending at the pair in
Case 9. The earlier PC10 restrictions are therefore unnecessary for
completion and do not represent a remaining gap.

The proof uses no computed premise. Its use for arbitrary nonnegative
valuations is through the existing positive-profile reduction and its
closedness argument for complete allocations, which checks deletion
of every physical good, including a good valued at zero by the
observer.
