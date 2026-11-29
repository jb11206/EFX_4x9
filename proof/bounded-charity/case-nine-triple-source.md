# Case 9 singleton endpoint: continuing the deficient-triple branch

Use SE1–SE8 in [case-nine-single-edge.md](case-nine-single-edge.md).
The old bundles are

\[
B_D=F=\{a,b,c\},\quad B_J=Y=\{x,r\},\quad
B_R=V=\{z,w\},\quad B_H=\{h\},
\]

with pool good \(p\), offers \(C_D=a+b+p\) witnessed by \(J\)
and \(Q=x+p\) witnessed by \(H\). The remaining envy graph is
exactly \(D\to H\to R\), and \(D\) is the sole deficient agent.
The favourite of \(J\) is \(h\); the favourites of \(R\) are restricted
to \(h\) and its own pair. We work on positive profiles, with unique
favourites when needed; the reduction supplies the eventual closed-set
extension once every case is proved.

## Proposition SE9: the remaining pair holder must favour the singleton

The deficient-triple branch has a completion or an increase of (6)
whenever \(R\) has a favourite in \(V\).

**Proof.** Proposition SE8 already completes the allocation unless there
is a good \(z\in V\) such that

\[
v_H(z)>\max\{v_H(C_D),v_H(Y+c)\}.
\tag{SE9a}
\]

It also handles the case where \(R\) favours the other good \(w\in V\).
It remains that \(z\) is a favourite of \(R\). In particular
\(v_R(z)=m_R\). Since \(Y+c\) contains \(x\), (SE9a) and the
witness inequality for \(Q\) give

\[
v_H(z+p)>v_H(x+p)>v_H(h)=m_H.
\tag{SE9b}
\]

Choose \(Z\subseteq F+w\) inclusion-minimal subject to exceeding at
least one of the thresholds

\[
(t_D,t_J,t_R,t_H)=(u_D,m_J,m_R,m_H).
\]

Such a subset exists because the whole \(F+w\) strictly improves
\(D\). Every actual deletion from \(Z\) is affordable at all four
thresholds. Use any witness of \(Z\), with the following allocation:

| Witness | \(D\) | \(J\) | \(R\) | \(H\) |
|---|---|---|---|---|
| \(D\) | \(Z\) | \(Y\) | \(\{z\}\) | \(\{h\}\) |
| \(H\) | \(\{h\}\) | \(Y\) | \(\{z\}\) | \(Z\) |
| \(J\) | \(\{h\}\) | \(Z\) | \(\{z\}\) | \(Q\) |
| \(R\) | \(\{h\}\) | \(Y\) | \(Z\) | \(z+p\) |

All packets in each row are disjoint: \(Z\subseteq F+w\) avoids
\(Y,z,h,p\). In the first row \(D\) strictly improves while all other
holders retain their caps. In the other rows all four agents attain
their caps, using (SE9b) in the last row. For the target \(Z\), use
threshold minimality. Every other nonsingleton target is a pair, whose
single-good deletions are affordable at the three caps and at the
old utility of \(D\); the only noncapped holder occurs in the first
row. Thus all four rows are partial EFX. The first increases (6), and
Corollary 5 completes each of the other three. \(\square\)

## Subsequent completion

SE9 reduces its own analysis to the common-favourite branch. The later
[Theorem SE12](case-nine-singleton-completion.md) completes this source
orientation without requiring that extra restriction: it repairs the
chooser's comparison with the fixed pair directly. Thus the conditional
SE8 construction and every favourite alternative in this file are now
closed within the assembled proof.

This threshold construction was independently checked for disjointness,
actual deletion inequalities and potential changes. No computation is
a proof premise.
