# Complementary packets for the pair-source singleton endpoint in Case 9

Use the exact-path restrictions SE4–SE7 in
[case-nine-single-edge.md](case-nine-single-edge.md). In this orientation

\[
B_D=\{y,r\},\quad B_J=F=\{x,f,g\},\quad B_R=V,
\quad B_H=\{h\},
\]

and the offers are \(C_D=y+p\), witnessed by \(J\), and \(Q=x+p\),
witnessed by \(H\). The exact envy graph is \(D\to H\to R\), with
\(J\) isolated, and \(D\) is the only deficient agent. The source
sizes and all deletions here refer to physical goods.

## Proposition SE10: a conditional completion for the pair source

There are complementary packets \(C,T\) partitioning
\(B_D\cup B_J\cup\{p\}\) such that:

1. Both are worth more than \(u_J\) to \(J\), and \(J\) accepts every
   deletion from either while holding the other.
2. Every deletion from either packet is affordable to \(D,H,R\) at
   their old utilities.
3. A complete EFX allocation exists if
   \[
   \max\{v_H(C),v_H(T)\}\ge\max_{z\in V}v_H(z).
   \tag{SE10}
   \]

**Proof.** Every minimal offer from \(D\) has only \(J\) as witness,
since \(D\) reaches the other three agents. Every minimal offer from
\(J\) has only \(H\) as witness: a witness \(D\) gives the direct
source cycle, a witness \(R\) gives the already closed length-two
witness path, and a self-witness gives a single-source improvement.

Write \(u=u_J\). SE7 and the witness inequality give

\[
v_J(y+r)<m_J\le u<v_J(y+p),
\]

so \(v_J(r)<v_J(p)\). For each \(z\in F\), the pair \(z+p\) has
affordable singleton deletions and cannot be witnessed by its source
\(J\). Thus \(v_J(z+p)\le u\). It follows that \(v_J(y)>v_J(z)\)
for every \(z\in F\), and that the sum of any two goods of \(F\)
is at least \(v_J(p)\).

Choose \(A\subseteq F\) maximizing

\[
\min\{v_J(C),v_J(T)\},\qquad
C=y+p+A,\quad T=(F\setminus A)+r.
\]

The empty choice makes both packets worth more than \(u\), so the
maximizer does too. Hence \(v_J(A)<v_J(r)<v_J(p)\). The two-good
bound just proved implies \(|A|\le1\).

For completeness, the least-good argument establishing mutual EFX is
as follows. Put \(\delta=v_J(y+p)-u>0\). If \(\delta\ge v_J(r)\),
any nonempty \(A\) would lower the initially smaller value
\(u+v_J(r)\), so take \(A=\varnothing\). The pair \(y+p\) is at
least as valuable as \(T\), and its deletions are affordable at \(u\).
Both comparisons follow. If \(\delta<v_J(r)\), maximality bounds
the difference of the two packet values by \(v_J(r)-\delta<v_J(r)\).
If the larger packet is \(T\) and its largest deletion exceeds \(C\),
its least good is smaller than that difference; it is not \(r\), so
moving it from \(F\setminus A\) to \(A\) strictly increases the
smaller value. If the larger packet is \(C\), then \(A\ne\varnothing\),
and its least good belongs to \(A\): it is below \(r,p,y\). An offending
deletion again permits moving this least good and increasing the
smaller value. Both contradict maximality. This proves item 1.

Every globally minimal envied subset of \(T\) has sole witness \(J\).
Indeed \(T\) avoids \(y\), while \(y+p\) is an offer witnessed by
\(J\). A witness in \(\{D,H,R\}\) is reachable from \(D\), and the
single-set construction of Lemma 7 would be a strict Pareto improvement.
Since \(v_J(T)>u\), fix such a globally minimal set \(S\subseteq T\).

If \(A=\{z\}\), then \(p+z\) must be unenvied. Otherwise it is a
minimal offer from \(J\), with sole witness \(H\). Give it to \(H\),
give \(S\) to \(J\), give \(h\) to \(D\), and retain \(V\) at \(R\).
The packets are disjoint; minimality and the old pair deletion bounds
verify EFX; and \(D,H,J\) strictly improve. This is impossible.
Likewise \(y+z\) is unenvied. Agent \(J\) does not envy it because
\(v_J(z)<v_J(r)\) and \(v_J(y+r)<u\). Any witness among \(D,H,R\)
can instead receive \(y+z\) while \(J\) receives \(S\), with promotion
along the old path from \(D\) to that witness. For a witness \(R\),
that path assigns \(h\) to \(D\) and \(V\) to \(H\); all its agents
strictly improve. The two minimal packets are disjoint from each other
and from the old path bundles. Every deletion is old-affordable, giving
a forbidden Pareto improvement.

Thus all deletions of \(C\) are affordable to \(D,H,R\) at their old
utilities: \(C\) is either the original pair or the triple \(y+p+z\),
and the pair \(y+p\) has no witness among these three agents.

Suppose a proper subset \(E\subsetneq T\) exceeds an old utility of
one of \(D,H,R\). Choose \(Z\subseteq E\) inclusion-minimal subject
to such an excess, and let \(i\) witness it. Give \(Z\) to \(i\),
give \(C\) to \(J\), and promote along the old path from \(D\) to
\(i\). Keep unused old bundles. Every proper subset of \(Z\) is
old-affordable to \(D,H,R\). Also

\[
v_J(Z)\le v_J(E)\le d_J(T)\le v_J(C).
\]

Thus \(J\) accepts even the whole \(Z\) at its new utility. The
preceding paragraph checks every deletion from \(C\). All old path
bundles are disjoint from the two new packets and retain their old
bounds because every participant improves. This is again a strict
Pareto improvement. Item 2 follows.

Finally give \(h\) to \(D\), keep \(V\) at \(R\), let \(H\) choose
its preferred packet \(C\) or \(T\), and give the other to \(J\).
Items 1–2 check \(J,D,R\); preference checks \(H\) against the other
packet, and (SE10) checks its singleton deletions of \(V\). The target
\(h\) has empty deletion. This complete partition proves item 3.
\(\square\)

## Proposition SE11: a favourite in the remaining pair closes this orientation

In the pair-source orientation, a favourite of \(R\) in \(V\) gives
a completion or an increase of (6).

**Proof.** First, in a surviving state every pair \(P\subseteq F\)
satisfies \(v_R(P)<m_R\). Otherwise the disjoint assignment

\[
D:h,\quad H:V,\quad J:y+p,\quad R:P
\]

gives four capped holders: \(H\) envies \(V\), \(J\) witnesses
\(y+p\), and every target has at most two goods. Corollary 5 applies.
Consequently all deletions from the old triple \(F\) are affordable to
\(R\) at its cap, even if its raw utility falls.

Use \(C,T\) from SE10. That proposition completes the allocation unless
some \(z\in V\) satisfies

\[
v_H(z)>\max\{v_H(C),v_H(T)\}.
\]

Let \(w\) be its mate. Both \(x\) and \(p\) occur in the union of
the two packets, so \(v_H(z)>v_H(x),v_H(p)\).
If \(R\) favours \(w\), assign

\[
D:h,\quad H:x+z,\quad J:y+p,\quad R:w.
\]

These disjoint packets cap all four: \(H\) prefers \(x+z\) to its
witnessed \(x+p\). Every target has at most two goods.

It remains that \(R\) favours \(z\). Choose \(Z\subseteq\{y,r,w\}\)
inclusion-minimal subject to exceeding one of the thresholds
\((u_D,m_J,m_R,m_H)\). Such a set exists since \(y+r+w\) strictly
improves \(D\). Use the following four witness assignments:

| Witness | \(D\) | \(J\) | \(R\) | \(H\) |
|---|---|---|---|---|
| \(D\) | \(Z\) | \(F\) | \(z\) | \(h\) |
| \(H\) | \(h\) | \(F\) | \(z\) | \(Z\) |
| \(J\) | \(h\) | \(Z\) | \(z\) | \(x+p\) |
| \(R\) | \(h\) | \(F\) | \(Z\) | \(z+p\) |

The packets are disjoint in every row. The first strictly improves
\(D\) while preserving the other caps; every other row caps all four.
In the last row \(v_H(z+p)>v_H(x+p)>m_H\). Threshold minimality
checks every deletion from \(Z\). For the old triple \(F\), its
observers \(D,H\) meet their old utilities; \(R\) either meets its
cap on \(z\) or exceeds it on \(Z\), so the first paragraph supplies
its required deletion bounds. All other nonsingleton targets are pairs.
This proves partial EFX and the claimed improvement or completion.
\(\square\)

## Subsequent completion

SE10 supplies the complementary cuts used by
[Theorem SE12](case-nine-singleton-completion.md), which proves the
missing fixed-pair singleton bound and completes the allocation.
SE11 and [SE9](case-nine-triple-source.md) remain valid additional
favourite restrictions, but SE12 does not require them. Every one-edge
singleton-endpoint branch is now closed.
