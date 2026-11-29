# Closing the final Case 7 offer

This file completes the deficient-triple two-source cycle of Case 7.
Use CT1–CT3 in [case-seven-triple-source.md](case-seven-triple-source.md)
and CT4–CT6 in
[case-seven-triple-completion.md](case-seven-triple-completion.md).
We work at the extremum (6) on positive profiles.

The only branch left by those results has

\[
B_S=F=\{a,b,c\},\quad B_T=X=\{x,r\},\quad
B_R=V=\{z,w\},\quad B_H=\{h\},
\]

with sole envy edge \(S\to H\). Agent \(S\) is deficient, and
\(T,R,H\) are capped and have favourite \(h\). The pool good is
\(p\). The minimal offers and crossings are

\[
C=a+b+p\text{ witnessed by }T,\qquad
x+p\text{ witnessed by }H,\qquad
z+p\text{ witnessed by }H,
\]
\[
v_R(a+r)>u_R,\qquad v_R(c+r)>u_R,
\qquad v_R(F)<m_R.
\tag{CT7.1}
\]

The choice of \(z\) is an offer from the terminal pair source \(R\).
CT4 excludes a witness \(S\), CT6 covers a witness \(T\), and
self-promotion excludes a witness \(R\); thus only \(H\) remained.

## Theorem CT7: the common-favourite endpoint offer is closed

The displayed branch has a complete EFX allocation or an increase
of (6).

**Proof.** We first show that a surviving state satisfies

\[
v_R(X)<m_R.
\tag{CT7.2}
\]

Since \(H\) witnesses \(z+p\) but did not envy the old source pair
\(z+w\), it values \(w\) below \(p\). By Lemma 20, every proper
subset of \(F+w\) is therefore affordable to \(H\) at \(h\): the
three-good subsets are \(F\) itself or a set \((F-e)+w\), bounded
by the old unenvied \(F\) or the already affordable \((F-e)+p\).

Suppose instead that \(v_R(X)\ge m_R\). Choose \(Z\subseteq F+w\)
inclusion-minimal subject to exceeding one of the thresholds

\[
(t_S,t_T,t_R,t_H)=(u_S,u_T,m_R,v_H(h)).
\]

Such a subset exists because \(S\) strictly prefers \(F+w\) to its
old triple. The witness may be chosen among \(S,T,R\): \(H\)
cannot witness a proper subset, and if the minimal set is all of
\(F+w\), then \(S\) witnesses it too. Use these assignments:

| Witness | \(S\) | \(T\) | \(R\) | \(H\) |
|---|---|---|---|---|
| \(S\) | \(Z\) | \(X\) | \(h\) | \(z+p\) |
| \(R\) | \(h\) | \(X\) | \(Z\) | \(z+p\) |
| \(T\) | \(h\) | \(Z\) | \(X\) | \(z+p\) |

Every row is disjoint. Every observer meets its threshold for the
proper subsets of \(Z\); in particular \(T\)'s threshold is its
old value \(u_T\), attained on \(X\) in the first two rows.
The only other nonsingleton targets are pairs. In the first row
\(S\) strictly improves while the other three stay capped, and in
the other two rows all four are capped. These are partial EFX
allocations and give an increase of (6) or completion by Corollary 5.
This proves (CT7.2).

Comparing (CT7.2) with the second crossing in (CT7.1) gives

\[
v_R(x)<v_R(c).
\tag{CT7.3}
\]

If \(v_H(x+z)\ge v_H(h)\), use

\[
S:h,\qquad T:a+b+p,\qquad R:c+r,\qquad H:x+z.
\]

All four are capped. Every observer of the minimal triple
\(a+b+p\) meets its old utility: \(S\) reaches its favourite,
\(R\) strictly improves by (CT7.1), and \(H\) reaches its old
singleton value. Hence all deletions of that triple pass. The
remaining targets have at most two goods, so Corollary 5 completes.
We may thus assume

\[
v_H(x+z)<v_H(h)<v_H(z+p),
\quad\text{and consequently}\quad v_H(x)<v_H(p).
\tag{CT7.4}
\]

Now consider the partial allocation

\[
S:h,\qquad T:a+b+x,\qquad R:c+r,\qquad H:z+p.
\tag{CT7.5}
\]

It leaves only \(w\) unassigned. All four holders attain their caps.
For \(T\), the safe pair-swap bound gives \(v_T(x)\ge v_T(p)\), so
\(v_T(a+b+x)\ge v_T(a+b+p)>u_T\). For \(R,H\), use their
crossing and witness inequalities; \(S\) receives its favourite.

Only the triple \(a+b+x\) needs deletion checks beyond the automatic
singleton bounds at the caps. Agent \(R\) accepts every deletion
already at its cap: \(a+b\) is a proper subset of \(F\), while by
(CT7.3)

\[
v_R(a+x)<v_R(a+c)<v_R(F)<m_R,
\qquad
v_R(b+x)<v_R(b+c)<v_R(F)<m_R.
\]

Agent \(H\) accepts every deletion at its old utility. The pair
\(a+b\) is a proper subset of the original minimal offer \(C\).
By (CT7.4), the pairs \(a+x,b+x\) are cheaper than the corresponding
proper subsets \(a+p,b+p\) of \(C\), which were old-affordable.

If \(S\) objects to a deletion \(K\) of \(a+b+x\) while holding
\(h\), give that offending pair to \(S\), give \(h\) to \(T\), and
retain \(c+r,z+p\) at \(R,H\). These are four disjoint capped
packets, all of size at most two. Corollary 5 completes them.
Otherwise \(S\) accepts every deletion of the triple as well, so
(CT7.5) is partial EFX with four capped holders, and Corollary 5
again completes it. This exhausts the final branch. \(\square\)

## Corollary CT8: Case 7 is closed

Graphs with two or three incoming edges at the singleton are covered
by Lemmas 1 and 6 and Propositions 16–17. On the remaining single-edge
graph, choose a shortest source-witness cycle. Direct cycles and
cycles using only pair sources have the earlier rotation arguments.
A shortest three-source cycle is covered by Theorem 25. A two-source
cycle containing the triple has one of two orientations:

- The deficient source holds a pair and the other cycle source holds
  the triple: Theorem 29 applies.
- The deficient source holds the triple: Lemmas 20–23 and CT1–CT3
  reduce to a favourite \(h\) or \(r\) at the other pair source.
  CT5 closes a favourite \(r\). With favourite \(h\), a terminal
  offer from that pair has a witness among \(S,T,H\): CT4 excludes
  \(S\), CT6 closes \(T\), and CT7 closes \(H\).

These alternatives exhaust Case 7. All comparisons are hand
inequalities for actual labelled goods. The proof of CT7 and the
assembled coverage have independent reviews; no computational
certificate is used.
