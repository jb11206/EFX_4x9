# Completing the quartet-source orientation of Case 2

**Status: checked hand argument for one source-size orientation.** This
file closes the one-edge Case 2 branch with the quartet at the positive-
path source $D$ and the pair at the other source $J$. It uses Proposition
Q and the new lemmas in [the continuation](two-singletons-continuation.md).
The opposite orientation is closed separately by
[Theorem TS13](two-singletons-pair-source.md).

Use $D\to H$, with $H$ holding $h$ and $K$ holding $k$. Let $F=B_D$ be
the quartet, $Y=B_J=\{x,r\}$ be the pair, and $Q=x+p$ be the offer from
$J$ witnessed by $H$. The unique favourite of $J,K$ is $k$. Set
$t_J=\min\{u_J,m_J\}$. Lemma TS1 gives $v_J(F)<t_J$.

**Theorem TS10.** This orientation admits a complete EFX allocation or
an increase of (6).

**Proof.** A one-good upper part in an offer from $D$ is excluded by
Lemma TS3, and a three-good upper part is handled by Theorem TS8. We
may therefore assume there is a minimal offer with two upper goods.
Choose a pair $E\subseteq F$ maximizing $v_J(E)$ among all quartet pairs.
Then $C=E+p$ beats $u_J$, since its value is at least that of the known
offer. Every proper subset of $C$ is affordable at all old utilities,
by the unenvied source bundle and the pair bounds in Lemma TS3. Thus
$C$ itself is a minimal offer with $J$ as its sole witness.

Write $L=F\setminus E=\{c,d\}$. The inequalities

$$
v_J(F)<t_J\le u_J<v_J(E+p)
$$

give $v_J(L)<v_J(p)$. Each of $x,r$ is worth at least $p$ to $J$;
otherwise replacing the cheaper pair good by $p$ would give $J$ a
self-witnessed minimal pair. Define the positive offer excess

$$
\delta=v_J(E+p)-u_J>0,
$$

and name $g\in L$ to maximize $v_J(g)$. Let $l$ be the other good of $L$.

First record the safety of the lower packets. The mixed packet $E+r$ is
envied by $J$, because $v_J(r)\ge v_J(p)$. Lemma 7 therefore makes the
opposite mixed packet $x+L$ unenvied by every agent. The union of lower
parts $r+L$ is unenvied as well. Consequently each of
$x+c,x+d,r+c,r+d$ is unenvied. The remaining pairs inside $Y+L$ are
subsets of the old sources. Thus every triple inside $Y+L$ has affordable
deletions at every old utility.

## 1. The offer excess is smaller than the larger lower good

Suppose $\delta<v_J(g)$. Use the two disjoint packets

$$
C'=(F-g)+p=E+l+p,\qquad T=Y+g.
$$

Both beat $u_J$ for $J$. Since $E$ is a highest-valued pair of $F$,
every deletion of $C'$ other than $F-g$ has $J$-value at most
$v_J(E+p)=u_J+\delta$, and $v_J(F-g)<t_J\le u_J$. Deleting $l$ attains
the former bound. Hence

$$
d_J(C')=u_J+\delta<u_J+v_J(g)=v_J(T).
$$

Also $v_J(g)<v_J(p)\le\min\{v_J(x),v_J(r)\}$, so
$d_J(T)=u_J<v_J(C')$. Agent $J$ can therefore hold either $C'$ or $T$
and accept every deletion from the other.

Agents $H,K$ accept $C'$ at their old utilities: deleting $p$ leaves a
subset of the unenvied source $F$, and any other deletion leaves two
quartet goods plus $p$, bounded by Lemma TS3. They accept $T$ because
its deletions are the unenvied sets $Y,x+g,r+g$. Let $D$ choose its
preferred packet from $C',T$, give the other to $J$, and keep the old
singletons with $H,K$. Agent $D$ accepts the other packet by preference.
All other comparisons have just been checked. These packets partition
all nine goods, so this is complete EFX.

## 2. The offer excess is at least the larger lower good

Suppose $\delta\ge v_J(g)$. This time use

$$
C=E+p,\qquad T=Y+L.
$$

Since $v_J(L)<v_J(p)\le\min\{v_J(x),v_J(r)\}$, the largest deletion
from $T$ for $J$ removes the less valuable of $c,d$. Therefore

$$
d_J(T)=u_J+v_J(g)\le u_J+\delta=v_J(C).
$$

Conversely $d_J(C)\le u_J<v_J(T)$. Once again $J$ can hold either
packet and accept every deletion from the other. The packet $C$ is safe
at the old utilities. If $H,K$ also accept the deletions of $T$, let $D$
choose between $C,T$ and give the other to $J$, keeping the two old
singletons. The same comparison checks give complete EFX.

Otherwise an objection by $H$ or $K$ to a deletion of $T$ cannot concern
$x+L$ or $r+L$, which were shown unenvied. It must concern one of

$$
Z=Y+c\quad\text{or}\quad Z=Y+d.
$$

All pairs inside either triple were shown unenvied above. Hence the
offending triple $Z$ is a globally minimal envied set, even though $J$
also witnesses it. It is disjoint from $C=E+p$.

If $H$ objects, assign $D:h,\ H:Z,\ J:C,\ K:k$. Every agent weakly
improves over its old utility, three strictly. The only nonsingleton
targets are the two globally minimal envied sets, so this is a strict
Pareto improvement preserving partial EFX.

If $K$ objects, give $Z$ to $K$ and $C$ to $J$. The goods left are
$h,k$ and the member $l'$ of $L$ not used in $Z$. Use the cap-status
table of Theorem TS8 with $l'$ in place of $r$:

| Old cap status | Assignment to $D$ | Assignment to $H$ |
|---|---|---|
| $H$ deficient; $J$ capped | $h+l'$ | $k$ |
| $H,J$ both capped | $k+l'$ | $h$ |
| $J$ deficient; $H$ capped | $k$ | $h+l'$ |

These are the only possibilities by Proposition Q. In the first row
$H$ envies $k$ and $D$ envies $h$. In the second row $D$ directly envies
$k$, since it reaches $K$ but the capped singleton holder $H$ cannot
provide a path to $K$. In the third row $k$ is $D$'s favourite by
Proposition Q. Hence every agent meets its old utility in each row.
All deletions from $C,Z$ remain affordable.

The only additional nonsingleton is the displayed pair. In the first
row, its goods $h,l'$ are affordable to $H$ at its favourite $k$, to
$K$ above its cap, and to $J$ above $u_J$; the latter did not envy $h$
and could afford $l'$ individually. In the second row, the goods $k,l'$
are affordable to $H$ at its favourite $h$, to $K$ above its cap, and
to the capped $J$ above $u_J\ge m_J=v_J(k)$. In the third row, the
goods $h,l'$ are affordable to $D$ at its favourite $k$, to $K$ above
its cap, and to $J$ above $u_J$. The remaining target is a singleton.
This verifies every physical deletion and gives complete EFX.

Both comparisons of $\delta$ with $v_J(g)$ and all possible objections
have been covered. Equality is included in the second branch. Together
with Theorem TS8, the whole quartet-$D$ orientation is closed.
$\square$

## Other Case 2 orientation

The one-edge orientation with a pair at $D$ and a quartet at $J$ is
closed by [Theorem TS13](two-singletons-pair-source.md). Together with
the previously closed direct-cycle, two-positive-path and length-two
branches, these results complete Case 2.
