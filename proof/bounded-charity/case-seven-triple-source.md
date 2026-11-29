# Case 7 with a deficient triple source

Continue the two-source branch of
[Lemmas 20--23](case-seven-continuation.md). The sole old envy edge is
$S\to H$. Write

$$
B_S=F,\qquad B_T=\{x,r\},\qquad B_R=V,\qquad B_H=\{h\},
$$

where $F$ is a triple and $V$ is a pair. The agents $T,R,H$ are capped,
$S$ is deficient, and $h$ is the favourite of $S,H$. The pool good is
$p$, and $Q=x+p$ is a minimal offer witnessed by $H$. The pair source
$T$ values each of $x,r$ at least at $p$, by the safe self-swap test.

The following result does not require the further favourite restrictions
on $T$ or the bound $v_R(F)<m_R$ from Lemmas 21--22.

## Proposition CT1: a favourite in the other source pair

If $R$ has a favourite good in $V$, the profile has a complete EFX
allocation or an increase of (6).

**Proof.** Write $V=\{z,w\}$ with $z$ a favourite of $R$. First suppose
that $w+p$ is envied. Its singleton deletions are affordable at all old
utilities, so it is a minimal offer from $R$, with a witness among
$S,T,H$. It cannot be witnessed by $R$ itself, by self-promotion.

* If $S$ witnesses it, assign $S:w+p,\ T:x+r,\ H:h,\ R:z$.
  Agent $S$ strictly improves, while the other three remain capped.
  Every nonsingleton target is a pair of individually affordable goods.
  Thus (6) increases.
* If $H$ witnesses it, assign $H:w+p,\ S:h,\ T:x+r,\ R:z$.
  All four agents are capped, and every target has at most two goods.
  Corollary 5 completes this partial allocation.
* If $T$ witnesses it, assign $T:w+r,\ H:x+p,\ S:h,\ R:z$.
  The lower-part inequality $v_T(r)\ge v_T(p)$ makes $w+r$ worth
  strictly more than $u_T$. Again all four agents are capped and the
  targets have at most two goods.

These packets are disjoint in each assignment. Consequently a surviving
state has no witness for $w+p$. The terminal pair source $R$ must still
have a proper minimal offer from $V+p$, so $z+p$ has a witness among
$S,T,H$.

Use the four thresholds

$$
(b_S,b_T,b_R,b_H)=(u_S,m_T,m_R,v_H(h)).
$$

Choose $Z\subseteq F+w$ inclusion-minimal subject to strictly exceeding
at least one of these thresholds. Such a set exists because $S$ values
$F+w$ strictly above $u_S$. Every proper subset of $Z$ is affordable at
all four thresholds. The following assignments cover every possible
witness of $Z$.

* For a witness $S$, assign $S:Z,\ T:x+r,\ H:h,\ R:z$.
  Agent $S$ strictly improves and the three others remain capped.
* For a witness $H$, assign $H:Z,\ S:h,\ T:x+r,\ R:z$.
  All four agents are capped.
* For a witness $T$, assign $T:Z,\ S:h,\ H:x+p,\ R:z$.
  All four agents are capped.

In all three assignments, every deletion from $Z$ is affordable at the
recipient's guaranteed threshold. The other nonsingleton targets are
pairs, whose individual goods are affordable to $S$ at $u_S$ whenever
it remains deficient and to the other holders at their caps. Thus these
assignments increase (6) or complete by Corollary 5.

It remains that $R$ witnesses $Z$. Fix $R:Z$, which attains its cap.
Use a witness of the previously identified offer $z+p$ as follows.

| Witness of $z+p$ | Assignment to $S$ | Assignment to $T$ | Assignment to $H$ |
|---|---|---|---|
| $S$ | $z+p$ | $x+r$ | $h$ |
| $H$ | $h$ | $x+r$ | $z+p$ |
| $T$ | $h$ | $z+r$ | $x+p$ |

The first row strictly improves $S$ while preserving the other three
capped utilities. In the other two rows all four agents attain their
caps; in the last row use $v_T(r)\ge v_T(p)$ again. The packet
$Z\subseteq F+w$ is disjoint from every packet in the table. Each
holder meets its threshold for the deletions from $Z$. All other
targets have at most two goods, with the same individual-good checks
as above. Hence the first row increases (6), and the other rows
complete by Corollary 5. This exhausts all witnesses and proves the
proposition. $\square$

## Proposition CT2: an endpoint offer when the favourite is the lower good

Suppose $R$ has favourite $r$, and $H$ witnesses an offer $z+p$ from
$V=\{z,w\}$. Then the branch closes.

**Proof.** Because $V$ was unenvied by $H$ and $z+p$ is witnessed by
$H$, we have $v_H(w)<v_H(p)$. Lemma 20 gives
$v_H((F-e)+p)\le v_H(h)$ for each $e\in F$, as well as
$v_H(F)\le v_H(h)$. Hence every proper subset of $F+w$ is affordable
to $H$ at $h$.

Choose $Z\subseteq F+w$ inclusion-minimal subject to exceeding at
least one of the thresholds $(u_S,m_T,m_R,v_H(h))$. Such a set exists
because $S$ strictly prefers $F+w$ to $F$. The witness may be chosen
among $S,T,R$: $H$ cannot witness a proper subset, and if $Z=F+w$,
then $S$ witnesses it too. Use the following disjoint assignments.

| Witness of $Z$ | $S$ | $T$ | $R$ | $H$ |
|---|---|---|---|---|
| $S$ | $Z$ | $h$ | $r$ | $z+p$ |
| $T$ | $h$ | $Z$ | $r$ | $z+p$ |
| $R$ | $h$ | $x+r$ | $Z$ | $z+p$ |

Every holder attains its threshold. All deletions from $Z$ are
affordable by minimality, and every other target has size at most two.
If $S$ stays below its cap in the first row, it still strictly exceeds
its old utility, which affords each non-$h$ singleton. The first row
therefore increases (6), while the other rows have four capped holders
and complete by Corollary 5. $\square$

## Proposition CT3: complementary triples and the sole remaining crossing

Write $F=\{a,b,c\}$ and take the selected offer
$C=\{a,b,p\}$ witnessed by $T$. Put $E=\{x,r,c\}$. In a surviving
state, the following statements hold.

1. Every pair contained in $F+r$ is affordable to $S$ at $u_S$ and
   lies strictly below $m_T$ for $T$.
2. After interchanging $a,b$ if needed, $v_R(a+r)>u_R$.
3. $v_S(C)\ge\max_{v\in V}v_S(v)$.
4. Both $C,E$ are worth more than $u_T$ to $T$, and all their
   deletions are affordable to $T$ at $u_T$.
5. $H$ accepts every deletion from both triples at $h$. Agent $R$
   accepts every deletion from $C$, as well as $x+r$ and $x+c$ from
   $E$.

Consequently this branch is complete whenever $v_R(c+r)\le u_R$.

**Proof.** For a pair $P\subseteq F+r$ that exceeds $u_S$ for $S$,
use $S:P,T:h,H:x+p,R:V$. The sole deficient agent strictly improves
and the other three remain capped. If a pair $P\subseteq F+r$
attains $T$'s cap, use $T:P,S:h,H:x+p,R:V$ instead. All targets in
both constructions have size at most two, so their singleton deletions
are affordable at the indicated old utility or caps. The former
increases (6); the latter gives four capped holders. This proves 1.

Consider the partial allocation

$$
S:h,\qquad T:a+b+r,\qquad H:x+p,\qquad R:V.
$$

All four holders attain their caps, since $T$ witnesses $a+b+p$
and $v_T(r)\ge v_T(p)$. Its only possible deletion failure is an
objection by $R$ to $a+b+r$: $S$ accepts its pairs by 1, and $H$
accepts every deletion of $F+r$ by Lemma 20. The old source pair
$a+b$ is unenvied by $R$. Thus, unless Corollary 5 already completes
the allocation, $R$ strictly envies $a+r$ or $b+r$. This proves 2.

If some $v\in V$ had $v_S(v)>v_S(C)$, assign

$$
S:v+c,\qquad T:h,\qquad H:x+p,\qquad R:a+r.
$$

These packets are disjoint, the last three holders are capped, and
$S$ strictly improves because
$v_S(v+c)>v_S(C+c)=u_S+v_S(p)>u_S$. All targets have at most two
goods and the same individual-good checks apply. This increases (6),
proving 3.

Agent $T$ values $C$ above $u_T$ by its witness inequality and $E$
above $u_T$ by positivity. Comparing
$v_T(F)<m_T\le u_T<v_T(C)$ shows $v_T(c)<v_T(p)$.
Both old pair goods $x,r$ are worth at least $p$ to $T$.
Thus the mixed deletions $x+c,r+c$ of $E$ are cheaper than the old
pair $x+r$. The third deletion is that old pair itself. Every deletion
from the minimal offer $C$ was affordable at $u_T$. This proves 4.

For $H$, the deletion $x+r$ was an unenvied source pair. The deletion
$r+c$ is cheaper than $p+c$, which is unenvied by Lemma 20. If
$v_H(x+c)>v_H(h)$, use $S:h,H:x+c,T:C,R:V$. All four holders are
capped; every observer of the minimal triple $C$ meets its old
utility, and every other target is a pair or singleton. Thus this
construction completes by Corollary 5, so $x+c$ is affordable in a
survivor as well. Agent $H$ also accepts $C$ by its minimality.

Agent $R$ accepts $C$ by minimality and the old source $x+r$ by
absence of envy. By Lemma 22, $v_R(F)<m_R\le u_R$. Combined with
$v_R(x+r)\le u_R$ and $v_R(a+r)>u_R$, this gives

$$
v_R(x+c)=v_R(F)+v_R(x+r)-v_R(a+r)-v_R(b)<u_R.
$$

This proves 5.

Finally, if $R$ also accepts $c+r$, keep $h,V$ with $H,R$, let $S$
choose its preferred packet from $C,E$, and give the other to $T$.
Agents $H,R$ accept all deletions from both triples by 5. Agent $T$
accepts the rival triple by 4 and every singleton deletion of $V$ at
its improved old utility. Agent $S$ accepts the rival triple by
preference, while its chosen value is at least $v_S(C)$, which bounds
each singleton deletion of $V$ by 3. The singleton $h$ has only an
empty deletion. These four packets partition all nine goods and are
complete EFX. $\square$

## The crossing resolved by the completion

CT1 excludes a favourite in (V), leaving (h) or (r) at (R).
CT3 closes the complementary triples unless both
(v_R(a+r)>u_R) and (v_R(c+r)>u_R). These are the input conditions
for [CT4–CT6](case-seven-triple-completion.md) and
[CT7](case-seven-final-offer.md). Those arguments close every remaining
favourite and offer-witness alternative. Corollary CT8 records the
complete Case 7 coverage; the formerly open (c+r) deletion is resolved.
