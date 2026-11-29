# Further completion steps for the deficient-triple branch of Case 7

Use the notation and hypotheses of
[CT1--CT3](case-seven-triple-source.md). Thus

$$
B_S=F=\{a,b,c\},\quad B_T=\{x,r\},\quad B_R=V=\{z,w\},
\quad B_H=\{h\},
$$

$S$ is the only deficient agent, $T,H$ have favourite $h$, and
$C=\{a,b,p\}$ is witnessed by $T$, while $Q=\{x,p\}$ is witnessed
by $H$. After relabelling $a,b$, CT3 gives $v_R(a+r)>u_R$.

## Proposition CT4: excluding an offer to the deficient source

No offer from the pair source $R$ is witnessed by $S$ in a surviving
state.

**Proof.** Every good $e\in F$ is worth at least $p$ to $S$. Indeed,
Lemma 20 shows that every pair $f+p$, $f\in F$, is unenvied at the old
utilities. Therefore every deletion of $(F-e)+p$ is affordable at
the old utilities: it is either a pair from the old source $F$ or
one of those unenvied pairs. If $v_S(e)<v_S(p)$, assigning this safe
triple to $S$ and leaving all other bundles in place would be a strict
Pareto improvement. Hence $v_S(e)\ge v_S(p)$ for each $e\in F$.

If $S$ witnesses $z+p$ from $V$, assign

$$
S:z+c,\qquad T:h,\qquad H:x+p,\qquad R:a+r.
$$

These are disjoint packets. Agent $S$ strictly improves, since
$v_S(z+c)\ge v_S(z+p)>u_S$. The other holders retain their caps:
$T$ receives its favourite, $H$ its witnessed offer, and $R$ the
improving pair supplied by CT3. Every target has size at most two,
and each non-$h$ singleton is affordable to $S$ at its old utility
and to the other agents at their caps. Thus the assignment is partial
EFX and increases (6). This excludes the claimed witness. $\square$

## Theorem CT5: the other capped source cannot favour the lower good

If $R$ has favourite $r$, the deficient-triple two-source branch
has a completion or an increase of (6).

**Proof.** The terminal pair source $R$ has an offer $z+p$ from
$V=\{z,w\}$. It cannot witness the offer itself, and CT4 excludes
$S$ as a witness. If $H$ witnesses the offer, CT2 applies. It remains
that $T$ witnesses $z+p$.

Choose $Z\subseteq F+w$ inclusion-minimal subject to exceeding
at least one of the four thresholds

$$
(b_S,b_T,b_R,b_H)=(u_S,m_T,m_R,v_H(h)).
$$

Such a set exists because positivity gives $v_S(F+w)>u_S$.
Every proper subset of $Z$ is affordable to every agent at its
threshold. For each possible witness of $Z$, use the corresponding
row of the following table.

| Witness of $Z$ | $S$ | $T$ | $R$ | $H$ |
|---|---|---|---|---|
| $S$ | $Z$ | $z+p$ | $r$ | $h$ |
| $H$ | $h$ | $z+p$ | $r$ | $Z$ |
| $T$ | $h$ | $Z$ | $r$ | $x+p$ |
| $R$ | $h$ | $z+r$ | $Z$ | $x+p$ |

The packets in each row are disjoint, since $Z\subseteq F+w$.
Every holder attains its threshold. In the last row,

$$
v_T(z+r)\ge v_T(z+p)>u_T\ge m_T,
$$

using the safe self-swap bound $v_T(r)\ge v_T(p)$. In the other
rows the stated caps follow directly from the favourite and witness
inequalities.

Every deletion from $Z$ is affordable by its threshold minimality.
Every other target has size at most two. If $S$ stays deficient in
the first row, its strict improvement from $u_S$ still affords all
non-$h$ singleton deletions; all other holders afford them at their
caps. Therefore the first row increases (6), and each other row
has four capped holders in partial EFX and completes by Corollary 5.
This exhausts all witnesses of $Z$ and proves the theorem. $\square$

## Theorem CT6: an offer from the other pair to the first capped source

Suppose $R$ has favourite $h$ and the branch has not already been
closed by CT3. If $T$ witnesses an offer $z+p$ from $V=\{z,w\}$,
this branch closes.

**Proof.** We use both crossings

$$
v_R(a+r)>u_R,\qquad v_R(c+r)>u_R.                 \tag{CT6.1}
$$

First $v_H(w)<v_H(p)$. Otherwise $H$ reaches its cap on $x+w$,
and the allocation

$$
S:h,\qquad T:z+p,\qquad R:a+r,\qquad H:x+w
$$

gives four disjoint capped packets with targets of size at most two.
Thus it completes by Corollary 5. With the strict inequality
$v_H(w)<v_H(p)$, every proper subset of $F+w$ is affordable to $H$
at $h$: the deletion $F$ was unenvied, and a deletion $(F-e)+w$ is
cheaper than the corresponding $(F-e)+p$, which is affordable by
Lemma 20.

Choose $Z\subseteq F+w$ inclusion-minimal subject to exceeding
at least one of $(u_S,m_T,m_R,v_H(h))$. It exists by positivity.
Its witness may be chosen among $S,T,R$: $H$ cannot witness a proper
subset of $F+w$, and if $Z=F+w$, then $S$ witnesses it too.

If $S$ witnesses $Z$, assign

$$
S:Z,\qquad T:z+r,\qquad R:h,\qquad H:x+p.
$$

Agent $S$ strictly improves, and every other holder is capped.
Here $v_T(z+r)\ge v_T(z+p)>u_T$ uses $v_T(r)\ge v_T(p)$.
Every deletion from $Z$ is affordable at the thresholds; every
other target is a pair or singleton. This increases (6).
If $R$ witnesses $Z$, use instead

$$
S:h,\qquad T:z+r,\qquad R:Z,\qquad H:x+p.
$$

All four are capped, with the same deletion checks, so Corollary 5
completes this allocation.

It remains that $T$ witnesses $Z$. If $v_R(z+r)\ge m_R$, use
$S:h,T:Z,R:z+r,H:x+p$. This again gives four capped holders;
threshold minimality checks $Z$, and the other targets are pairs
or singletons. Hence assume

$$
v_R(z+r)<m_R.                                  \tag{CT6.2}
$$

If $a\notin Z$, use $S:h,T:Z,R:a+r,H:x+p$; if $c\notin Z$,
use $R:c+r$ instead. These are disjoint four-cap allocations by
(CT6.1), with the same threshold checks. Therefore $Z$ contains
both $a,c$. It must also contain $w$, since $v_T(F)<m_T$.
It is proper in $F+w$, because the full set has already been
handled by choosing witness $S$. Consequently

$$
Z=\{a,c,w\},\qquad v_T(a+c+w)>m_T.             \tag{CT6.3}
$$

The two strict inequalities in (CT6.1) and $v_R(F)<m_R\le u_R$
give

$$
2v_R(r)>2u_R-v_R(a+c)>u_R.
$$

Moreover (CT6.2) and $m_R\le u_R=v_R(z+w)$ give
$v_R(r)<v_R(w)$. Since $v_R(w)>v_R(r)>u_R/2$, we also have
$v_R(z)=u_R-v_R(w)<v_R(r)$. Thus

$$
v_R(w+r)>u_R,\qquad
v_R(z)<\min\{v_R(a),v_R(c)\}.                  \tag{CT6.4}
$$

The latter inequalities compare (CT6.2) with (CT6.1).

For $T$, its witnessed $z+p$ gives
$v_T(z+p)>u_T=v_T(x+r)\ge2v_T(p)$, so $v_T(z)>v_T(p)$.
Also $v_T(z+w)<m_T\le u_T<v_T(z+p)$ gives
$v_T(w)<v_T(p)$. Therefore (CT6.3) implies

$$
v_T(a+c+z)>v_T(a+c+w)>m_T.                     \tag{CT6.5}
$$

If $v_H(z)\ge v_H(p)$, use

$$
S:h,\qquad T:a+b+p,\qquad R:w+r,\qquad H:x+z.
$$

All four are capped. Every observer of the minimal triple $a+b+p$
meets its old utility: $S$ receives its favourite, $R$ strictly
improves by (CT6.4), and $H$ receives at least its witnessed $x+p$.
The other targets are pairs or singletons. Thus this allocation
completes by Corollary 5. We may consequently assume
$v_H(z)<v_H(p)$.

Consider finally

$$
S:h,\qquad T:a+c+z,\qquad R:w+r,\qquad H:x+p.  \tag{CT6.6}
$$

All holders are capped by (CT6.4)--(CT6.5). Agent $R$ accepts
every deletion of $a+c+z$ even at $m_R$: the pair $a+c$ is below
$v_R(F)<m_R$, and replacing either $a$ or $c$ by $z$ makes it
smaller by (CT6.4). Agent $H$ accepts $a+c$ as an old source
subset, and accepts $a+z,c+z$ because they are cheaper than the
unenvied pairs $a+p,c+p$.

Agent $S$ at $h$ accepts $a+c$ at its old utility. If it objects
to either $a+z$ or $c+z$, give that offending pair to $S$, give
$h$ to $T$, and retain $w+r,x+p$ with $R,H$. This is a four-cap
allocation with pair or singleton targets. Otherwise $S$ accepts
every deletion of the triple in (CT6.6) as well. Every other target
in (CT6.6) has at most two goods, so (CT6.6) is partial EFX with
four capped holders and completes by Corollary 5. $\square$

## Completion of the final offer alternative

CT1 and CT5 leave only the common favourite (h) at (R). CT4
excludes (S) as a witness of an offer from (R), and CT6 handles
(T). The terminal pair source must have an offer, so only a witness
(H) remained. [Theorem CT7](case-seven-final-offer.md) closes exactly
that alternative, including both crossing inequalities from CT3.
Corollary CT8 assembles exhaustive Case 7 coverage. There is no
unfilled obligation after that theorem.
