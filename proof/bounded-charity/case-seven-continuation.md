# Further hand arguments for Case 7

This file continues the one-edge analysis in [the hand proof](proof.md). It uses
only that track's bounded-charity reduction and its existing lemmas. Its local residual conditions are completed by [Theorem 29](case-seven-pair-source.md) and [CT1–CT8](case-seven-final-offer.md). No computational observation is a proof premise.

All profiles here are positive with distinct singleton values in each row,
as permitted by the closed-set reduction. Let the sole envy edge be
$S\to H$, with $H$ holding $h$. Then $S$ is the unique deficient agent,
$h$ is the favourite of $S,H$, and the two other sources are capped.
We maximize the ordered potential (6).

## A deficient triple and two capped pair sources

Write $B_S=F$ for the triple, $B_T=\{x,r\}$ and $B_R=V$ for the two pairs.
Suppose that $T$ witnesses an offer $U+p$ from $F$ and $H$ witnesses
$Q=\{x,p\}$ from $B_T$. In a surviving case $|U|=2$; the one-good upper
part would make the mixed set at the trivial junction a safe pair in
Lemma 6.

**Lemma 20 (a common acceptable pair).** Under these hypotheses, if
$v_T(V)\ge m_T$, there is a complete EFX allocation or an increase of (6).

**Proof.** Both capped sources $T,R$ can receive the pair $V$ at their
caps. Put $E=F\cup\{r\}$, disjoint from $h,Q,V$, and use thresholds
$(u_S,m_T,m_R,m_H)$. Here $m_H=v_H(h)$. A subset is called threshold-minimal
when it is inclusion-minimal among those exceeding at least one threshold.
Every proper subset is affordable at all four thresholds.

First, no good of $E$ can be a favourite of either $T$ or $R$: otherwise
give that singleton to its acceptor, $V$ to the other capped source, $Q$
to $H$ and $h$ to $S$. All targets have size at most two, and all four
holders attain their caps. More generally, if a threshold-minimal subset
of $E$ is witnessed by $T$ or $R$, the same assignment using this subset
in place of the singleton is EFX: minimality supplies its deletion tests,
and all other targets have affordable singleton deletions. It gives four
capped holders.

If $Q$ reaches the cap of either capped source, give it to that source,
give $V$ to the other, and let $H$ keep $h$. Choose a threshold-minimal
$Z\subseteq E$, which exists because $v_S(E)>u_S$. A witness $S$ can take
$Z$ while the fixed holders keep their packets. A witness $H$ can take
$Z$ while $S$ takes $h$. A source witness was already handled. These
assignments all increase (6). The same reasoning applies if either capped
source has favourite $h$: give it $h$, give $Q$ to $H$, and give $V$ to the
other source. A witness $S$ can take $Z$; a source witness is already
handled. A witness $H$ would require a different assignment, so for this
last alternative we use the deletion bound in the next paragraph.

Every deletion from $F+r$ is affordable to $H$ at $h$. To see this,
first every pair $z+p$, $z\in F$, is unenvied at the old utilities.
If such a pair were envied, it would be a minimal offer from $S$.
Follow source witnesses until reaching $H$ (a direct cycle is already
excluded). With this one-good upper part at the triple source, every
trivial junction is a safe pair; the only potentially large junction is
at $S$, whose path to $H$ is positive. Lemma 6 would improve the allocation.
Consequently every triple $(F-z)+p$ has safe deletions. If $H$ envied one,
its globally minimal envied subset would be either that triple itself or
one of its proper subsets. The proper subsets are unenvied, and $H$ is
reachable from $S$, so this too is impossible. Thus
$v_H((F-z)+p)\le v_H(h)$ for all $z\in F$. Also $v_H(r)<v_H(p)$ because $H$
witnesses $x+p$ while the old source $x+r$ is unenvied. These bounds,
together with $v_H(F)\le v_H(h)$, prove the claimed deletion bounds. Therefore
$H$ can only witness a threshold-minimal subset of $E$ if it is the full
$E$; in that event $S$ witnesses $E$ as well and may be chosen instead.
This completes the favourite-$h$ alternative.

We may now assume that neither capped source attains its cap on $Q$ or
has favourite $h$. All favourite goods of both $T,R$ therefore lie in
$V$. If their favourites are distinct, give them the distinct singleton
favourites, give $Q$ to $H$ and give $h$ to $S$. This gives four capped
holders. Otherwise their common unique favourite is $v\in V$, with mate
$w$.

Temporarily give $R$ the singleton $v$, keep $T$ on its old pair $x+r$,
keep $S$ on $F$, and keep $H$ on $h$. The only potentially new failure is
$R$'s comparison with a deletion of $F$. If it fails, give $R$ that
offending pair, $T$ the singleton $v$, $H$ the pair $Q$ and $S$ the singleton
$h$. This gives four capped holders with only pair and singleton targets.
Otherwise the temporary allocation is EFX and $w$ is free.

Choose $Z\subseteq F+w$ inclusion-minimal subject to exceeding one of
$(u_S,m_T,m_R,m_H)$. Such a subset exists by positivity. If $S$ witnesses,
give it $Z$ and retain the temporary packets of $T,R,H$. If $H$ witnesses,
give $H$ the set $Z$, give $S$ the singleton $h$ and retain $T,R$'s packets.
Both choices increase (6). If $T$ or $R$ witnesses, give it $Z$, give the
other capped source the singleton $v$, give $Q$ to $H$ and give $h$ to $S$.
The sets are disjoint and all four agents attain their caps. In every
assignment minimality proves all deletions from $Z$; the other targets
are singletons or pairs. This proves the lemma. $\square$

**Lemma 21 (the trivial pair source has favourite $h$).** In a surviving
instance of this two-source cycle, the capped pair source $T$ has $h$ as
its unique favourite, and $v_T(V),v_T(F)<m_T$.

**Proof.** If $F$ attains $T$'s cap, give $F$ to $T$, $h$ to $S$,
$Q$ to $H$, and $V$ to $R$. Every observer of the old triple $F$ meets its
old utility, so all its deletions pass. The other targets are a pair and
a singleton, whose deletions are affordable at the caps. All four holders
are capped, and Corollary 5 completes the allocation. Thus $v_T(F)<m_T$.
Lemma 20 deals with the weak reverse inequality for $V$.
If $T$ has a favourite outside $V\cup Q\cup\{h\}$, give it that singleton,
use $Q$ for $H$, $h$ for $S$ and $V$ for $R$. These four packets are
disjoint and all reach their holders' caps. Thus favourites can only be
in $Q\cup\{h\}$ after excluding $V$.

Each of $x,r$ is worth at least $p$ to $T$, by the safe one-good swap
with the pool. If $x$ were a favourite, then $U$ must be below $m_T=x$:
otherwise $T:U,H:Q,S:h,R:V$ is a four-cap allocation with pair targets.
But $v_T(U+p)<v_T(x+r)=u_T$, contradicting that $T$ witnesses $U+p$.
The good $p$ cannot be the unique favourite since $x,r$ are each at least
as valuable. Hence only $h$ remains. $\square$

**Lemma 22 (the other pair source cannot take the deficient triple).** In
the surviving branch of Lemma 21, if $v_R(F)\ge m_R$, there is a complete
EFX allocation or an increase of (6).

**Proof.** We know that $T$ has favourite $h$. Every pair in $F$ lies
strictly below $m_T$ for $T$: otherwise use that pair for $T$, $Q$ for $H$,
$h$ for $S$, and $V$ for $R$. Those four packets are disjoint and have
only pair or singleton targets. Thus $T$ at $h$ accepts every deletion
from $F$.

Try the complete allocation

$$
S:F,\qquad R:V+r,\qquad T:\{h\},\qquad H:Q=\{x,p\}.
$$

All deletions from $F$ pass: $R$ improves, $H$ improves, and $T$ has the
bound just proved. The pair $Q$ has affordable singleton deletions at
$S$'s old utility and all three caps. Only the new triple $V+r$ requires
work. Its deletion $V$ is affordable to $S$ and $H$ at their old utilities;
it is also affordable to $T$ at $h$ since Lemma 21 gives $v_T(V)<m_T$.

If $S$ objects, its offending deletion is $v+r$ for some $v\in V$.
Give this pair to $S$, give $F$ to $R$, keep $h$ with $T$ and keep $Q$
with $H$. Agent $S$ strictly improves, all others retain their caps,
and every observer of $F$ accepts its deletions: $S$ and $H$ meet their
old utilities, and $T$'s check was just proved. All remaining targets
have at most two goods. This increases (6).

If $T$ objects, give its offending pair $v+r$ to $T$, give $F$ to $R$,
$h$ to $S$ and $Q$ to $H$. All four agents reach their caps and the same
deletions of $F$ pass, including those checked by $T$ at a utility above
$m_T$.

If $H$ objects, then $v_H(v+r)>v_H(x+p)$. Since $v_H(r)<v_H(p)$, it
follows that $v_H(v)>v_H(x)$ and hence $v_H(v+p)>v_H(x+p)>v_H(h)$.
Give $v+p$ to $H$, the old pair $x+r$ to $T$, the old triple $F$ to $R$
and $h$ to $S$. All four agents reach their caps. Each observer of $F$
meets its old utility, while every other target has at most two goods.
Thus every possible objection gives a completion or an increase of (6),
and if there is no objection the displayed complete allocation is EFX.
$\square$

**Lemma 23 (an affordable enlargement for the other pair holder).** In
the surviving branch of Lemma 21, if $d_R(F+r)\le u_R$, there is a
completion or an increase of (6).

**Proof.** Give the four agents thresholds

$$
(t_S,t_T,t_R,t_H)=(u_S,m_T,u_R,v_H(h)).
$$

Inside $F+r$ choose an inclusion-minimal set $Z$ that strictly exceeds
one of these thresholds. It exists because $S$ strictly prefers the
whole enlargement to $F$. Agent $R$ cannot witness a proper subset of $F+r$ by hypothesis.
Agent $H$ cannot witness a proper subset of $F+r$, by the deletion bounds
proved in Lemma 20. If $Z=F+r$, it also has $S$ as a witness, so choose
$S$. Thus one may choose $S$ or $T$ as witness.

For a witness $S$, give $Z$ to $S$, $h$ to $T$, keep $V$ with $R$, and
give $Q$ to $H$. Agent $S$ strictly improves and the other three agents
remain at their caps. For a witness $T$, give $Z$ to $T$, $h$ to $S$,
$V$ to $R$ and $Q$ to $H$. All four agents reach their caps. In either
assignment every holder attains its threshold. All proper subsets of
$Z$ are affordable at the thresholds by minimality. The other nonsingleton
targets are pairs, whose singleton deletions are affordable to $S$ at
$u_S$ and to the other agents at their caps. This proves the lemma.
$\square$

It follows that the other capped pair source $R$ cannot have $x$ as a
favourite in a surviving profile. By Lemma 22, $v_R(F)<m_R=v_R(x)$;
since the old source $x+r$ was unenvied by $R$,

$$
v_R(F+r)<v_R(x+r)\le u_R,
$$

and Lemma 23 applies. Also $p$ cannot be its unique favourite, because
both old goods of $V$ are worth at least $p$ to $R$. Combining this with
$v_R(F)<m_R$, a surviving $R$ has its unique favourite in
$V\cup\{h,r\}$ and satisfies $d_R(F+r)>u_R$.

### The residual branch completed by CT1–CT8

Lemmas 20–23 reduce this two-source cycle with a deficient triple to a
capped pair source sharing favourite $h$ with $S,H$, with $V$ below its
cap and the old deficient triple $F$ below the caps of both pair
sources $T,R$. Moreover $R$ favours a good in $V\cup\{h,r\}$ and
strongly envies $F+r$ at its old utility. The deficient-triple branch is completed by [CT1–CT8](case-seven-final-offer.md), and the deficient-pair branch by [Theorem 29](case-seven-pair-source.md).
Three-source cycles are closed by Theorem 25 below.

## Shortest three-source cycles

Here is a common restriction on **all** hard three-source cycles. It does
not by itself close the remaining common-favourite branch.

Choose a source-witness cycle with as few sources as possible. Suppose
it has three sources. Since the only positive envy path is $S\to H$,
name the other sources $A,B$ so the offers have witnesses

$$
C_S\longrightarrow A,\qquad C_A\longrightarrow B,\qquad
C_B\longrightarrow H.
$$

An arrow in this display records an offer and its witness, not an old
envy edge. There are no direct source cycles and no cycle with two
sources among these available offers and witnesses. The latter follows
from the choice of a shortest cycle; any newly identified two-source
cycle reduces this discussion to the previously recorded two-source
branches.

**Lemma 24 (the recipient of the mixed triple).** If Lemma 6 does not
already improve this shortest three-source cycle, the agent receiving
the mixed triple in the usual rotation must have $h$ as its unique
favourite good.

**Proof.** The difficult possibilities have the following forms. The
letters in the table are distinct physical goods, and $p,h$ are the
pool and singleton goods. The last column gives the pair $P$ to its
holder $C$, the triple $W$ to its holder $J$, and the offer $Q$ to $H$.
The deficient source takes $h$.

| Triple position and split | Old bundles in source order $S,A,B$ | Offers' upper parts | New packets |
|---|---|---|---|
| $S$, upper size two | $\{a,b,c\},\{x,r\},\{z,s\}$ | $\{a,b\},x,z$ | $C=B:P=x+s$; $J=A:W=a+b+r$; $Q=z+p$ |
| $A$, upper size one | $\{y,r\},\{x,f,g\},\{z,s\}$ | $y,x,z$ | $C=B:P=x+s$; $J=A:W=y+f+g$; $Q=z+p$ |
| $A$, upper size two | $\{y,r\},\{a,b,c\},\{x,s\}$ | $y,\{a,b\},x$ | $C=A:P=y+c$; $J=B:W=a+b+s$; $Q=x+p$ |
| $B$, upper size one | $\{y,r\},\{z,s\},\{x,f,g\}$ | $y,z,x$ | $C=A:P=y+s$; $J=B:W=z+f+g$; $Q=x+p$ |

The omitted splits have their sole large junction at the positive path
and are covered by Lemma 6. In each displayed row the standard assignment
is $S:h,H:Q,C:P,J:W$, with one good unused. Each holder reaches its cap;
$H,C,J$ strictly improve over their old utilities. Only a deletion from
$W$ can fail. Every such failure is a pair $K\subset W$, valued above
the new utility of one of $S,H,C$.

If any singleton of $W$ or the unused good is a favourite of $J$, give
that singleton to $J$ and keep $h,Q,P$ for $S,H,C$. This is a four-cap
allocation with at most two goods per target. Let $U$ be the incoming
upper part in $W=U+L_J$. If $U$ reaches $J$'s cap, the same construction
using $U$ also works; $|U|\le2$. Thus $v_J(U)<m_J$ in a surviving case.
The old upper part of $J$ is a single good $x$ in every displayed row.
It cannot be a favourite: otherwise

$$
v_J(U+p)<v_J(x)+v_J(L_J)=u_J,
$$

using $v_J(U)<m_J=v_J(x)$ and $v_J(L_J)\ge v_J(p)$, contradicting the
incoming witness inequality. A pair holder $J$ cannot have unique
favourite $p$, since each old pair good is worth at least $p$ to it.

Suppose first that $J=A$, in either of the first two rows. Its only
remaining favourite locations are $h,z,s$, and also $p$ when $J$ holds
the triple. A favourite $z$ gives
$v_J(z+p)>v_J(U+p)>u_J$, so $J$ also witnesses $C_B=z+p$. Together with
$B$ witnessing $C_J=x+p$ this is a direct two-source cycle, already
excluded. If $s$ is a favourite, inspect any offending pair $K$ of $W$.
If its witness is $S$ or $H$, give it to that witness and give $h$ to the
other of $S,H$. Give $s$ to $J$ and give $x+z$ to $B$. This last pair
strictly improves $B$, since $B$ witnesses $x+p$ and its old good $z$ is
worth at least $p$ to it. If the witness is $B$, give $K$ to $B$, $s$ to
$J$, $h$ to $S$, and $Q=z+p$ to $H$. Every packet is disjoint and all four
holders reach their caps. If there was no offending pair, the standard
assignment was already a four-cap partial EFX allocation. Thus the
favourite $s$ is excluded.

Suppose instead that $J=B$, in either of the last two rows. Its remaining
favourite locations are $h,y,d$, and possibly $p$ when it holds the
triple; here $d=c$ in the third row and $d=s$ in the fourth. A favourite
$y$ makes $J$ witness $C_S=y+p$, because $v_J(y)>v_J(U)$. With $C_J$
witnessed by $H$, this is a cycle on $S,J$ using $S\to H$, shorter than
the chosen one. If $d$ is a favourite, handle an offending pair $K$ of
$W$ as follows. For a witness $S$ or $H$, give it $K$ and give $h$ to the
other, give $d$ to $J$, and give $y+p$ to $A$. The latter is $A$'s
witnessed offer. For a witness $A$, give $K$ to $A$, $d$ to $J$, $h$ to
$S$, and $Q=x+p$ to $H$. Again all four holders are capped and all targets
have at most two goods. This excludes $d$.

Only the favourite $p$ for a triple holder remains to be addressed.
There are two positions, treated next.

### The middle triple has favourite $p$

Use the second row of the table. Thus $J=A$ holds $F=\{x,f,g\}$,
$S$ holds $Y=\{y,r\}$, $B$ holds $\{z,s\}$, and the offers $y+p,x+p,z+p$
are witnessed by $J,B,H$ respectively. The pair $P=x+s$ strictly
improves $B$ and reaches its cap. Because a cycle with two sources would
be shorter, $H$ cannot witness $x+p$, so $v_H(x+p)\le v_H(h)$.
Moreover $v_H(s)<v_H(p)$ because $H$ witnesses $z+p$ while $z+s$ was
unenvied.

Each of $f,g$ is worth less than $p$ to $H$ in a surviving case.
Otherwise give $z+f$ (or $z+g$) to $H$, give $y+p$ to $J$, keep $P$ with
$B$, and give $h$ to $S$. All four are capped with pair targets. Order
$f,g$ so $v_B(f)\le v_B(g)$.

Temporarily use $J:p,H:h,B:P$ and try $Y+f$ for $S$. Every deletion of
$Y+f$ is affordable to $H$: $Y$ was unenvied, and its mixed pairs cost
less than the corresponding $y+p,r+p$, which are affordable by
reachability from $S$. Every deletion is also affordable to $J$ at its
cap $p$. Otherwise give an offending pair to $J$, and use $h,Q,P$ for
$S,H,B$; these four packets are disjoint and capped. If $B$ accepts the
triple too, $S$ improves from below its cap.

Otherwise $B$ values a pair $e+f$, $e\in Y$, above $P$. Now use $Y+f$
for $S$ and $P+g$ for $B$, keeping $J:p,H:h$. Agent $B$ accepts $Y+f$:
each $Y$-good individually was affordable at its old utility, and
$v_B(g)\ge v_B(f)$. A deletion objection by $S$ to $P+g$ gives it an
improving pair, disjoint from $B$'s improving pair $e+f$; keep $p,h$ with
$J,H$. This increases (6). An objection by $J$ gives it the offending
pair, while $B$ takes $e+f$, $S$ takes $h$ and $H$ takes $Q=z+p$. These
are four disjoint capped packets.

For $H$, the deletion $P=x+s$ and the deletion $x+g$ are bounded by
$x+p$, hence by $h$. Its only possible objection is $s+g$. If that pair
beats $h$, give it to $H$, give $x+z$ to $B$, give $p$ to $J$ and $h$ to
$S$. The pair $x+z$ reaches $B$'s cap since $z$ is at least $p$ to $B$.
This again gives four capped holders. If no objection occurs, $S$ has
strictly improved in partial EFX while every other agent remains capped.
All alternatives close the favourite-$p$ branch.

### The last triple has favourite $p$

Use the fourth row. The offers $y+p,z+p,x+p$ are witnessed by $A,J,H$,
respectively, with $S$ on $Y=\{y,r\}$, $A$ on $V=\{z,s\}$ and $J$ on
$F=\{x,f,g\}$. Neither $z+p$ nor $s+p$ can be witnessed by $H$: together
with $A$ witnessing $y+p$ this would be a two-pair cycle handled by
Lemma 1. Thus both pairs are affordable to $H$ at $h$. Also
$v_H(f+g)<v_H(p)$, since $H$ witnesses $x+p$ and the old source $F$ was
unenvied.

Order $f,g$ so $v_A(f)\le v_A(g)$. Temporarily use $J:p,H:h,A:V$ and
try $Y+f$ for $S$. Agent $H$ accepts its deletions by reachability from
$S$ and $v_H(f)<v_H(p)$. Agent $J$ at its cap accepts them as well;
otherwise its offending pair, together with $S:h,H:x+p,A:V$, gives four
capped holders. If $A$ accepts, $S$ has improved.

Otherwise $A$ has an offending pair $e+f$ with $e\in Y$. Use $Y+f$ for
$S$ and $V+g$ for $A$. Agent $A$ accepts the former because $g$ is at
least $f$ to it. An objection by $S$ to $V+g$ gives it an improving pair
and $A$ the disjoint improving pair $e+f$, retaining $J:p,H:h$. An
objection by $J$ gives it that offending pair, gives $e+f$ to $A$, and
uses $h,x+p$ for $S,H$. These moves improve (6) or give four capped
holders. Agent $H$ accepts every deletion of $V+g$: $V$ was unenvied and
$z+g,s+g$ are bounded by the already affordable $z+p,s+p$. If no objection
occurs, $S$ strictly improves in partial EFX. This closes the last
favourite-$p$ branch and proves the lemma. $\square$

### What Lemma 24 leaves open

The four rows in its table exhaust the difficult shortest three-source
cycles. For each of them the mixed-triple recipient must now share
favourite $h$ with $S,H$. Lemma 24 alone does not complete these common-favourite branches;
Theorem 25 below supplies their remaining hand arguments and closes all
four rows.

**Theorem 25 (three-source cycles in Case 7).** A shortest source-witness
cycle using all three sources in the single-edge Case 7 yields a complete
EFX allocation or an increase of (6). This covers all four hard rows in
the table of Lemma 24.

**Proof.** By Lemma 24, the recipient $J$ of the mixed triple $W$ has
favourite $h$. In the standard assignment $S:h,H:Q,C:P,J:W$, an objection
by $S$ to a deletion of $W$ would give it a pair worth more than $h$.
Give that pair to $S$, give $h$ to $J$, and retain $Q,P$ with $H,C$.
These are four disjoint capped packets of size at most two. We may
therefore assume throughout that $S$ at $h$ accepts every deletion of
$W$.

### First row: the deficient source holds the triple

Use $S:\{a,b,c\},J=A:\{x,r\},C=B:\{z,s\}$, with offers $a+b+p$,
$x+p$, $z+p$ witnessed by $J,C,H$. The standard packets are
$P=x+s$, $W=a+b+r$, $Q=z+p$.

Because $C$ witnesses $x+p$ but did not envy $x+r$, it values $r$ below
$p$. Each of $a+p,b+p,a+b$ is a proper subset of the minimal offer
$a+b+p$, and hence affordable to $C$ at $u_C$. Consequently all deletions
of $W$ are affordable to $C$ at its strictly higher value of $P$.

If $H$ values $r$ at least at $p$, the assignment

$$
S:h,\qquad H:z+r,\qquad C:x+s,\qquad J:a+b+p
$$

gives four capped holders. Every observer of the minimal triple
$a+b+p$ meets its old utility, so its deletions pass; all other targets
have at most two goods. Hence assume $v_H(r)<v_H(p)$. The same proper
subsets of $a+b+p$ then bound every deletion from $W$ for $H$ at its old
utility. Thus $S,H,C$ all accept $W$ in the standard assignment, which
is partial EFX with four capped holders. Corollary 5 completes it.

### Second row: the middle triple has a one-good upper part

Use $S:Y=\{y,r\},J=A:F=\{x,f,g\},C=B:V=\{z,s\}$, with offers
$y+p,x+p,z+p$ witnessed by $J,C,H$. The standard packets are
$P=x+s$, $W=y+f+g$, $Q=z+p$.

Agent $C$ values $f+g$ below $p$, since it witnesses $x+p$ and did not
envy $F$. It cannot witness $y+p$: that offer together with $z+p$
witnessed by $H$ would form a two-pair cycle on $S,C$, handled by Lemma 1.
Thus $y+p$ is affordable to $C$ at $u_C$. Both mixed deletions $y+f,y+g$
are cheaper than that pair, and the remaining deletion $f+g$ lies in the
old unenvied source $F$. This checks $C$.

If either $t\in\{f,g\}$ is worth at least $p$ to $H$, use

$$
S:h,\qquad H:z+t,\qquad C:x+s,\qquad J:y+p.
$$

These are four capped pair or singleton packets. Otherwise both $f,g$
are below $p$ for $H$. Reachability from $S$ gives
$v_H(y+p)\le v_H(h)$, and $f+g$ was affordable as a subset of the old
unenvied $F$. Hence $H$ accepts every deletion of $W$. The standard
assignment again gives four capped holders in partial EFX.

### Third row: the middle triple has a two-good upper part

Use $S:Y=\{y,r\},C=A:F=\{a,b,c\},J=B:X=\{x,s\}$, with offers
$y+p,a+b+p,x+p$ witnessed by $C,J,H$. The standard packets are
$P=y+c$, $W=a+b+s$, $Q=x+p$.

We may first assume that every pair $t+p$ with $t\in F$ is unenvied at
the old utilities. Such a pair, if envied, is a globally minimal offer
because its singleton deletions are individually affordable. Its witness
cannot be $C$ itself (self-promotion). A witness $S$ gives a direct cycle
on $S,C$, and a witness $H$ gives a shorter two-source cycle on $S,C$.
A witness $J$ gives the second row of this theorem, with the middle
triple now having the one-good upper part $t$; that row has just been
closed. These exhaust all witnesses. Consequently each triple
$(F-t)+p$ has affordable deletions at the old utilities. If $C$ envied
such a triple it could take it itself, a strict Pareto improvement.
Therefore every $t\in F$ satisfies $v_C(t)\ge v_C(p)$.

Agent $H$ values $s$ below $p$, since it witnesses $x+p$ and did not
envy $x+s$. Therefore it accepts all deletions of $W$: the unmixed pair
$a+b$ and the pairs $a+p,b+p$ are proper subsets of the minimal offer
$a+b+p$. Agent $S$ at $h$ also accepts these deletions by the opening
paragraph. If $C$ accepts as well, the standard assignment completes
by Corollary 5. Otherwise $C$ objects to $a+s$ or $b+s$; rename $a,b$
so that

$$
v_C(a+s)>v_C(y+c)>u_C.                         \tag{25.1}
$$

The unmixed deletion $a+b$ cannot be the objection because it lies in
$C$'s own old bundle. The source lower-part bound gives $v_C(c)\ge v_C(p)$,
and the witness inequality $v_C(y+p)>v_C(a+b+c)$ consequently gives
$v_C(y)>v_C(a+b)$. From (25.1) it follows that $v_C(s)>v_C(c)$, and
therefore $y+s$ strictly improves $C$ over its old bundle.

If $v_H(x+c)\ge v_H(h)$, use

$$
S:h,\qquad H:x+c,\qquad C:y+s,\qquad J:a+b+p.
$$

All four holders attain their caps. All three observers of the minimal
triple $a+b+p$ attain their old utilities, so it is a safe target in this
assignment. The other targets have at most two goods. Hence assume
$v_H(x+c)<v_H(h)$; comparison with its witnessed $x+p$ gives
$v_H(c)<v_H(p)$.

Now use the complete allocation

$$
S:Y+c,\qquad C:a+b+s,\qquad J:\{h\},\qquad H:x+p.       \tag{25.2}
$$

Agent $S$ strictly improves from its old utility, while $C$ strictly
improves by (25.1). The other two agents are capped. For $C$, comparing
its witnessed $y+p$ with the old unenvied $y+r$ gives $v_C(r)<v_C(p)$.
Together with $v_C(c)\ge v_C(p)$ and $v_C(y)>v_C(a+b)\ge 2v_C(p)$ this
shows that every deletion from $Y+c$ is worth at most $y+c$ to $C$.
The latter is strictly below $a+s$, and hence below its assigned triple.

Agent $H$ accepts $a+b+s$ by the previous paragraph. It accepts $Y+c$
because $Y$ was unenvied, $c$ is below $p$ for $H$, and both $y+p$ and
$r+p$ are affordable to $H$ by reachability from the pair source $S$.
All singleton deletions from $x+p$ are affordable to $S$ at its old
utility and to the other holders at their caps.

If $S$ objects to a deletion from $a+b+s$ in (25.2), give it that
improving pair, give $P=y+c$ to $C$, give $h$ to $J$ and keep $Q=x+p$
with $H$. Agent $S$ strictly improves over its old utility and all others
retain their caps; all targets have at most two goods. Thus this increases
(6), so assume $S$ accepts that triple.

Every pair in $W=a+b+s$ must be below $m_J$ for $J$. Otherwise give
that pair to $J$ and use $h,P,Q$ for $S,C,H$, obtaining four capped
holders with pair or singleton targets. Therefore $J$ at $h$ accepts
all deletions from $C$'s triple in (25.2). If $J$ objects to a deletion
$L$ from $Y+c$, give that pair to $J$, give $h$ to $S$, keep $a+b+s$
with $C$, and keep $x+p$ with $H$. All four holders are capped. Agent
$S$ at $h$ accepts $a+b+s$ by the opening standard-assignment test;
$H$ has already accepted it; and $J$'s new utility is above $m_J$, which
bounds every deletion of that triple. All other targets have at most
two goods. This is again a four-cap EFX allocation. With all possible
objections handled, (25.2) is complete EFX.

### Fourth row: the last source holds the triple

Use $S:Y=\{y,r\},C=A:V=\{z,s\},J=B:F=\{x,f,g\}$, with offers
$y+p,z+p,x+p$ witnessed by $C,J,H$. We know $J$ has favourite $h$.
Neither $z+p$ nor $s+p$ can be witnessed by $H$: together with $C$
witnessing $y+p$, either would yield a two-pair cycle on $S,C$.
Consequently both are affordable to $H$ at $h$. Also
$v_H(f+g)<v_H(p)$, because $H$ witnesses $x+p$ and did not envy $F$.

Order $f,g$ so $v_C(f)\le v_C(g)$. Temporarily use $J:h,H:x+p,C:V$ and
try $Y+f$ for $S$. Agent $H$ accepts its deletions by reachability from
$S$ and $v_H(f)<v_H(p)$. Agent $J$ accepts them at its cap as well;
otherwise give its offending pair to $J$, $h$ to $S$, $x+p$ to $H$ and
$V$ to $C$, obtaining four capped pair or singleton holders. If $C$
also accepts, $S$ has strictly improved while the others remain capped.

Otherwise $C$ has an offending pair $e+f$, $e\in Y$, worth more than
$V$. Give $Y+f$ to $S$ and $V+g$ to $C$, retaining $J:h,H:x+p$. Agent
$C$ accepts the first triple because $g$ is at least $f$ to it and each
$Y$-good was individually affordable at $u_C$. An objection by $S$ to
$V+g$ gives it an improving pair and $C$ the disjoint improving pair
$e+f$, keeping $h,x+p$ with $J,H$. An objection by $J$ gives it that
pair, gives $e+f$ to $C$, and uses $h,x+p$ for $S,H$. The former move
increases (6); the latter gives four capped holders. Agent $H$ accepts
all deletions of $V+g$ because $V$ was unenvied and $z+g,s+g$ are cheaper
than the affordable $z+p,s+p$. In the absence of these objections the
two-triple assignment is partial EFX and strictly improves $S$.

All four hard rows have now been covered, completing the theorem.
$\square$

The shortest-cycle analysis in the single-edge Case 7 therefore reduces
all remaining work to **two-source cycles**. Three-source cycles are
closed by Theorem 25; direct cycles and the other splits were already
closed by Lemma 6.
