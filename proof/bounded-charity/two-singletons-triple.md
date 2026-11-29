# Case 6 when the positive-path source has no pair offer

Use Proposition Q in [two-singletons.md](two-singletons.md) and TS1 in
[the continuation](two-singletons-continuation.md). Both source bundles
$F=B_D$ and $Y=B_J$ are triples. The singleton goods are $h,k$, held by
$H,K$. Agent $D$ reaches both singleton holders; every minimal offer
from $D$ has sole witness $J$, and every minimal offer from $J$ has sole
witness $H$. Every globally minimal envied subset of $U_D+L_J$ has sole
witness $D$.

## Theorem TS11

If no minimal offer from $D$ is a pair, Case 6 has a complete EFX
allocation or an increase of (6). Together with TS9, this reduces a
remaining Case 6 obstruction to sources that **both have pair offers**.

**Proof.** By TS9 it suffices to suppose that $J$ has a pair offer
$Q=x+p$ witnessed by $H$. All pairs $e+p$, $e\in F$, are unenvied:
an envied one would itself be a minimal pair offer. Thus every triple
$(F-c)+p$ has affordable deletions at all old utilities. Choose $c$ least
valuable in $F$ to $J$, and write $F=\{a,b,c\}$. The offer

$$
C=a+b+p
$$

beats $u_J$, since it maximizes $J$'s value among the three possible
two-upper-good offers and some such offer exists. It is a globally
minimal offer, witnessed only by $J$. Put $\delta=v_J(C)-u_J>0$.
TS1 gives $v_J(F)<\min\{u_J,m_J\}<v_J(C)$, so $v_J(c)<v_J(p)$.
The two complementary packets $C$ and $Y+c$ use all seven goods outside
the two singletons.

Every pair in $Y+c$ is unenvied by every agent. Old $Y$-pairs lie in
an unenvied source bundle. The pair $x+c$ is the inverse mixed packet
$U_J+L_D$, and a pair $c+t$ for $t\in L_J$ lies in the union of lower
parts. Both types are unenvied by Lemma 7. In particular every triple
contained in $Y+c$ has affordable deletions at all old utilities.

First suppose

$$
\delta\ge v_J(c)-\min_{t\in Y}v_J(t).
\tag{T11.1}
$$

Then $d_J(Y+c)\le v_J(C)$, whereas $d_J(C)\le u_J<v_J(Y+c)$.
Thus $J$ can hold either packet and accept every deletion from the other.
If $H,K$ accept all deletions of $Y+c$, let $D$ choose its preferred
packet from $C,Y+c$, give the other to $J$, and keep $h,k$ with their
old holders. This is complete EFX: $D$ accepts the other nonsingleton
by preference, $J$ has the two inequalities, and both singleton holders
accept $C$ by old minimality.

If $H$ or $K$ objects to a deletion $T$ of $Y+c$, that deletion cannot
be $Y$. It is a triple containing $c$ and two goods of $Y$, and is
globally minimal envied by the pair bounds above. Give $T$ to that
singleton holder, give $C$ to $J$, and promote from $D$ to that holder
along an old envy path, using the old singleton bundles for preceding
vertices. Keep an unused singleton holder in place. All packets are
disjoint. Every path participant and $J$ strictly improve, and the
old-utility deletion bounds for $C,T$ prove partial EFX. This contradicts
the extremum. Thus (T11.1) closes the case.

It remains that the least $J$-valued good $f$ of $Y$ satisfies

$$
v_J(f)<v_J(c),\qquad \delta<v_J(c)-v_J(f).
\tag{T11.2}
$$

The good $f$ is not $x$: the unenvied lower union $c+L_J$ gives
$v_J(c)\le v_J(x)$ after cancelling $L_J$ from
$v_J(c+L_J)\le v_J(x+L_J)=u_J$. Write $Y=\{x,f,g\}$ and put
$Z=x+c+g$. All pairs in $Z$ are unenvied at the old utilities:
$x+c$ is the inverse mixed packet, $c+g$ lies in the lower union, and
$x+g$ is an old source subset. Moreover
$v_J(Z)=u_J+v_J(c)-v_J(f)>u_J$.

We claim $v_D(f)<v_D(c)$ in a surviving state. Otherwise swap $c,f$
between the sources, giving $D:a+b+f$ and $J:Z$. Agent $D$ weakly
improves and $J$ strictly improves. Every deletion from $Z$ is old-safe.
Every deletion from $a+b+f$ is a pair inside $W=a+b+f+g$. None of
$J,H,K$ can envy such a pair: its singleton deletions are individually
affordable, so an envied pair would be a globally minimal envied subset
of $W$ with a witness other than $D$, contrary to Proposition Q. Thus
the swap is partial EFX and a strict Pareto improvement.

It follows that $a+b+f$ is itself unenvied by everyone. Agent $D$
values it below $u_D$ by $v_D(f)<v_D(c)$, and $J$ values it below
$v_J(F)<u_J$ by (T11.2). The endpoint $H$ values the whole $W$ below
$u_H$. All pairs of $a+b+f$ are affordable to all agents, including
$D$; if $K$ envied the triple, it would be a globally minimal envied
subset of $W$ with witness $K$, again contradicting Proposition Q.

Also $f+p$ is unenvied. If it were envied, it would be a minimal offer
from $J$ with upper good $f$. Using that offer together with $C$, the
lower-union consequence of Lemma 7 would say that $c+(Y-f)=Z$ is
unenvied by $J$, contrary to $v_J(Z)>u_J$.

For $e=a,b$, all pairs of $e+p+f$ are consequently unenvied:
$e+p$ by the no-pair-offer assumption, $f+p$ by the preceding argument,
and $e+f$ by the swap bounds. If any of $D,H,K$ envied this triple,
give that agent the globally minimal triple, give $Z$ to $J$, and
promote from $D$ through the old singleton path to the chosen witness,
retaining an unused singleton bundle. The two triples are disjoint
and have old-affordable deletions; $J$ and every path participant
improve. Therefore a surviving state satisfies

$$
v_i(e+p+f)\le u_i\qquad(e=a,b;\ i=D,H,K).
\tag{T11.3}
$$

Now use the two complementary packets

$$
C'=a+b+p+f,\qquad Z=x+c+g.
\tag{T11.4}
$$

Every deletion from $C'$ is affordable to $D,H,K$ at old utilities:
they are $C$ (whose sole witness is $J$), $a+b+f$ (unenvied above),
and the two triples in (T11.3). Every deletion from $Z$ is also old-safe.

To check $J$, note that $f$ is its least good of $C'$: $f<c\le a,b$
by the choice of $c$, and $f<c<p$. Hence

$$
d_J(C')=v_J(C)=u_J+\delta<v_J(Z).
$$

The self non-witness bound on $Q=x+p$ gives $v_J(p)\le v_J(f+g)$.
Together with $v_J(p)>v_J(c)$ this yields
$v_J(g)>v_J(c)-v_J(f)$. We already have $v_J(x)\ge v_J(c)$.
Every good of $Z$ is therefore worth at least $v_J(c)-v_J(f)$ to $J$,
so

$$
d_J(Z)\le v_J(Z)-(v_J(c)-v_J(f))=u_J<v_J(C').
$$

Let $D$ choose its preferred packet from $C',Z$ and give the other to
$J$, leaving $h,k$ with their old holders. Preference checks $D$,
the displayed inequalities check $J$, and all deletions were bounded at
old utilities for $H,K$. The singleton targets have empty deletions.
These four packets allocate all nine goods and are EFX. $\square$

## Complete Case 6 coverage

TS9 and TS11 cover absence of a pair offer at either source. The
remaining alternative, with pair offers at both sources, is completed
by [Theorem TS14](common-pair-offers.md). Together with the direct-cycle
and longer-path arguments, these results close Case 6 completely.
