# Case 7: the deficient pair and capped triple

This file closes the two-source cycle in the single-edge Case 7 in which
the deficient source holds a pair and the other source in the cycle
holds the triple. It uses the already proved Lemmas 14, 18 and
Proposition 19 in [proof.md](proof.md). The finite max-min choice below
is a hand argument; no computation is a proof premise.

We work at the extremum (6) on positive profiles, with the sole envy edge
$S\to H$. Write

$$
B_S=Y=\{y,r\},\qquad B_T=F=\{x,f,g\},\qquad
B_R=V,\qquad B_H=\{h\},\qquad P=\{p\}.
$$

Agent $T$ witnesses $y+p$ and $H$ witnesses $x+p$. These are the hard
split of a two-source cycle; the other split is covered by Lemma 6.
Choose $x$ to be a most valuable good of $F$ to $H$. This choice is
permitted: if one good $x_0\in F$ makes $x_0+p$ an offer witnessed by
$H$, then a most valuable $x$ does too. Every such pair has globally
affordable singleton deletions, so it is a minimal offer.

Apply Lemmas 14, 18 and Proposition 19 with this choice. In a remaining
branch, $T$ has favourite $h$, all three of $T,R,H$ are capped, and $S$
is the unique deficient agent. Label the two lower goods so
$v_R(f)\le v_R(g)$. There is $w\in V$ for which

$$
v_R(y+f)>u_R=v_R(V),\qquad
v_H(w+g)>v_H(h),\qquad
v_H(f+g)<v_H(p).
\tag{26.1}
$$

The last inequality follows directly from $H$ witnessing $x+p$ while
not envying the old source $F$. In particular $w+p$ is a minimal offer
from $R$ witnessed by $H$. Every target made of a pair of non-$h$ goods
has affordable singleton deletions at the old utilities. Every holder
at its cap accepts all singleton deletions.

## Lemma 26: the extra pair and its useful bounds

At a surviving extremal state the following hold:

1. Every physical good $v\in V$ has
   $v_S(v)\le v_S(y+p)$.
2. Every pair in $F+r$ is affordable to $R$ at $u_R$. Among proper
   subsets of $F+r$, only the triple $f+g+r$ can beat $u_R$ for $R$.
3. Both $w+x$ and $w+p$ reach $H$'s cap.
4. Agent $R$ does not witness $y+p$.

**Proof.** If $v_S(v)>v_S(y+p)$ for some $v\in V$, use

$$
S:v+r,\qquad R:y+f,\qquad T:\{h\},\qquad H:x+p.
\tag{26.2}
$$

These are disjoint pairs and singletons. Agent $S$ strictly improves,
since $v_S(v+r)>v_S(y+r)+v_S(p)$. The other three agents remain at their
caps by (26.1) and the witness inequalities. All deletion tests leave
at most an individually affordable good. Thus (26.2) increases (6),
proving assertion 1.

The old source $Y$ was unenvied by $R$, so (26.1) gives

$$
v_R(r)<v_R(f)\le v_R(g).
\tag{26.3}
$$

Every pair in $F$ is affordable because the whole source $F$ was
unenvied. Replacing either $f$ or $g$ by the cheaper $r$ bounds all
remaining pairs in $F+r$. The triples $F,x+f+r,x+g+r$ are also worth
at most $F$ to $R$. The only other three-good subset is $f+g+r$.
This proves assertion 2.

Our choice of $x$ gives $v_H(x)\ge v_H(g)$, so (26.1) implies that
$w+x$ reaches $H$'s cap. Since $v_H(g)<v_H(p)$, $w+p$ does as well.
Finally, a witness $R$ for $y+p$, together with the offer $w+p$
witnessed by $H$, would give a two-pair source cycle on $S,R$ with
positive path $S\to H$. Lemma 1 rules that out. $\square$

## Lemma 27: two complementary packets balanced for the triple holder

This is the three-good version of the max-min cut in
[Lemma TS12](two-singletons-pair-source.md); the argument is included
here with the sharper size bound needed for Case 7.

There is a subset $A\subseteq F$, with $|A|\le1$, for which

$$
C=y+p+A,\qquad D=(F\setminus A)+r
\tag{27.1}
$$

both have value strictly above $u_T=v_T(F)$ to $T$, and

$$
v_T(C)\ge d_T(D),\qquad v_T(D)\ge d_T(C).
\tag{27.2}
$$

Every good of $A$ is worth less than $r$ to $T$.

**Proof.** For each $z\in F$, the pair $z+p$ is safe at the old
utilities. Agent $T$ cannot witness it, since that would let it
strictly improve by a safe self-promotion. Thus

$$
v_T(z+p)\le u_T<v_T(y+p).
\tag{27.3}
$$

It follows that $v_T(y)>v_T(z)$ for every $z\in F$, and that every
pair in $F$ is worth at least $p$ to $T$. Comparing $T$'s witnessed
$y+p$ with the old unenvied $y+r$ also gives $v_T(r)<v_T(p)$.

Choose $A\subseteq F$ maximizing the smaller of the two values in
(27.1). The choice $A=\varnothing$ gives both packets value above
$u_T$, so a maximizer does too. From

$$
v_T(D)=u_T+v_T(r)-v_T(A)>u_T
$$

we obtain $v_T(A)<v_T(r)<v_T(p)$. Since every two-good subset of $F$
is worth at least $p$ to $T$, this forces $|A|\le1$.

Put $\delta=v_T(y+p)-u_T>0$. If $\delta\ge v_T(r)$, the initial
smaller value is $u_T+v_T(r)$, and every nonempty $A$ lowers the value
of $D$ below this. Hence $A=\varnothing$. The larger packet $y+p$
has deletions affordable at $u_T$, while the smaller packet has value
above $u_T$. The reverse EFX comparison follows from preference.

If $\delta<v_T(r)$, the difference between the two packet values at
a maximizer is at most $v_T(r)-\delta<v_T(r)$. Suppose a deletion
from the larger packet still exceeds the smaller packet. Its least
good then has value less than the packet difference. If the larger
packet is $D$, this good cannot be $r$, and moving it from $F\setminus A$
to $A$ strictly increases the smaller value. If the larger packet is
$C$, then $A\ne\varnothing$; its least good lies in $A$, since that
good is below $r,p,y$. Moving it back to $D$ again strictly increases
the smaller value. Both conclusions contradict the choice of $A$.
The absence of such a deletion is exactly (27.2). $\square$

## Lemma 28: affordability for all other observers

For the packets $C,D$ in Lemma 27, every deletion from either packet
is affordable at each of the old utilities $u_S,u_H,u_R$.

**Proof.** First choose a globally inclusion-minimal envied set
$Z\subseteq D$. It exists because $v_T(D)>u_T$.

If $S$ or $H$ witnesses $Z$, give it to that witness, give $h$ to the
other of $S,H$, give $y+p$ to $T$, and keep $V$ with $R$. Every new
target has globally affordable deletions at the old utilities.
Agent $S$ strictly improves and the other agents remain capped, or all
four become capped. This closes the case.

If $R$ witnesses a proper subset $Z\subsetneq F+r$, Lemma 26 says
that it must be the triple $f+g+r$. Use

$$
R:f+g+r,\qquad T:y+p,\qquad H:w+x,\qquad S:\{h\}.
\tag{28.1}
$$

All packets are disjoint, and all four agents reach their caps.
The triple is globally minimal envied, so all its deletions are
old-affordable; its three observers meet their old utilities in
(28.1). The other targets have at most two goods. This too closes
the case. If $Z=F+r$, then $A=\varnothing$ and $T$ also witnesses
$Z=D$, so choose $T$ as its witness. Consequently a surviving profile
always has a globally minimal envied $Z\subseteq D$ witnessed by $T$.
Fix one such $Z$.

### Deletions from $C$

If $A=\varnothing$, $C=y+p$ is a pair and its singleton deletions
are old-affordable. Suppose $A=\{a\}$. We show that each pair in
$C=y+p+a$ is affordable to $S,H,R$ at its old utility.

If $p+a$ were envied, it would be a minimal offer from the source
$T$. Its witness cannot be $T$ itself. A witness $S$ would give a
direct source cycle, since $T$ witnesses $y+p$. Nor can $R$ witness it.
By Lemma 26(4) and (26.1),
$v_R(f)>v_R(p)$, and $v_R(g)\ge v_R(f)$. Hence for every $a\in F$,
$v_R(a+p)\le v_R(F)\le u_R$. Thus only $H$ could witness $p+a$. In that event give $p+a$ to $H$, $Z$ to $T$, $h$ to $S$, and
keep $V$ with $R$. The packets are disjoint because $Z\subseteq D$
avoids $p,a$. Minimality checks the deletions from $Z$ and the other
targets are pairs or singletons. All four holders are capped. Thus
$p+a$ is unenvied in a surviving state.

Agent $T$ cannot witness $y+a$: Lemma 27 gives $v_T(a)<v_T(r)$,
and the old source $y+r$ was unenvied by $T$. If either $S$ or $H$
witnessed $y+a$, give it that pair, give $h$ to the other of these
two agents, give $Z$ to $T$, and keep $V$ with $R$. These disjoint
old-safe targets strictly improve $S$ or give four capped holders.
If $R$ witnessed $y+a$, instead use

$$
R:y+a,\qquad T:Z,\qquad H:w+p,\qquad S:\{h\}.
$$

The pair $w+p$ reaches $H$'s cap by Lemma 26. All three observers of
$Z$ meet their old utilities, and all other targets have at most two
goods. Again all four holders are capped. Thus $y+a$ is unenvied.

The remaining pair $y+p$ is affordable to $S$ by the absence of
self-promotion, to $H$ by reachability from $S$, and to $R$ by
Lemma 26(4). This proves the deletion bounds for $C$.

### Deletions from $D$

Suppose a proper subset $E\subsetneq D$ exceeds the old utility of
one of $S,H,R$. Choose $Z'\subseteq E$ inclusion-minimal subject to
exceeding one of those three old utilities. Its proper subsets are
affordable at all three thresholds. Agent $T$ can afford even the
whole $Z'$ while holding $C$, because

$$
v_T(Z')\le v_T(E)\le d_T(D)\le v_T(C).
$$

For a witness $S$ or $H$, give $Z'$ to the witness, $h$ to the other
of $S,H$, $C$ to $T$, and keep $V$ with $R$. The preceding subsection
checks every deletion of $C$ for its three observers. The minimality
of $Z'$ checks its deletions for $S,H,R$, and the displayed bound checks
$T$. Thus $S$ strictly improves while all other agents remain capped,
or all four agents are capped.

For a witness $R$, Lemma 26 again forces $Z'=f+g+r$. Since $Z'$ is
a proper subset of $D$, this is possible only when $A=\varnothing$,
so $C=y+p$. Use the assignment (28.1), with this $Z'$ as the triple.
Its deletions are affordable to $S,H,R$ by the chosen minimality,
and $T$ accepts even the whole triple by (27.2). All four holders
are capped and all other targets have at most two goods.

Every possible failure has therefore been handled. All deletions
from $D$, as well as from $C$, are old-affordable to $S,H,R$.
$\square$

## Theorem 29: completion of the deficient-pair two-source cycle

The single-edge Case 7 with a deficient pair source and a capped triple
on the two-source cycle has a complete EFX allocation.

**Proof.** Use the packets $C,D$ of Lemmas 27–28. Keep $h$ with $H$
and $V$ with $R$. Let $S$ choose its preferred packet from $C,D$,
and give the other packet to $T$. These packets partition all nine
goods.

Agents $H,R$ accept every deletion from both new packets by Lemma 28
at their unchanged utilities. Agent $T$ accepts deletions from the
other packet by (27.2), whichever packet it receives. Its assigned
value exceeds $u_T\ge m_T$, so it also accepts every singleton
deletion from $V$. Agent $S$ accepts every deletion from $T$'s packet
by preference. For either physical good $v\in V$, Lemma 26 gives

$$
v_S(\text{chosen packet})\ge v_S(C)\ge v_S(y+p)\ge v_S(v).
$$

Thus $S$ also accepts both physical deletions from the pair $V$.
The singleton target $h$ has an empty deletion. These are all the
required EFX comparisons, and the allocation is complete. $\square$

This closes the deficient-pair two-source branch of Case 7. Together
with Theorem 25, the only Case 7 obligation left outside this file is
the two-source cycle whose deficient source holds the triple, treated
separately in [case-seven-triple-source.md](case-seven-triple-source.md).
