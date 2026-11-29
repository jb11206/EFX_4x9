# Continuing the one-edge cases with two singleton holders

**Status: supporting hand arguments.** Theorem TS8 and the separate
[Theorem TS10](two-singletons-quartet.md) close the one-edge Case 2
orientation with the quartet at $D$; [Theorem TS13](two-singletons-pair-source.md)
closes the opposite orientation, completing Case 2. Theorem TS9 closes
the one-edge Case 6 branch in which $J$ has no pair offer.
All statements concern a maximizer of (6), on the
positive profiles with unique favourites permitted by the reduction. No
computational assertion is used.

## 1. Thresholds after moving the singleton

Use Proposition Q's notation. The source $D$ envies the singleton $h$ held by
$H$; the other source is $J$, and $K$ holds $k$. The unique favourite of both
$J,K$ is $k$. Fix minimal offers

$$
C_D=U_D+p,\qquad Q=C_J=U_J+p,
$$

witnessed only by $J,H$, respectively, and put $L_J=B_J\setminus U_J$.
Every globally minimal envied subset of $U_D+L_J$ has only $D$ as a witness.
The pool contains the one good $p$.

Write $u_i=v_i(B_i)$ and set

$$
t_J=\min\{u_J,m_J\},\qquad
b_D=v_D(h),\quad b_H=v_H(Q),\quad b_J=t_J,\quad b_K=v_K(k)=m_K.
$$

These are numerical thresholds, not the utilities of an allocation already
assigned. In particular $b_D>u_D$ and $b_H>u_H$.

**Lemma TS1.** At a surviving state,

$$
v_J(Q)\le t_J,\qquad v_J(B_D)<t_J.
$$

Every deletion from $Q$ is affordable at the four thresholds $b_i$.

**Proof.** If $J$ is deficient, it cannot witness its own offer, so
$v_J(Q)\le u_J=t_J$. Suppose instead that $J$ is capped and that
$v_J(Q)\ge m_J$. The mixed packet $U_D+L_J$ is envied by $J$: the lower-part
inequality $v_J(L_J)\ge v_J(p)$ and the witness inequality for $C_D$ give
strict envy. Choose a globally minimal envied subset $Z$ of that mixed
packet. By Proposition Q it is witnessed only by $D$. The packets $Z,Q$
are disjoint and have affordable deletions at all old utilities.

Give $J$ its preferred packet from $Q,Z$. If it takes $Q$, give $Z$ to $D$
and leave $h,k$ with their old owners. If it takes $Z$, give $Q$ to $H$,
$h$ to $D$, and $k$ to $K$. The recipient $J$ stays capped and accepts the
other packet by preference. Every other agent accepts deletions at its old
utility and weakly improves, with $D$ strictly improving in both choices.
Thus (6) increases. This excludes $v_J(Q)\ge m_J$ when $J$ is capped.

The offer $Q$ is therefore affordable even in its entirety to $J$ at
$t_J$. Its deletions are affordable to the other three agents at the old
utilities, which do not exceed their respective $b_i$.

If $v_J(B_D)\ge t_J$, give $B_D$ to $J$, $Q$ to $H$, $h$ to $D$, and keep
$k$ with $K$. The two nonsingleton packets are disjoint. The observers of
$B_D$ weakly improve over their old utilities; $J$ accepts all of $Q$ at
its new utility. If $J$ was deficient, its utility does not decrease; if
it was capped, it remains capped. The capped utility of $D$ strictly
increases. This contradicts (6), proving the second assertion. $\square$

**Lemma TS2 (trimming at the new thresholds).** Put

$$
W=B_D+L_J.
$$

The packet $W$ is worth more than $t_J$ to $J$. Choose a subset
$Z\subseteq W$ inclusion-minimal subject to $v_i(Z)>b_i$ for some agent
$i$. Every proper subset of $Z$ is then affordable at every $b_i$.
If either $v_J(Z)\ge t_J$ or $v_K(Z)\ge m_K$, the state admits an increase
of (6). Consequently a surviving $Z$ satisfies

$$
v_J(Z)<t_J,\qquad v_K(Z)<m_K,
$$

is a proper subset of $W$, and has witnesses only among $D,H$ at the new
thresholds.

**Proof.** The subset $U_D+L_J$ of $W$ beats $u_J\ge t_J$, as in Lemma
TS1, so $Z$ exists. If $Z$ reaches $t_J$ for $J$, assign
$D:h,\ H:Q,\ J:Z,\ K:k$. If it reaches $m_K$ for $K$, assign
$D:h,\ H:Q,\ J:k,\ K:Z$. The packets are disjoint. Every deletion from
$Z$ or $Q$ is affordable at the recipient's guaranteed threshold; the
other targets are singletons. In the first assignment $J$ preserves its
capped utility, and in the second both $J,K$ attain their caps. Agent $H$
weakly preserves its capped utility, and $D$ strictly improves its capped
utility. Hence (6) increases. These arguments use weak inequalities and
therefore include equality at either threshold.

Since $W$ itself beats $t_J$ for $J$, a surviving $Z$ cannot equal $W$.
The two strict bounds leave only $D,H$ as its possible witnesses.
$\square$

The use of $t_J=\min\{u_J,m_J\}$ is essential here. If $J$ is deficient,
one needs only preserve its old utility; if it is capped, losing some raw
utility while retaining its cap is allowed by (6).

## 2. The quartet source and pair source in Case 2

Now let $B_D=F$ be the quartet and $B_J=\{x,r\}$ be the pair. Necessarily
$Q=x+p$, and $L_J=\{r\}$. Thus $W=F+r$ has five goods.

**Lemma TS3 (small subsets of the quartet).** In a surviving state,

$$
v_i(z+p)\le u_i\quad(z\in F,\ i\in\{D,H,J,K\}),
$$

and

$$
v_i(a+b+p)\le u_i
\quad(a,b\in F,\ a\ne b,\ i\in\{D,H,K\}).
$$

In addition $v_H(r)<v_H(p)$.

**Proof.** Each pair $z+p$ has affordable singleton deletions. If it is
envied, it is a minimal offer from $D$, with sole witness $J$ by
Proposition Q. Its upper part and $L_J=\{r\}$ are both singletons. Lemma
6 then gives the strict improvement with $J:z+r$, $H:x+p$, $D:h$, and
$K:k$. Thus no such pair can be envied.

Every deletion from $a+b+p$ is now affordable at every old utility: two
deletions use the preceding pair bounds, and the third is a subset of the
old source bundle $F$. If the triple is envied, it is therefore a minimal
offer from $D$, witnessed only by $J$. The other three agents cannot value
it above their old utilities. Finally
$v_H(x+r)\le v_H(h)<v_H(x+p)$ implies $v_H(r)<v_H(p)$.
$\square$

**Proposition TS4 (the new minimal set witnessed by $H$).** Choose $Z$ as
in Lemma TS2. If $H$ witnesses it at $b_H=v_H(x+p)$, then

$$
Z=F-f+r
$$

for a good $f\in F$, and $v_J(f+x+p)>u_J$. The branch is closed if
$v_D(f+x)\le v_D(h)$. It is also closed if $v_K(f+x)>v_K(k)$, regardless
of $D$'s comparison.

**Proof.** A subset of $F$ has $H$-value at most $u_H<b_H$. A set
containing $r$ and at most two goods $a,b$ of $F$ has $H$-value strictly
below $v_H(a+b+p)\le u_H$, by Lemma TS3 and positivity. Thus an
$H$-witnessed $Z$ contains $r$ and at least three quartet goods. Lemma TS2
says it is proper in $F+r$, so it has exactly the displayed form.

Lemma TS2 gives

$$
v_J(F-f+r)<t_J\le u_J=v_J(x+r),
$$

and hence $v_J(F-f)<v_J(x)$. The offer from $D$ is witnessed by $J$, so
$v_J(F+p)>u_J=v_J(x+r)$. Subtracting the preceding strict bound yields
$v_J(f+p)>v_J(r)$, and therefore $v_J(f+x+p)>u_J$.

Consider the complete partition

$$
D:h,\qquad H:Z,\qquad J:f+x+p,\qquad K:k.                 \tag{TS1}
$$

Every observer of $Z$ can afford its deletions by its minimality at the
$b_i$; in fact $J$ values even all of $Z$ below $t_J$. For $H$, the witness
inequality and the unenvied old sources give

$$
v_H(F-f+r)>v_H(x+p)>v_H(F),
$$

so $v_H(f)<v_H(r)<v_H(p)$. Also
$v_H(f+p)\le u_H<v_H(x+p)$ gives $v_H(f)<v_H(x)$. Each deletion of
$f+x+p$ is therefore worth at most $v_H(x+p)<v_H(Z)$ to $H$.

For each of $D,K$, the deletions $f+p$ and $x+p$ are affordable already
at its old utility: use Lemma TS3 for the first and the sole-witness
property of $Q$ for the second. The only possible remaining objection in
(TS1) is consequently to $f+x$ by $D$ at $h$ or by $K$ at $k$.

If $K$ objects, instead give $K$ the pair $f+x$, give $J$ its favourite
$k$, keep $Z$ with $H$, and give $h$ to $D$, leaving $p$ unallocated.
Every deletion from $Z$ remains affordable, since $J$ attains its cap and
$K$ strictly exceeds its old utility. All other targets are singletons or
pairs whose individual goods were affordable at old utilities. This
increases (6). If $K$ does not object and $D$ does not object either,
(TS1) is complete EFX. $\square$

**Corollary TS5 (the remaining complete-partition test).** If the
remaining objection in Proposition TS4 is $v_D(f+x)>v_D(h)$, the complete
partition

$$
D:f+x,\qquad H:Z,\qquad J:k,\qquad K:h+p                 \tag{TS2}
$$

is EFX whenever

$$
v_K(h+p)\ \ge\ \max\{v_K(f),\ v_K(x),\ d_K(Z)\},
\qquad d_K(Z)=\max_{z\in Z}v_K(Z-z).                    \tag{TS3}
$$

In particular the condition holds when $v_K(h+p)\ge v_K(k)$.

**Proof.** Agent $K$'s only nonempty rival deletion tests are exactly
(TS3). For the other observers, all deletions from $Z$ are still covered
by the thresholds: $D$ now exceeds $b_D$, and $J$ attains $m_J\ge t_J$.
The pair $f+x$ has singleton deletions affordable to $H$ at its improved
utility and to $J$ at its cap. The pair $h+p$ is affordable to $D$ because
it now values its own pair above $h$ and $v_D(p)\le u_D<v_D(h)$; it is
affordable to $H$ because $v_H(Z)>v_H(Q)>v_H(h)\ge v_H(p)$; it is
affordable to $J$ at its cap. The target $k$ has only the empty deletion.
This proves all physical deletion inequalities. Finally minimality gives
$d_K(Z)\le v_K(k)$, and every singleton is bounded by $v_K(k)$.
$\square$

In the last branch $f$ belongs to the chosen upper part $U_D$. Indeed,
$x+L_D$ is unenvied by every agent by Lemma 7, since the disjoint mixed
packet $U_D+r$ is envied. If $f\in L_D$, then
$v_D(f+x)\le u_D<v_D(h)$, contradicting the remaining objection.

**Proposition TS6 (the new minimal set witnessed by $D$).** Suppose $D$
witnesses the set $Z$ of Lemma TS2 at $b_D=v_D(h)$. Write

$$
Z=A+r,\qquad C=(F\setminus A)+p.
$$

Then $A$ is a nonempty proper subset of $F$, and the complete partition

$$
D:Z,\qquad H:h+x,\qquad J:C,\qquad K:k                 \tag{TS4}
$$

is EFX whenever

$$
v_J(C)\ \ge\ \max\{v_J(h),v_J(x),d_J(Z)\}.             \tag{TS5}
$$

If $A=\{f\}$ is a singleton, it suffices to check
$v_J(C)\ge\max\{v_J(h),v_J(x)\}$.

**Proof.** Agent $D$ values any subset of $F$ at most at $u_D<v_D(h)$,
and values $r$ alone at most at $u_D$. Thus the displayed form holds with
$A\ne\varnothing$. Lemma TS2 makes $Z$ proper in $F+r$, so $A\ne F$.

The packet $C$ has at most four goods. A deletion of $p$ leaves a subset
of $F$. Any other deletion leaves $p$ and at most two goods of $F$.
Consequently every deletion from $C$ is affordable to $D,H,K$ at their
old utilities by Lemma TS3. All three agents meet those utilities in
(TS4).

Every deletion from $Z$ is affordable to $H$ because
$v_H(h+x)\ge v_H(p+x)=b_H$, using the old bound $v_H(p)\le v_H(h)$.
It is affordable to $K$ by minimality at $b_K$. Its comparisons for $J$
are exactly the $d_J(Z)$ term in (TS5). The pair $h+x$ has deletions
affordable to $D$ because $v_D(Z)>v_D(h)>u_D\ge v_D(x)$, and to $K$
at its cap. Its two tests for $J$ are the other two terms in (TS5).
The target $k$ has only the empty deletion. These are all comparisons.

Finally, if $A=\{f\}$, Lemma TS2 gives
$v_J(f+r)<t_J\le v_J(x+r)$, so $v_J(f)<v_J(x)$. The original witnessed
offer gives $v_J(F+p)>v_J(x+r)$; after subtracting $f<x$, this implies
$v_J(C)>v_J(r)$. Therefore $C$ already covers $r$, and covering $x$
also covers $f$. This proves the simplified test. $\square$

**Corollary TS7 (letting $J$ choose).** In Proposition TS6, the branch is
also closed if

$$
v_H(C)\ge v_H(h),\qquad
\max\{v_J(C),v_J(h+x)\}\ge d_J(Z).                       \tag{TS6}
$$

In particular the second inequality is automatic when
$v_J(h)\ge v_J(r)$.

**Proof.** Give $Z$ to $D$ and $k$ to $K$, and let $J$ choose its
preferred packet from $C,h+x$, giving the other to $H$. Every deletion
from $Z$ is affordable to $H$ already at $v_H(h)$. Indeed, deleting $r$
leaves a subset of $F$, and deleting a quartet good leaves $r$ and at
most two quartet goods, worth less to $H$ than the corresponding set
with $p$ by Lemma TS3. Both packets available to $H$ meet this threshold.
They also pass $H$'s comparisons with one another: the deletions from
$C$ were already affordable at $h$, and the deletions from $h+x$ are
the individually affordable goods $h,x$. Agent $J$ accepts the other
packet by preference and accepts $Z$ by (TS6). The deletion comparisons
for $D,K$ are unchanged from Proposition TS6.

Finally $v_J(h+x)\ge v_J(r+x)=u_J\ge t_J\ge d_J(Z)$ when
$v_J(h)\ge v_J(r)$. $\square$

## 3. Closing the quartet offer with three upper goods

**Theorem TS8.** In the surviving one-edge Case 2 orientation with the
quartet at $D$ and the pair at $J$, a minimal offer from $D$ with three
upper goods gives a completion or an increase of (6). Consequently every
minimal offer from the quartet in a remaining obstruction has exactly
two upper goods.

**Proof.** Write the quartet as $F=U+f$, where

$$
C=U+p
$$

is the given minimal offer, witnessed by $J$, and $|U|=3$. Keep
$B_J=Y=\{x,r\}$ and $Q=x+p$ as before. Lemma TS1 and the witness
inequality give

$$
v_J(F)<t_J\le u_J<v_J(C),
$$

so $v_J(f)<v_J(p)$. Both old pair goods $x,r$ are worth at least $p$ to
$J$. Otherwise replacing the cheaper good by $p$ would give $J$ a
self-witnessed pair with affordable singleton deletions. It follows that

$$
d_J(Y+f)=v_J(Y)=u_J<v_J(C),\qquad d_J(C)\le u_J<v_J(Y+f).
$$

Thus $J$ can hold either of the two packets $C,Y+f$ and accept every
deletion from the other. Both packets are worth more than $u_J$ to $J$.

If $H,K$ accept all deletions from $Y+f$ at their old singleton
utilities, there is a complete EFX allocation: let $D$ choose its
preferred packet from $C,Y+f$, give the other to $J$, and leave $h,k$
with $H,K$. Agent $D$ accepts the other nonsingleton by preference;
$J$ accepts it by the displayed inequalities; and the two singleton
holders accept $C$ by its original minimality. These four packets use all
nine goods.

It remains to treat an objection by $H$ or $K$ to $Y+f$. Deleting $f$
leaves the old unenvied source bundle $Y$, so an objection is to $x+f$ or
$r+f$.

Agent $H$ cannot object to $r+f$, since
$v_H(r+f)<v_H(p+f)\le u_H$ by Lemma TS3. If $H$ objects to $x+f$, assign

$$
D:h,\qquad H:x+f,\qquad J:C,\qquad K:k.
$$

All four agents weakly improve over their old utilities, three strictly.
The target $C$ is the original minimal offer, and the only other
nonsingleton is a pair of individually affordable goods. The packets are
disjoint, since $f\notin U$, so this is a strict improvement.

If $K$ objects to $r+f$, assign

$$
D:h,\qquad H:Q,\qquad J:k,\qquad K:r+f.
$$

These are disjoint singletons and pairs. Agents $D,H$ strictly improve;
$K$ exceeds its cap; and $J$ attains its favourite-good value. The only
possible loss is raw utility for an already capped $J$. All deletion
tests hold at old utilities or, for $J$, at its cap. Thus (6) increases.

Finally suppose that $K$ objects to $x+f$. Fix $J:C$ and $K:x+f$. Both
agents strictly improve. The goods left to divide between $D,H$ are
$h,k,r$. Proposition Q leaves exactly the following three possibilities.

| Old cap status | Assignment to $D$ | Assignment to $H$ |
|---|---|---|
| $H$ deficient; $J$ capped | $h+r$ | $k$ |
| $H,J$ both capped | $k+r$ | $h$ |
| $J$ deficient; $H$ capped | $k$ | $h+r$ |

Here is the complete check of these assignments.

* In the first row $H$ envies $k$, while $D$ already envied $h$. Both
  improve. The singleton deletions of the pair $h+r$ are affordable to
  $H$ at its favourite $k$, to $K$ above its cap, and to $J$ above $u_J$:
  $J$ did not envy $h$ and could individually afford $r$.
* In the second row $H$ does not envy $k$. Since $D$ reaches $K$ and the
  only other nonsource is $H$, the reachability cannot pass through $H$;
  thus $D$ directly envies $k$. Agent $D$ strictly improves on $k+r$ and
  $H$ keeps its old utility. The pair's singleton deletions are
  affordable to $H$ at its favourite $h$, to $K$ above its cap, and to
  the capped $J$ above $u_J\ge m_J=v_J(k)$.
* In the third row Proposition Q says that $D$ has favourite $k$.
  Therefore $D$ improves on $k$ and accepts both singleton deletions
  from $h+r$. Agent $H$ strictly improves on its old singleton. The pair
  is affordable to $K$ above its cap, and to $J$ above $u_J$, since $J$
  did not envy $h$ and could afford $r$ individually.

There is no fourth row with both $H,J$ deficient: Proposition Q excludes
it using Theorem O. In each row every observer of $C$ meets its old
utility, and hence accepts all its deletions by minimality. Every
observer of $x+f$ meets its old utility, so its two singleton deletions
are also affordable. The preceding bullets check the only remaining
pair; the remaining target is a singleton. These are complete EFX
allocations of all nine goods.

All possible objections have therefore been handled. A one-good upper
part was already excluded by Lemma TS3, and a proper nonempty upper part
of a quartet has size at most three. Only size two remains. $\square$

The choice argument in Theorem TS8 can also be shortened using Lemma 7.
The mixed packet $U+r$ is envied, so $x+f$ is unenvied by everyone; the
union of lower parts $r+f$ is unenvied as well. Hence both singleton
holders already accept every deletion from $Y+f$. The explicit objection
analysis above remains useful in the following three-good-source case.

## 4. Case 6 when the other source has no pair offer

**Theorem TS9.** In the remaining one-edge Case 6, suppose no minimal
offer from $J$ is a pair. Then there is a completion or an increase of
(6). Consequently a remaining Case 6 obstruction has a minimal offer
$x+p$ from $J$, witnessed by $H$.

**Proof.** Put $F=B_D$ and $Y=B_J$, both triples. Every pair $y+p$ with
$y\in Y$ has affordable singleton deletions, so if it were envied it
would be a minimal pair offer. All these pairs are therefore unenvied.
For any $y\in Y$, the triple $(Y-y)+p$ now has affordable deletions at all
old utilities. If $v_J(y)<v_J(p)$, that triple would be a minimal offer
witnessed by its own source $J$, an available path improvement.
Consequently every good of $Y$ is worth at least $p$ to $J$.

The chosen offer from $J$ has two upper goods and a one-good lower part
$L_J=\{r\}$. If an offer from $D$ had just one upper good, its mixed
packet with $r$ would be a safe pair, and Lemma 6 would improve the
allocation. Thus write a chosen offer from $D$ as

$$
C=(F-f)+p,
$$

where $f$ is its one-good lower part. Lemma TS1 gives
$v_J(F)<t_J\le u_J<v_J(C)$, hence
$v_J(f)<v_J(p)\le\min_{y\in Y}v_J(y)$. Exactly as in Theorem TS8,
$J$ can hold either $C$ or $Y+f$ and accept every deletion from the other:
both entire packets beat $u_J$, whereas their deletions are worth at
most $u_J$ to $J$.

Every pair $f+y$ with $y\in Y$ is unenvied by every agent. If
$y\in U_J$, it is a subset of $U_J+L_D=U_J+f$, which is unenvied by
Lemma 7 because the opposite mixed packet $U_D+r$ is envied by $J$.
If $y=r$, it is the union of the two lower parts, also unenvied by
Lemma 7. Pairs contained in $Y$ are unenvied because $Y$ was a source.
Thus **every triple contained in $Y+f$ has affordable deletions at all
old utilities**.

If $H,K$ both accept the deletions of $Y+f$, let $D$ choose its preferred
packet from $C,Y+f$, give the other to $J$, and leave the two singleton
holders in place. This is a complete EFX allocation, by the same choice
argument as Theorem TS8.

Otherwise some deletion $T$ of $Y+f$ beats $u_H$ or $u_K$. The deletion
cannot be $Y$ itself. It is a triple containing $f$, and the preceding
paragraph proves it is a globally minimal envied set. Agent $J$ cannot
witness $T$, since every proper subset of $Y+f$ is worth at most $u_J$
to $J$. If $D$ witnesses it, assign $D:T,\ J:C,\ H:h,\ K:k$.
If $H$ witnesses it, assign $D:h,\ H:T,\ J:C,\ K:k$.
These disjoint assignments strictly improve the relevant agents, and
all new targets are old singletons or globally minimal envied sets.

It remains that $K$ witnesses $T$. Give $C$ to $J$ and $T$ to $K$.
Their utilities strictly improve, and both targets have affordable
deletions at the old utilities. Exactly one good $t$ of $Y$ is outside
$T$. The three remaining goods are $h,k,t$. Use the three-row table in
Theorem TS8 with $t$ in place of $r$:

* If $H$ is deficient, give $D:h+t$ and $H:k$.
* If $H,J$ are both capped, give $D:k+t$ and $H:h$.
* If $J$ is deficient, give $D:k$ and $H:h+t$.

The old-utility improvements and singleton-deletion checks in that table
apply to any good of $Y$, since every such good is individually
affordable at the old utilities. In particular, in the middle row
$D$ directly envies $k$, and in the last row $k$ is $D$'s favourite,
by Proposition Q. Every observer of $C,T$ meets its old utility. The
only other nonsingleton is the displayed pair, whose two deletions have
just been checked by the table. This is complete EFX, proving the
theorem. $\square$

## 5. Complete coverage after the continuation

Lemmas TS1--TS2 apply to both cases. Theorem TS8 and
[Theorem TS10](two-singletons-quartet.md) close the Case 2 orientation
with the quartet at $D$; [Theorem TS13](two-singletons-pair-source.md)
closes the orientation with a pair at $D$. Thus Case 2 is closed.
The earlier conditional constructions in Section 2 are retained as
reusable tests; their failures no longer represent Case 2 gaps.

For Case 6, Theorem TS9 here handles the branch with no pair offer from
$J$. The later [Theorem TS11](two-singletons-triple.md) handles the branch
with no pair offer from $D$. [Theorem TS14](common-pair-offers.md) closes the branch with pair offers at both sources. These alternatives exhaust Case 6, which is therefore closed as well.
