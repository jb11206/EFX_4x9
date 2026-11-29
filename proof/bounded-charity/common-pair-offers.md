# A common completion for two singleton holders and two pair offers

This argument uses Proposition Q in [two-singletons.md](two-singletons.md)
and TS1 in [the continuation](two-singletons-continuation.md). It applies
to either two-singleton terminal row whenever both sources have pair
offers. No enumeration or computational verdict is a premise.

Write

$$
B_D=y+A,\qquad B_J=x+B,\qquad C_D=y+p,\qquad Q=x+p,
$$

where $C_D$ has sole witness $J$, $Q$ has sole witness $H$, and the two
singleton bundles are $h,k$ at $H,K$. The nonempty lower parts $A,B$
are disjoint and have $|A|+|B|=4$. Agent $D$ reaches both singleton
holders. The entire lower union $L=A+B$ and the inverse mixed packet
$x+A$ are unenvied by every agent, by Lemma 7. Every globally minimal
envied subset of $y+B$ has sole witness $D$.

## A promotion fact with a changed threshold for $J$

Suppose $P,T$ are disjoint packets outside $h,k$, $v_J(T)>u_J$, and
every deletion from $T$ is affordable to $D,H,K$ at their old utilities.
Suppose also that $v_J(T)\ge d_J(P)$. If any of $D,H,K$ objects to
a deletion from $P$, the state has a strict Pareto improvement.

To prove this, take an offending proper subset of $P$ and, inside it,
choose a set $Z$ inclusion-minimal subject to exceeding one of the
thresholds $(u_D,u_H,u_K,v_J(T))$. Agent $J$ cannot witness any such
subset, since every proper subset of $P$ is worth at most $d_J(P)$.
Choose a witness in $D,H,K$. Give $T$ to $J$ and promote from $D$ to
the witness along an old envy path, giving the endpoint $Z$ and preceding
vertices their successors' old singleton bundles. Keep an unused singleton
holder in place. The path uses only $D,H,K$. All packets are disjoint;
every path participant strictly improves, and so does $J$. Minimality
checks every deletion from $Z$ at the four thresholds. The hypothesis
checks $T$ for $D,H,K$, and singleton targets have empty deletions.
Thus the improvement is partial EFX.

## Theorem TS14 (both sources have pair offers)

At a maximizer of (6), the stated two-pair-offer configuration admits
a complete EFX allocation.

**Proof.** For this proof only, abbreviate $v_J$ by $v$ and put $u=u_J$.
The source lower-part inequality and the witness inequality give

$$
v(B)\ge v(p),\qquad v(y+p)>u=v(x+B),\qquad v(y)>v(x).
$$

TS1 gives $v(y+A)<u<v(y+p)$, so $v(A)<v(p)$. The unenvied lower
union gives $v(A)\le v(x)$. In particular

$$
v(A)<v(p),\qquad v(A)\le v(x)<v(y).
\tag{T14.1}
$$

Among all subsets $S\subseteq L$, choose one maximizing

$$
\min\{v(C),v(T)\},\qquad
C=y+p+S,\quad T=x+(L\setminus S).
\tag{T14.2}
$$

There are finitely many such choices; no enumeration is needed. At
$S=\varnothing$, both packet values exceed $u$: the first is the
witnessed offer and the second is $u+v(A)$. Thus both values at the
chosen maximum exceed $u$. Since $v(T)=u+v(A)-v(S)$, it follows that

$$
v(S)<v(A).
\tag{T14.3}
$$

The chosen packets are mutually EFX for $J$. If a deletion from $C$
beats $T$, its least good can be transferred from $C$ to $T$ to increase
the minimum in (T14.2), a contradiction. That transfer is permitted:
if $S$ is nonempty, every selected good costs less than $v(A)$ and
therefore less than each of $y,p$ by (T14.1), so a least good of $C$
lies in $S$. If $S$ is empty, $C$ is the original pair offer and its
singleton deletions cost at most $u<v(T)$, so no failure occurs.
Similarly a deletion from $T$ beating $C$ would permit transferring a
least good of $T$ to $C$. Some good of $A$ remains in $T$ by (T14.3),
and its value is at most $v(A)\le v(x)$, so a least good can be selected
outside the fixed good $x$. Again the minimum strictly increases. Hence

$$
v_J(C)\ge d_J(T),\qquad v_J(T)\ge d_J(C),\qquad
v_J(C),v_J(T)>u_J.
\tag{T14.4}
$$

There are at most two goods in $S$. Otherwise, because $L$ has four
goods, $S$ contains all of $A$ or all of $B$. The first contradicts
(T14.3); the second contradicts $v(B)\ge v(p)>v(A)>v(S)$.

Every pair in $x+L$ is unenvied by every agent. Pairs in $L$ are
subsets of the unenvied lower union; $x+a$ for $a\in A$ is a subset
of the unenvied inverse mixed packet; and $x+b$ for $b\in B$ is a
subset of the old unenvied source $x+B$. Consequently every triple
inside $x+L$ has affordable deletions at all old utilities.

**No selected lower good.** If $S$ is empty, $C=y+p$ has affordable
deletions at all old utilities. By (T14.4), the promotion fact excludes
every objection by $D,H,K$ to a deletion from $T$. Thus both singleton
holders accept both packets at their old utilities.

**Two selected lower goods.** Here $T$ is a triple inside $x+L$, so all
its deletions are old-affordable. The promotion fact and (T14.4)
exclude every objection by $D,H,K$ to a deletion from $C$. Again both
singleton holders accept both packets at their old utilities.

**One selected lower good.** Write $S=\{s\}$, so $C=y+p+s$ and $T$
is a quartet. We first check $C$ against $D,H,K$ at the old utilities.
The deletion $y+p$ has only $J$ as a witness, and hence is affordable
to these three agents in its entirety.

If $s\in A$, the deletion $y+s$ lies in the old source $y+A$ and is
unenvied. The pair $p+s$, if envied, is a minimal offer from $D$ and
thus has only $J$ as a witness. This checks $C$ in this subcase.

Suppose $s\in B$. The pair $p+s$ must be unenvied. Otherwise it is
a minimal offer from $J$. Use it together with $C_D=y+p$. The lower
union for these two offers is exactly
$A+((x+B)\setminus\{s\})=T$, which Lemma 7 would make unenvied by
$J$, contrary to $v_J(T)>u_J$. The pair $y+s$ lies in $y+B$; any
envy of this pair has sole witness $D$ by Proposition Q. We claim that
$D$ cannot envy it either.

If $v_D(y+s)>u_D$, try assigning $D:y+s$, $J:T$ and leaving the two
singleton holders in place. Both source agents strictly improve. Every
deletion of the quartet $T$ is a triple inside $x+L$, and therefore has
old-affordable deletions of its own. If some $D,H,K$ objects to one of
these triple targets $Z$, that triple is a globally minimal envied set.
Give it to such a witness, give the disjoint original pair offer $y+p$
to $J$, and promote from $D$ along the old singleton path to the
witness. These assignments are disjoint because $T$ avoids $y,p$.
Every assigned target is a globally minimal old-envied set or a
singleton, and every changed holder improves. This is a strict Pareto
improvement. If no such objection occurs, the trial assignment
$D:y+s,J:T,H:h,K:k$ itself is partial EFX and strictly improves both
source agents. Both alternatives contradict the extremum. Thus
$v_D(y+s)\le u_D$, completing the old-utility checks for $C$.

Now $C$ has affordable deletions for all $D,H,K$, and (T14.4) holds.
The promotion fact therefore excludes every objection by $D,H,K$ to
a deletion from $T$. This completes the one-selected-good case.

In all three possibilities, $H,K$ accept every deletion from both
$C,T$ at their old singleton utilities. Let $D$ choose its preferred
packet from $C,T$ and give the other to $J$. Agent $D$ accepts the
other nonsingleton by preference; $J$ accepts it by (T14.4); and the
two singleton holders have just been checked. The targets $h,k$ have
only empty deletions. All nine goods are allocated, so this is complete
EFX. $\square$

## Consequence for Case 6

TS9 closes the branch in which $J$ has no pair offer. TS11 closes the
branch in which $D$ has no pair offer. In the remaining branch both
offers can be chosen as pairs and TS14 applies. Together with the
previously proved direct cycles, two-positive-path cycles and paths
through both singleton holders, these arguments close Case 6.

TS14 also closes any remaining Case 2 branch with a pair offer from
each source. The other Case 2 orientations are handled separately;
this theorem does not by itself claim their completion.
