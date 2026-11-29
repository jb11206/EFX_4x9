# Completing the pair-source orientation of Case 2

Use Proposition Q in [two-singletons.md](two-singletons.md). Here the
positive-path source $D$ holds $\{y,f\}$, the other source $J$ holds
the quartet $Y$, and $H,K$ hold the singletons $h,k$. Choose the offer
$C_D=y+p$, witnessed only by $J$. Agent $D$ reaches $H,K$, and every
minimal offer from $J$ is witnessed only by $H$. This argument does not
require that the offer from $J$ be a pair.

Write $u=u_J=v_J(Y)$. Lemma TS1 in
[the continuation](two-singletons-continuation.md) gives

$$
v_J(y+f)<\min\{u,m_J\}\le u<v_J(y+p).
\tag{P1}
$$

In particular $v_J(f)<v_J(p)$.

## Lemma TS12: a balanced division for the other source

There is a subset $A\subseteq Y$ of size at most two such that the
complementary packets

$$
C_A=y+p+A,\qquad T_A=(Y\setminus A)+f
\tag{P2}
$$

both beat $u$ for $J$, and $J$ accepts every deletion from either while
holding the other. Every good in $A$ is worth less than $f$ to $J$.

**Proof.** Every pair $z+p$ with $z\in Y$ has affordable singleton
deletions at the old utilities. Agent $J$ cannot witness it, since that
would give a single-source improvement. Hence

$$
v_J(z)+v_J(p)\le u\qquad(z\in Y).
\tag{P3}
$$

Together with $v_J(y+p)>u$, this shows $v_J(y)>v_J(z)$ for every
$z\in Y$. It also shows that the sum of any three goods of $Y$ is at
least $v_J(p)$: deleting any one good from $Y$ leaves value
$u-v_J(z)\ge v_J(p)$.

Among the sixteen subsets $A\subseteq Y$, choose one maximizing

$$
\min\{v_J(C_A),v_J(T_A)\}.
$$

This is a finite extremal choice, not an enumeration used as a proof
premise. The choice $A=\varnothing$ gives both packets value above $u$,
so the maximizer does too. Since
$v_J(T_A)=u+v_J(f)-v_J(A)>u$, we have
$v_J(A)<v_J(f)<v_J(p)$. The preceding three-good bound therefore forces
$|A|\le2$, and each good in $A$ has value less than $f$.

It remains to check both EFX directions for this one observer. Put
$\delta=v_J(y+p)-u>0$. If $\delta\ge v_J(f)$, the initial smaller
packet has value $u+v_J(f)$. Every nonempty $A$ would make $T_A$ worth
less than this, so a maximizer has $A=\varnothing$. The larger packet
$y+p$ has deletions affordable at $u$, and $T_A$ is worth more than $u$.
The other direction holds because $y+p$ is at least as valuable as
$T_A$.

Suppose $\delta<v_J(f)$. The total value of the two packets is
$2u+\delta+v_J(f)$, and their smaller value is at least the initial
$u+\delta$. Their value difference is thus at most
$v_J(f)-\delta<v_J(f)$.

If the larger packet is $T_A$ and its largest deletion beats $C_A$,
its least good has value strictly below that difference. It cannot be
$f$, so it is a good of $Y\setminus A$. Moving it into $C_A$ would
strictly increase the smaller packet value, contradicting maximality.
If the larger packet is $C_A$, then $A\ne\varnothing$, since the
initial packet $y+p$ was smaller. Its least good belongs to $A$:
every good in $A$ is below $f<p$ and also below $y$ by (P3).
If deleting this least good still leaves more than $T_A$, moving it
back to $T_A$ again strictly increases the smaller value. This is the
same contradiction. Equality causes no objection. Both deletion
comparisons follow. $\square$

## Theorem TS13: completion with the pair at $D$

The one-edge Case 2 orientation with the pair at $D$ and quartet at
$J$ has a complete EFX allocation or an increase of (6).

**Proof.** Choose $A,C_A,T_A$ as in Lemma TS12, and abbreviate them
$A,C,T$. Fix any minimal offer $U_J+p$ from $J$ for the following
old-utility bounds. The opposite mixed packet $U_J+f$ is unenvied by
every agent, since $y+L_J$ is envied by $J$ and Lemma 7 applies.
The union of lower parts $f+L_J$ is likewise unenvied. Therefore
every pair $f+z$, $z\in Y$, is unenvied. Pairs inside $Y$ are unenvied
because it is an old source. Consequently every triple inside $Y+f$
has affordable deletions at the old utilities.

Every globally minimal envied subset of $T$ has $J$ as its sole
witness. Indeed, $T\subseteq Y+f$ avoids $y$, whereas $y+p$ is the
original offer witnessed by $J$. A minimal envied subset of $T$ with
a witness among $D,H,K$ would allow the disjoint-offer improvement
of Lemma 7, using the old path from $D$ to that witness and the
trivial path at $J$. Agent $D$ reaches all three of those possible
witnesses. Such an improvement contradicts the extremum. Since
$v_J(T)>u$, at least one globally minimal envied subset $S\subseteq T$
exists, and it is witnessed by $J$.

### Making the packet $C$ safe for its other observers

For any $z\in A$, the pair $p+z$ is unenvied in a surviving state.
If it were envied, it would be a minimal offer from $J$ with sole
witness $H$. It is disjoint from $S$, since $S\subseteq T$ avoids
$A,p$. Assign $H:p+z,\ J:S,\ D:h,\ K:k$. Both new pairs or minimal
packets have affordable deletions at old utilities, and $D,H,J$
strictly improve. This is a forbidden Pareto improvement.

The pair $y+z$ is also unenvied. Agent $J$ cannot witness it, because
$v_J(z)<v_J(f)$ and (P1) give $v_J(y+z)<u$. If one of $D,H,K$ witnessed
it, give that agent the pair, give $S$ to $J$, and promote along the
old path from $D$ to the pair's witness. An unused singleton stays
with its old holder. The pair and $S$ are disjoint and have affordable
deletions at old utilities. Every path participant and $J$ strictly
improve, again a contradiction.

Thus every pair inside $C=y+p+A$ except possibly $y+p$ is unenvied
at the old utilities. The exception $y+p$ has sole witness $J$,
so it too is unenvied by $D,H,K$. If $|A|\le1$, these statements
already show that every deletion of $C$ is affordable to $D,H,K$
at their old utilities.

If $|A|=2$, the other packet $T$ is a triple. Its pair deletions are
old-affordable by the first paragraph, and it beats $u$ for $J$.
Suppose a deletion $R$ of the four-good packet $C$ beats an old
utility of some $i\in\{D,H,K\}$. Give $R$ to $i$, give $T$ to $J$,
and promote along the old path from $D$ to $i$, retaining any unused
singleton. These are disjoint packets. Every proper subset of $R$
is a pair or singleton, affordable to $D,H,K$ by the preceding
paragraph. Agent $J$ accepts even all of $R$, because Lemma TS12
gives $v_J(T)\ge d_J(C)\ge v_J(R)$. The deletions from $T$ are
old-affordable. Every path participant and $J$ strictly improve.
This contradiction proves that $C$ has affordable deletions at all
old utilities of $D,H,K$, also when $|A|=2$.

### Handling any remaining deletion from $T$

Suppose a proper subset $R\subsetneq T$ beats an old utility of
some member of $D,H,K$. Choose $Z\subseteq R$ inclusion-minimal
subject to beating the old utility of at least one of these three
agents, and let $i$ be such a witness. Every proper subset of $Z$
is affordable to those three agents at their old utilities. Agent
$J$ can afford even all of $Z$ while holding $C$, since

$$
v_J(Z)\le v_J(R)\le d_J(T)\le v_J(C)
$$

by Lemma TS12. Give $C$ to $J$, give $Z$ to its witness $i$, and
promote along the old path from $D$ to $i$, using only the old
singleton bundles for preceding vertices. Keep an unused singleton
holder in place. The packets $C,Z$ are disjoint. The previous section
checks every deletion of $C$ for the other agents; the minimality
and displayed inequality check every deletion of $Z$. All path
participants and $J$ strictly improve, contradicting the extremum.

It follows that every deletion of $T$ is affordable to $D,H,K$ at
their old utilities. Now keep $h,k$ with $H,K$, let $D$ choose its
preferred packet from $C,T$, and give the other to $J$. The two
singleton holders accept both packets at their unchanged utilities.
Preference checks $D$ against the other nonsingleton, and Lemma TS12
checks $J$ in either assignment. All singleton targets have empty
deletions. The four packets partition the nine goods, so this is
complete EFX. $\square$

## Case 2 coverage

Proposition E and Theorem P cover the two-positive-path and length-two
branches. Corollary 8 covers the direct cycle. The one-edge branches
have either a quartet or a pair at $D$: Theorems TS8 and TS10 cover
the quartet, and Theorem TS13 covers the pair. Thus **Case 2 is closed**,
subject to the shared reduction and Proposition Q already specified.
