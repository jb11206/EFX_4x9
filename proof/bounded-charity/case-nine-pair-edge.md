# Case 9: an offer taken before the end of the envy path

This file treats a one-edge source-cycle path ending at the nonsource pair
holder. It is a partial continuation, not a claim that all one-edge paths are
closed. Work at the extremum (6), with the notation and safe-packet facts in
[proof.md](proof.md).

Let the sources be $D,J$, with source sizes three and two in either order.
Let $R$ hold the nonsource pair $V$, and let $H$ hold the singleton $h$.
Assume that $D$ is capped, $R$ is deficient, and $D\to R$. Then $R\to H$,
and $h$ is the favourite of $R,H$. Choose minimal offers

$$
C_D=U_D+p\quad\hbox{witnessed by }J,
\qquad Q=U_J+p\quad\hbox{witnessed by }R.
$$

The witnessed offer is taken at $R$, even though the envy path continues to
$H$. The length-two theorems do not by themselves handle this choice of
witness. The difficult split has $Q$ a pair and $W=U_D+L_J$ a triple;
otherwise Lemma 6 gives an improvement. As usual,

$$
v_J(W)>u_J,\qquad v_R(W)<u_R,
$$

by the source lower-part inequality and the endpoint inequality.

## Theorem PE1 (the capped source accepts its own offer at its cap)

Under these hypotheses, if $v_J(Q)\ge m_J$, there is a complete EFX
allocation or an increase of (6), for either source size.

**Proof.** Since $J$ cannot witness its own offer, $u_J\ge v_J(Q)\ge m_J$.
Thus $D,J,H$ are capped and $R$ is the sole deficient agent. In particular
$D$ strictly improves on $V$, while $J$ can stay capped on $Q$.

For every pair $P\subseteq B_D\cup L_J$, a surviving state must satisfy

$$
v_R(P)\le u_R,\qquad v_J(P)<m_J,\qquad v_H(P)<m_H=v_H(h).
\tag{PE1}
$$

For the first inequality, a contrary strict inequality gives
$R:P,D:V,J:Q,H:h$. Only $R$ needs to improve its capped utility, and the
other three remain capped. For the second, use $J:P,D:V,R:Q,H:h$;
$R$ strictly improves on its witnessed offer and the other three are
capped. For the third, use $H:P,D:V,J:Q,R:h$, giving all four agents their
caps. Each assignment consists of disjoint pairs and singletons. Every
non-$h$ singleton is affordable at $u_R$, and all capped agents afford every
singleton. These are therefore EFX improvements or completions by Corollary 5.
The latter two arguments include equality at the cap.

Take an inclusion-minimal subset $Z\subseteq W$ exceeding one of the four
thresholds

$$
(t_D,t_R,t_H,t_J)=(v_D(V),u_R,m_H,m_J).
\tag{PE2}
$$

Such a subset exists because $J$ envies $W$. Every deletion from $Z$ is
affordable at all four thresholds. A witness $J$ gives the assignment
$J:Z,D:V,R:Q,H:h$, which strictly improves $R$ while preserving all other
caps. A witness $R$ gives $R:Z,D:V,J:Q,H:h$, with the same conclusion.
A witness $H$ gives $H:Z,D:V,J:Q,R:h$, with all four agents capped.
The threshold bounds verify the only potentially large target $Z$.

Hence only $D$ can witness $Z$ in a surviving branch. Since $J$ witnesses
the whole triple $W$, this $Z$ is proper. No singleton exceeds $v_D(V)>u_D
\ge m_D$, so $Z$ is a pair. It uses a good from each of $U_D,L_J$: a pair
within either part is contained in an old source bundle and has $D$-value
at most $u_D$. Thus there are $a\in U_D$ and $f\in L_J$ such that

$$
v_D(a+f)>v_D(V)>u_D\ge m_D.
\tag{PE3}
$$

Also $v_J(V)<m_J$ at a surviving state. Otherwise assign $J:V,D:a+f,R:Q,
H:h$; these are disjoint pairs and a singleton, and $R$ strictly improves
while the other agents remain capped. Agent $H$ values $V$ at most at $h$,
since $R\to H$ and the envy graph is acyclic.

**Triple at $D$.** Write

$$
B_D=\{a,b,c\},\quad U_D=\{a,b\},\quad
B_J=\{x,r\},\quad Q=x+p,\quad W=a+b+r,
$$

where $a$ is selected by (PE3). Consider the complete partition

$$
D:W,\qquad R:V+c,\qquad J:Q,\qquad H:h.
\tag{PE4}
$$

All observers accept every deletion from $W$ by (PE1); $R$ only needs its
old utility for these comparisons. For $V+c$, its deletion $V$ is
affordable to $D$ by (PE3), to $J$ by $v_J(V)<m_J$, and to $H$ by the
acyclic-graph observation. The other deletions are $z+c$, $z\in V$.

If $v_H(z+c)>v_H(h)$ for either $z$, give $H$ that pair, give $R$ its
favourite $h$, and keep $D:W,J:Q$. All four reach their caps. The sole
triple $W$ has the deletion bounds (PE1), so Corollary 5 applies. If
$v_J(z+c)\ge m_J$, give $J$ that pair, give $D$ its crossing pair $a+r$,
give $R$ the offer $Q$, and keep $h$ with $H$. This strictly improves $R$
at preserved competing caps. All targets now have size at most two.

We may therefore assume that $J,H$ accept both mixed deletions of $V+c$.
The pair $Q$ has singleton deletions affordable at $u_R$ and the three
caps. Hence (PE4) is complete EFX unless
$v_D(z+c)>v_D(W)$ for some $z\in V$. In that last event use

$$
D:z+c,\qquad J:W,\qquad R:Q,\qquad H:h.
\tag{PE5}
$$

Agent $D$ is capped by its objection and (PE3); $J$ is capped since it
envies $W$; $R$ strictly improves; and $H$ remains capped. Agent $D$
accepts even the whole $W$ by the objection, while $R,H$ accept its
three pair deletions by (PE1). Every other target has at most two goods.
This increases (6) and closes the triple-source orientation.

**Pair at $D$.** Write

$$
B_D=Y=\{y,r\},\quad U_D=\{y\},\quad
B_J=\{x,f,g\},\quad Q=x+p,
$$

and order the two lower goods so that $v_D(f)\ge v_D(g)$. By (PE3),
$v_D(y+f)>v_D(V)$. Try the complete partition

$$
D:Y+f,\qquad R:V+g,\qquad J:Q,\qquad H:h.
\tag{PE6}
$$

All three observers of $Y+f$ accept every deletion by (PE1). Agent $D$
accepts the deletion $V$ by $v_D(y+f)>v_D(V)$. It also accepts $z+g$
for $z\in V$, since $v_D(Y)\ge m_D\ge v_D(z)$ and $v_D(f)\ge v_D(g)$.
Both $J,H$ accept $V$ by the bounds already proved.

If $H$ objects to $z+g$, give it that pair, give $R$ its favourite $h$,
and keep $D:Y+f,J:Q$. All four agents reach their caps, and (PE1) verifies
every deletion from the only triple $Y+f$. If $v_J(z+g)\ge m_J$, give
that pair to $J$, keep $Y$ with $D$, give $Q$ to $R$, and keep $h$ with
$H$. Every target has size at most two, and $R$ strictly improves at
preserved competing caps. These alternatives close every objection to
$V+g$. The remaining singleton deletions from $Q$ were affordable at
$u_R$ and the caps. Thus (PE6) is complete EFX in the remaining branch.
This proves both orientations. $\square$

## Scope in the completed proof

PE1 covers the early endpoint (R) when (D) is capped, (R) is
deficient, and (J) can attain its cap on (Q); it does not assume
that (H) witnesses (Q). The complementary-cut theorems
[PC4–PC5](case-nine-pair-cuts.md) and the final
[PC12](case-nine-pair-source-endpoint.md) complete every other
source-size and cap-status pattern. Thus this earlier sufficient
condition leaves no unresolved Case 9 obligation.
