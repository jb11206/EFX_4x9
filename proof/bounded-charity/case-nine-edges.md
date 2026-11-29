# Two disjoint edges in Case 9

Suppose the source cycle has two positive paths in Case 9. Write its disjoint envy edges $A\to H$ and $B\to R$, with $H$ holding the singleton $h$ and $R$ holding the pair $V$. Write $A_0,B_0$ for the two unenvied source bundles. Let $Q=U_B+p$ be an offer from $B$ witnessed by $H$, and let $Q_A=U_A+p$ be an offer from $A$ witnessed by $R$. Put $L_B=B_0\setminus U_B$. Both $B,R$ can reach their caps on $V$: $R$ owns it and does not envy $h$, while $B$ strictly envies it and does not envy $h$. The only deficient agent is $A$, and $h$ is a favourite of $A,H$. We use [extremum (6)](two-singletons.md).

**Lemma H (two agents who can hold the same pair).** Unless there is a completion or an increase of (6), both $i=B,R$ satisfy

$$
v_i(Q)<m_i,\qquad v_i(A_0)<m_i,\qquad
\operatorname*{argmax}_{g\in M}v_i(g)\ \subseteq\ V\cup\{h\}.
$$

**Proof.** Choose $f\in L_B$. First suppose $i=B$ or $R$ can reach its cap on $Q$. Temporarily give $Q$ to $i$, give $V$ to the other member $j$ of $\{B,R\}$, give $h$ to $H$ and leave $A$ on $A_0$. Agent $j$ reaches at least its *old* utility on $V$. The good $f$ is free. Choose $Z\subseteq A_0+f$ inclusion-minimal subject to someone strictly preferring it to their temporary bundle. Agent $A$ prefers the full enlargement, so $Z$ exists. Every deletion from $Z$ is affordable at the temporary utilities. The temporary assignment serves only to define the four thresholds.

If $A$ witnesses $Z$, give it $Z$ and keep the other temporary assignments. If $H$ witnesses $Z$, give it $Z$ and give $A$ the singleton $h$, leaving $i,j$ where they were. In both outcomes every holder of a rival target $Q$ can afford its deletions by the old inequalities, since that holder's utility is at least its old utility. The pair $V$ is affordable at the caps of $H,i,j$ and at $A$'s old utility. Everyone accepts $Z$ by minimality. Agent $A$ strictly improves, and $B,R,H$ all remain at their caps.

If a member of $\{B,R\}$ witnesses $Z$, give it $Z$ and give $V$ to the other. Give $Q$ to $H$ and $h$ to $A$. The witness can afford deletions from $Q$: if it previously held $Q$ it now has more, and if it previously held $V$ its threshold was at least its old utility. Both the witness and the other member of $\{B,R\}$ attain their caps. For affordability of $Z$ itself, the recipient of $V$ has at least its old utility. If this recipient formerly had $Q$ in the temporary assignment, its value of $V$ is also at least its value of $Q$: $B$ values its own offer at most at $u_B<v_B(V)$, and $R$ values the offer at most at $u_R=v_R(V)$ by reachability from $B$. All four agents therefore accept the deletions from $Z$ at their final utilities. Again (6) increases.

We may now assume $v_i(Q)<m_i$ for $i=B,R$. If one of them can reach its cap on $A_0$, give that agent $A_0$, the other $V$, $H$ its offer $Q$, and $A$ its favourite $h$. Everyone observing $A_0$ reaches at least their old utility. Both $B,R$ can afford even the whole $Q$ at their caps. All four are at their caps, with EFX, so Corollary 5 applies.

If one of $B,R$ has a favourite $g$ outside $V\cup\{h\}$, then $g\notin Q$ since its value of $Q$ is below its cap. Use the same assignment with $\{g\}$ in place of $A_0$. Again all four reach their caps and every deletion is affordable. $\square$

**Proposition I.** In the surviving disjoint-edge Case 9 the unique favourite of $R$ must be $h$. If $A$ holds the source pair, the whole two-positive-path case is closed.

**Proof.** At the chosen original extremum each good in the pair $V$ is worth at least $p$ to $R$. Otherwise $R$ could replace its cheaper good by $p$. The new pair has affordable singleton deletions and $R$ alone strictly improves, contradicting (6). Since $R$ witnesses $U_A+p$,

$$
v_R(U_A)>v_R(V)-v_R(p)\ \ge\ \max_{v\in V}v_R(v).
$$

By Lemma H, $v_R(U_A)\le v_R(A_0)<m_R$ and a favourite of $R$ has to be in $V\cup\{h\}$. Therefore its only favourite is $h$.

Suppose $A_0$ is a pair. Give $R$ its favourite singleton $h$, give $B$ the pair $V$, give $H$ its offer $Q$, and temporarily leave $A$ on $A_0$. Again choose $f\in L_B$ and take a minimal envied $Z\subseteq A_0+f$ at these temporary utilities. Agent $H$ accepts every deletion from $A_0+f$, even when valued against its old $h$. Indeed $A_0$ was unenvied, $v_H(f)<v_H(p)$ since $H$ witnesses $Q$, and $v_H(z+p)\le v_H(h)$ for both $z\in A_0$ because $H$ is reachable from $A$. A pair $z+p$ beating $H$'s old utility would already be a minimal offer.

If $Z$ is the full enlargement, or $A$ witnesses it, give $Z$ to $A$. The fixed holders accept it by minimality. Agent $A$ accepts $V,Q$ from above its old utility, and $R$ on $h$ accepts even the entire $Q$ by Lemma H. This increases (6). In the remaining case $Z$ is proper and $H$ cannot witness it. Give $Z$ to a witness among $B,R$, give $V$ to the other, give $Q$ to $H$ and $h$ to $A$. The new $V$ holder can afford deletions from $Z$: if that holder is $R$, its utility on $V$ is at least its temporary cap $m_R$, and otherwise it already held $V$. Both $B,R$ are at their caps and value even $Q$ below those caps. Agent $H$ keeps its temporary utility and $A$ improves from its old one to its cap. Every deletion test holds. $\square$

For the opposite orientation, in which $A_0$ is the triple, the first part of Proposition I and all of Lemma H still apply. Its last argument also works if $H$, while holding $Q$, accepts every deletion of $A_0+f$. In the triple-source orientation a deletion involving $f$ can have three goods. The next two results handle that possibility.

**Corollary J (the reverse orientation).** In a surviving two-positive-path case with $A_0=F$ a triple and $B_0=\{y,r\}$, write $Q=y+p$. All four agents must have $h$ as a favourite. There are distinct $a,b\in F$ such that $H$ strictly prefers $a+b+r$ to $y+p$ and $R$ strictly prefers $a+p$ to $V$.

**Proof.** If $H$ objects to a deletion from $F+r$ while holding $y+p$, the deletion must have the form $a+b+r$. The other possibility $F$ was unenvied. If $H$ accepts all these deletions, the last construction of Proposition I gives the required improvement with exactly the same safe-packet checks. In particular the minimal set can again be chosen at the temporary utilities, even when a deletion from the triple has two goods rather than one. Thus take an offending $a+b+r$. Since $v_H(r)<v_H(p)$, agent $H$ values $a+b+p$ above $h$. The triple $a+b+p$ cannot be a minimal envied set at the original utilities, because $A$ reaches $H$. One of $a+p,b+p$ must therefore be envied; $a+b$ is a subset of an unenvied source. Interchange $a,b$ to make it $a+p$. Its singleton deletions are affordable. Neither $A$ nor $H$ can witness it by reachability. If $B$ witnesses it, use the positive path $A\to H$ with offer $y+p$ and give $B$ the mixed pair $a+r$; its lower good $r$ is worth at least $p$ to $B$. Lemma 6 gives an improvement. Hence $R$ witnesses $a+p$.

Suppose $v\in V$ is a favourite of $B$, and denote the other good of $V$ by $w$. The swap observation in Proposition I gives $v_R(w)\ge v_R(p)$. Give $B$ the singleton $v$, $R$ the pair $a+w$, $H$ the pair $y+p$, and $A$ the singleton $h$. Each agent attains its cap, including $R$ since $a+w$ is worth at least its witnessed offer $a+p$. All targets have at most two goods. Corollary 5 completes the allocation. Lemma H now forces $h$ to be $B$'s unique favourite. Proposition I gives the same for $R$, and $h$ was already a favourite of $A,H$. $\square$

**Theorem K (both disjoint-edge orientations).** If Case 9 has a source cycle with two positive paths at a maximizer of (6), the profile admits a complete EFX allocation.

**Proof.** Proposition I treats the pair source pointing to the singleton. In the opposite orientation choose $y$ to be the higher-valued good of $B_0$ for $H$, so $v_H(y)\ge v_H(r)$. The pair $Q=y+p$ still beats $h$ for $H$ because at least one good of $B_0$ did so with $p$. Its deletions are affordable at the old utilities. Use Lemma H and Corollary J with this choice. Thus $h$ is a favourite of every agent, $H$ prefers $a+b+r$ to $Q$, and $R$ prefers $a+p$ to $V$, for two different $a,b\in F$.

Every pair in $F+r$ is strictly below the cap of each of $B,R$ in a surviving profile. Otherwise assign the pair to its acceptor, give $V$ to the other of $B,R$, give $Q$ to $H$ and give $h$ to $A$. All four reach their caps with targets of size at most two, so Corollary 5 applies. In particular $v_R(a+r)<m_R<v_R(a+p)$, giving $v_R(r)<v_R(p)$. Thus $R$ values $y+r$ below $y+p$, which itself is below $m_R$ by Lemma H.

Consider the temporary allocation

$$
A:F,\qquad H:Q,\qquad B:V,\qquad R:\{h\},\qquad \text{pool } \{r\}.
$$

It is EFX. Agent $A$ accepts all individual deletions from the two pairs, $H,B$ are above their old utilities, and $R$ at its cap accepts all of $F$ by Lemma H and every singleton deletion from the pairs. The capped utilities are the same as in the original allocation. If $v_R(V)=m_R$, this temporary allocation already strictly Pareto improves the original one, since $H,B$ strictly improved. Hence assume $v_R(V)>m_R$.

We claim that at a remaining profile

$$
v_A(Q)\le v_A(F),\qquad v_A(r+p)\le v_A(F).
$$

In the temporary graph $A$ envies $R$'s singleton and $R$ envies $B$'s pair. If $A$ also envies $H$'s $Q$, then $A$ reaches everyone and is a source: $F$ is affordable to $B,R$ by Lemma H and to $H$ at its old utility. A minimal envied subset of $F+r$ witnessed at any reachable vertex gives a path improvement including $A$. This contradicts maximality of the original capped sum with the original cap count preserved or increased.

Now assume $A$ does not envy $Q$. The temporary graph has precisely the path $A\to R\to B$ and the isolated source $H$. Indeed $A$ did not envy $V$ originally, $B,R$ value $F,Q$ below their caps, and $H$ did not envy $V$ or $F$ before receiving $Q$. Suppose $A$ witnesses $r+p$. This minimal offer from $Q+r$ is not witnessed by $H$, since $v_H(y)\ge v_H(r)$. Choose a minimal offer from $F+r$. A witness other than $H$ gives a path improvement including $A$, so assume only $H$ witnesses it. The two sources now witness each other's offers. The proof of Corollary 8 applies here with common good $r$: for $A$ the lower-part inequality follows because it does not witness its own offer; for $H$ the lower part of $Q$ is $y$, worth at least $r$. The witnesses of each offer are exclusively reachable from the opposite source. Consequently both mixed bundles beat their respective source utilities, and Lemma 7 promotes along two paths, one starting at **each** source. In particular $A$ strictly improves. This argument uses just the displayed offers and reachabilities at the temporary allocation. It needs no raw-utility maximality there. This proves the claim.

Try adding $r$ to $Q$ in the temporary allocation. Agent $A$ accepts all deletions: they leave $Q$, $r+p$, or the original unenvied $B_0$. Agent $B$ accepts $B_0$ and $Q$ from $V$, and values $r+p$ at most at $B_0$ because $v_B(y)\ge v_B(p)$. The latter inequality follows by the same one-good replacement in an old pair used in Proposition I. Agent $R$ accepts $Q$ and $B_0=y+r$ at $m_R$ by the first paragraph. Thus the allocation is complete EFX unless

$$
v_R(r+p)>m_R.
$$

Write $V=\{v,w\}$. If either $z\in V$ gives $v_B(z+r)\ge m_B$, give $z+r$ to $B$, give $a+(V\setminus\{z\})$ to $R$, give $Q$ to $H$ and $h$ to $A$. Both old $V$ goods are worth at least $p$ to $R$, so its assigned pair is worth at least its witnessed $a+p$. This gives four capped agents with affordable deletions. Otherwise, for each $z\in V$,

$$
v_B(z)<m_B-v_B(r)\le v_B(y).
$$

Since $v_B(V)>v_B(y+r)$, subtracting the value of the other good shows $v_B(z)>v_B(r)$ for each $z\in V$. Consequently $B$ reaches its cap on $y+v$. Agent $R$ reaches its cap on $p+w$, because $v_R(w)\ge v_R(p)>v_R(r)$ and $r+p$ beats $m_R$.

Give these two disjoint pairs to $B,R$. Give $H$ the triple $a+b+r$, which it values above $Q$ and hence above $m_H$. Give $A$ the singleton $h$. Agents $B,R$ accept every deletion from the triple because every pair of $F+r$ is below their caps. If $A$ accepts those deletions too, all four agents are at their caps in this partial EFX allocation. If $A$ objects, give it the offending pair instead and give $H$ the singleton $h$. The pairs $y+v,p+w$ are disjoint from the entire triple, so all four agents still attain their caps and all deletion tests now have at most one surviving good. Corollary 5 gives a complete EFX allocation in either case. $\square$
