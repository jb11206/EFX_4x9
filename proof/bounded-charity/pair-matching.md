# Two pairs for three agents

**Lemma M.** Consider a positive profile and a partial EFX allocation with exactly one deficient agent $D$, whose utility is $u_D<m_D$. The other three agents are at their caps $m_i=\max_g v_i(g)$. Let $h$ be a good with $v_D(h)>u_D$ which is also a favourite of some other agent $H$. Suppose there are two disjoint packets $P,Q$ outside $h$, each a singleton or a pair, with the following properties.

* Agent $D$ can afford their one-good deletions at $u_D$.
* Whichever two of the three agents other than $D$ are selected, one can receive $P$ and the other $Q$ at their respective caps, in some order.
* The remaining goods $E=M\setminus(\{h\}\cup P\cup Q)$ have $v_D(E)>u_D$.

There is a partial EFX allocation strictly increasing [potential (6)](two-singletons.md).

**Proof.** Give agent $D$ the comparison threshold $u_D$ and give each other agent its threshold $m_i$. Within $E$ choose a set $Z$ inclusion-minimal subject to exceeding at least one of the four thresholds. It exists by the last hypothesis. All proper subsets of $Z$ are affordable at all four thresholds. If $D$ is a witness, give it $Z$, give $H$ the singleton $h$, and use the matching hypothesis for the other two. If another agent is a witness, give it $Z$, give $h$ to $D$, and match the other two to $P,Q$. In both assignments $D$ strictly improves while every other agent remains at its cap. The deletions from $Z$ are affordable by minimality, those from $h$ are empty, and those from $P,Q$ are affordable at the four thresholds. This proves the claim. $\square$

For these two packets the matching hypothesis has an elementary test. Each of the three agents must be able to take at least one packet, and each packet must be acceptable to at least two of the three. Indeed, a selected pair contains an acceptor for each packet. If only one selected agent accepts both, the other accepts at least one and can go first. Conversely, a packet with at most one acceptor would fail when the other two agents are selected.

**Application to a length-two path in Case 9.** Write $D$ for the positive-path source and $J$ for the trivial source, and suppose the envy path follows $D\to H\to R$, where $H$ holds $h$ and $R$ holds a pair $V$. The agent $R$ witnesses an offer $Q$ from $J$. Assume that $Q$ is a pair and $v_J(Q)\ge m_J$. This case is closed at a maximizer of (6).

Indeed $D$ is deficient because it envies $h$. The other three agents all reach their caps: $H$ owns $h$, $R$ cannot envy $h$ since $H\to R$, and $J$ cannot reach $H$ since $R$ witnesses $J$'s offer. Every non-$h$ good is individually bounded by the old utilities. Packet $V$ is acceptable to both $H,R$, since $H$ envies it and $R$ owns it. Packet $Q$ is acceptable to both $R,J$. Hence the two packets meet the matching test for $H,R,J$. The goods outside $h,V,Q$ include $D$'s entire old bundle and the nonempty lower part of $J$'s bundle. Positivity makes their total worth strictly more than $u_D$ to $D$. Lemma M applies to every split and every choice of extra envy edges consistent with this path.

The same proof applies if $Q$ has three goods and every agent can afford all its one-good deletions at the thresholds used in Lemma M. The only role of the size bound was to ensure these deletion inequalities for the three capped agents. The required inequalities for $D$ already hold since $Q$ is a minimal offer at the original utilities.

**Proposition R (necessary common favourite on this path).** In Case 9 suppose the positive path is $D\to H\to R$, with the goods $h,V$ and the trivial source $J$ as above. Write $Q=U_J+p$ for the offer witnessed by $R$ and $C_D=U_D+p$ for the offer from $D$. If any agent has no favourite in common with the singleton $h$, the path gives a completion or an increase of (6). More precisely, in a surviving profile $J,R$ must both have $h$ as their unique favourite, $D$ cannot strictly envy $V$, and

$$
v_J(Q),v_J(V)<m_J,\qquad v_R(B_J),v_R(C_D)<m_R .
$$

**Proof.** As in the application of Lemma M, the only deficient agent is $D$, and $h$ is a favourite of $D,H$. The source $J$ is isolated, since reaching $H$ or $R$ would reach the witness of its own offer. It must witness $C_D$. Agents $D,H$ strictly improve on $h,V$ respectively, $R$ strictly improves on $Q$, and $J$ can receive either $B_J$ or $C_D$ at least at its old utility. As usual, $+$ denotes disjoint union.

First fix $h,V$ for $D,H$. The remaining two packets $B_J,C_D$ are disjoint, and every deletion from each is affordable at the original utilities. If $R$ can reach its cap on either, give $R$ its preferred packet and $J$ the other. Agent $R$ accepts the other packet by preference; the other three agents can use the old deletion bounds. All four now meet their caps. Otherwise $R$ values both packets below its cap. If it has a favourite $g$ outside $\{h\}\cup V$, give it $g$ and give $J$ a packet from $B_J,C_D$ avoiding $g$. Agent $R$ accepts the entire packet and every deletion from $V$. Again all four meet their caps. Each good of $V$ is worth at least $p$ to its holder $R$: a swap with $p$ otherwise strictly improves the old pair with safe singleton deletions. Since $U_J+p$ beats $V$ for $R$, it follows that $v_R(U_J)>\max_{v\in V}v_R(v)$. No good of $V$ can therefore be a favourite of $R$. Only $h$ remains.

We next show $v_J(Q)<m_J$. Otherwise temporarily give $J$ the offer $Q$, $R$ the pair $V$, $H$ the singleton $h$, and leave $D$ at $u_D$. Use these four values as thresholds. In $B_D+L_J$ choose an inclusion-minimal set $Z$ exceeding any threshold; $D$ envies the whole enlargement. If $D$ witnesses $Z$, give it $Z$ and keep the other three assignments. If $H$ witnesses, give it $Z$ and give $D$ the singleton $h$, keeping $J,R$ where they were. If $R$ witnesses, give $R$ the set $Z$, $H$ the pair $V$, $J$ its packet $Q$, and $D$ the singleton $h$. Finally if $J$ witnesses, give $J$ the set $Z$, $R$ the offer $Q$, $H$ the pair $V$ and $D$ the singleton $h$. All assignments weakly meet the temporary thresholds, so all deletions from $Z$ pass. When $J$ observes $Q$ it has beaten the value of $Q$ itself; every other observer of $Q$ meets its original utility. Deletions from $V$ leave only a singleton. Every option increases (6).

From now on $J$ values $Q$ below its cap. Its favourite cannot be in $Q$. If it has a favourite outside $Q\cup V\cup\{h\}$, give it that good and use $h,V,Q$ for $D,H,R$ respectively. The last three strictly improve and $J$ accepts $V,Q$ at its cap. Thus $J$'s favourites lie in $V\cup\{h\}$.

To test $V$, put $W=U_D+L_J$. Agent $J$ values it above its old utility, and $R$ values it below $u_R$ by the endpoint inequality in Section 3 of the hand proof. In $W$ choose $Z$ inclusion-minimal subject to exceeding one of the thresholds

$$
(t_D,t_H,t_R,t_J)=(u_D,\ b_H,\ u_R,\ m_J).
$$

Use $b_H=v_H(h)$ for this test. Such a set exists since $J$ values $W$ above $u_J\ge m_J$, and $R$ cannot witness it. A witness $J$ can always take $Z$, with $D,H,R$ on $h,V,Q$. Suppose $v_J(V)\ge m_J$. If $D$ witnesses $Z$, give $D$ the set $Z$, $H$ the singleton $h$, $R$ the offer $Q$ and $J$ the pair $V$. If $H$ witnesses, give $H$ the set $Z$, $D$ the singleton $h$, $R$ the offer $Q$ and $J$ the pair $V$. All four final values meet the chosen thresholds. These choices increase (6). Thus $V$ is below the cap of $J$, proving $h$ is its only favourite.

Now use the higher threshold $b_H=v_H(V)$. If $D$ witnesses $Z$, give it $Z$ and give $J,H,R$ the packets $h,V,Q$. All threshold and deletion tests pass. If $H$ witnesses and $D$ strictly prefers $V$ to its old bundle, give $H$ the set $Z$, $D$ the pair $V$, $R$ the offer $Q$, and $J$ the singleton $h$. This also strictly improves $D$ at preserved competing caps. In both constructions $J$ can afford the whole $Q$ at its cap while every other observer of $Q$ has at least its old utility. It follows that a surviving path requires $v_D(V)\le u_D$. It also requires every such minimal set to be witnessed only by $H$, even at $H$'s higher threshold. $\square$

**Theorem S (the triple source, then the singleton, then the pair).** Under Proposition R, if $D$ holds the triple $F$ and $J$ a pair, the case is closed at a maximizer of (6).

**Proof.** Write $B_J=\{y,r\}$ with $Q=y+p$ witnessed by $R$. We may assume Proposition R's strict bounds and common favourite $h$. Also $v_J(F)<m_J$: otherwise give $F$ to $J$ and $h,V,Q$ to $D,H,R$. These three strictly improve and thus accept the old triple. Agent $J$ at its cap accepts the two pairs.

The hard split has $|U_D|=2$, since otherwise the mixed set $U_D+r$ is a safe pair and Lemma 6 applies. In the last threshold test of Proposition R, $W=U_D+r$ is therefore a triple. Its entire value to $J$ exceeds $m_J$. A minimal threshold-exceeding subset must be proper since only $H$ can witness it. It cannot be a singleton, and a pair entirely in $U_D$ is valued by $H$ at most at $u_H<v_H(V)$. Thus there is $a\in U_D$ with

$$
v_H(a+r)>v_H(V)>v_H(h).
$$

For $z\in V$, denote its mate by $w$. We claim that each $i\in\{D,H\}$ values $z+r$ at most at its old utility. If $i$ strictly prefers this pair, give it to $i$ and give $h$ to the other of $D,H$. Give $R$ the pair $y+w$ and $J$ its offer $C_D=U_D+p$. The two old goods of $V$ are each worth at least $p$ to $R$, so $R$ strictly improves just as on $y+p$. Agent $J$ also strictly improves. All deletions from $C_D$ were affordable at the old utilities, and the new pairs have individually affordable deletions. Agent $D$ strictly improves and no other capped utility falls. This proves the claim.

In particular $v_H(z+r)\le v_H(h)<v_H(a+r)$ gives $v_H(z)<v_H(a)$ for both $z\in V$. Replacing either member $z$ of $V$ by $a$ therefore gives $H$ a pair $a+w$ worth **more** than $V$. If $J$ can attain its cap on any $z+r$, give $J$ that pair, $H$ the pair $a+w$, $R$ its offer $y+p$, and $D$ the singleton $h$. These four packets are disjoint and all attain their holders' caps. Hence we may also assume $v_J(z+r)<m_J$ for both $z\in V$.

Now use the complete partition

$$
D:F,\qquad H:V+r,\qquad R:y+p,\qquad J:\{h\}.
$$

Agent $D$ accepts the triple $V+r$: the deletion $V$ is worth at most $u_D$ by Proposition R, and the other two deletions $z+r$ were bounded above. It accepts the two individual goods of $y+p$ at its old utility. Agent $H$ strictly improves and accepts $F$ and the pair by their old deletion bounds. Agent $R$ strictly improves and accepts $F$. It accepts $V+r$ since $V$ was its old pair and $v_R(r)<v_R(p)$: this follows by comparing its witnessed $y+p$ with the unenvied old source $y+r$. As $v_R(p)$ is no larger than either old member of $V$, every $z+r$ costs less than $V$ to $R$. Finally $J$ holds its favourite $h$, values all of $F$ below $m_J$, values $V$ below $m_J$ by Proposition R, and accepts both $z+r$ by the preceding argument. It accepts the singleton deletions from $y+p$ at its cap. All nine goods are assigned. $\square$

**Theorem T (the pair source, then the singleton, then the pair).** The opposite source sizes in Proposition R also give a complete EFX allocation at a maximizer of (6). Thus every Case 9 path through the singleton to the nonsource pair is covered.

**Proof.** Write $B_D=Y=\{y,r\}$ with $C_D=y+p$ witnessed by $J$. In the hard split the triple $B_J$ has one upper good $x$ and two lower goods, so $Q=x+p$ is witnessed by $R$. Otherwise Lemma 6 already gives a safe pair at the trivial junction. Use Proposition R. In particular all four agents have favourite $h$, $V$ is below $m_J$, and $v_D(V)\le u_D$.

The higher-threshold conclusion of Proposition R gives a lower good $a\in B_J-x$ for which $v_H(y+a)>v_H(V)$. Indeed the mixed set $y+(B_J-x)$ is a triple that $J$ values above $m_J$, so its minimal threshold-exceeding subset witnessed only by $H$ must be proper. No singleton beats its threshold, and $H$ values the two lower goods together at most at the old unenvied $B_J$. Hence the subset has the stated form.

Let $z,w$ be the two goods of $V$, in either order, and $t$ either lower good of $B_J$. Each $i\in\{D,H\}$ must value $z+t$ at most at its old utility. Otherwise give it that pair, give the other agent of $\{D,H\}$ the singleton $h$, give $R$ the pair $x+w$, and give $J$ its offer $y+p$. The new $R$ pair is worth at least its witnessed $x+p$, since each of its old pair goods is worth at least $p$ to $R$. Every changed target is a singleton or an individually affordable pair, and $D$ strictly improves. The bound for $H$ at $t=a$ implies $v_H(z)<v_H(y)$ for both old $V$ goods. In particular $H$ can reach its cap on $y+w$, which is worth more than $V$ to $H$.

Consequently $v_J(z+t)<m_J$ for each $z,t$ above at a surviving state. Otherwise give that pair to $J$, $y+w$ to $H$, $x+p$ to $R$, and $h$ to $D$. Also every pair in $Y+(B_J-x)$ is strictly below $m_J$ for $J$: if it attains the cap, give it to $J$ and use $h,V,Q$ for $D,H,R$. Both constructions give four capped holders with affordable singleton deletions.

Name the two lower goods $f,g$ so that $v_H(f)\le v_H(g)$. Use the complete partition

$$
D:Y+f,\qquad H:V+g,\qquad R:x+p,\qquad J:\{h\}.
$$

Agent $J$ can afford every deletion at its cap. For $Y+f$ this is the bound on pairs in $Y+(B_J-x)$. For $V+g$ the old $V$ and the two mixed pairs $z+g$ were also bounded. Agent $D$ improves, and accepts $V+g$ by $v_D(V)\le u_D$ and the old-utility bounds for $z+g$. Agent $H$ accepts $Y+f$: the old $Y$ was unenvied, each $Y$-good individually costs less than $V$ to $H$, and $g$ is worth at least $f$ to $H$. Both accept the singleton deletions from $x+p$.

Finally $R$ strictly improves. It values the whole lower part $B_J-x$ below $p$, by comparing its witnessed offer $x+p$ with the old unenvied $B_J$. Every $z+g$ with $z\in V$ is therefore below $V$ for $R$, since either old $V$ good is worth at least $p$. Every $e+f$ with $e\in Y$ is below $e+p$, which is worth at most $u_R$: a pair $e+p$ beating $u_R$ would be a minimal offer from $D$ witnessed at its reachable vertex $R$. The unmixed deletions $Y,V$ are also affordable. This checks all four observers. $\square$

## A path through the pair to the singleton

**Theorem U.** In the other length-two Case 9 path $D\to R\to H$, suppose the source $D$ is below its cap. Then the case is closed at a maximizer of (6), for either choice of source sizes.

**Proof.** Keep $V=B_R$ and $B_H=\{h\}$. The good $h$ is a favourite of $D,R,H$: the only singleton is $h$ and the first two are deficient. The other source $J$ is isolated, since reaching $R$ or $H$ would reach $H$, the witness of its offer $Q=U_J+p$. In particular $J$ is at its cap and witnesses $C_D=U_D+p$.

Put $W=U_D+L_J$. Agent $J$ values $W$ strictly above its old utility, and $H$ values $W$ strictly below its old utility. The latter uses $v_H(L_J)<v_H(p)$ and the reachability bound on $C_D$. If none of $D,R,H$ envies $W$, give $J$ the packet $W$, $H$ the offer $Q$, $R$ the singleton $h$, and $D$ the old pair $V$. This strictly Pareto improves the old state.

Otherwise take $Z\subseteq W$ inclusion-minimal subject to strict envy by $D,R,H$. Only $D$ or $R$ can witness it. Every proper subset of $Z$ is affordable at these three old utilities, and the same deletion bound holds for $Q$. For either packet and its witness in this group, promote along the subpath from $D$ to the witness, assigning old successor bundles to preceding vertices and retaining the other old nonsource bundles. This strictly improves $D$ and weakly improves $R,H$. In every such assignment the only old targets used by the three agents are the pair $V$ and singleton $h$, which a capped fourth agent can afford.

If $J$'s preferred packet from $Q,Z$ attains its cap, give it that packet and use the other packet for its witness with the path assignment. This increases (6). If both packets lie below $m_J$ and $J$ has a favourite outside $\{h\}\cup V$, give it that good and promote with whichever of the two disjoint packets avoids it. Again all deletion tests pass and $D$ strictly improves.

If $J$ favours $h$, give $J$ the singleton $h$ and give $H$ the packet $Q$. If $D$ witnesses $Z$, give it $Z$ and keep $V$ with $R$. If $R$ witnesses, give it $Z$ and give $D$ the envied pair $V$. In each case $D$ improves and $R,H$ weakly improve. Finally, if $J$ has a favourite in $V$, give it the whole pair $V$ and give $H$ the offer $Q$. Give $Z$ to its witness among $D,R$ and give $h$ to the other. Both $D$ and $R$ favour $h$, so both improve. Throughout these latter assignments $J$ accepts both $Q,Z$ at its cap, every other agent meets its old utility, and observers of $V$ can afford its singleton deletions. These possibilities exhaust the location of a favourite of $J$. $\square$

**Lemma V (a capped source preceding a deficient pair).** On the path $D\to R\to H$ suppose $D$ is capped. The only deficient agent is $R$, which shares favourite $h$ with $H$. Write $V=B_R$ and $Q=U_J+p$. At a surviving state $Q$ is a pair, $v_J(V)<m_J$, and $H,J$ can divide the two packets $\{h\},Q$ between them with both at their caps. The following bounds hold for either source size.

1. For every pair $P\subseteq B_D\cup L_J$, we have $v_R(P)\le u_R$ and $v_J(P)<m_J$.
2. There are $a\in U_D$ and $b\in L_J$ such that $v_D(a+b)>v_D(V)>u_D$.
3. Agent $H$ values $V$ and every $z+p$ for $z\in V$ at most at $h$. It values $e+p$ at most at $h$ for every $e\in B_D$. Every good of $L_J$ is worth less than $p$ to $H$.

**Proof.** The isolated source $J$ envies neither nonsource and is therefore capped. The surviving split in Section 5 of the [hand proof](proof.md) has $Q$ a pair and $W=U_D+L_J$ a triple. As before, $J$ values $W$ above $u_J$ and the endpoint $H$ values it below $u_H$.

If $v_J(V)\ge m_J$, try $J:V,\ D:B_D,\ H:Q,\ R:\{h\}$. All four attain their caps. Everyone observing $B_D$ meets their old utility except possibly $J$. If $J$ objects, give it the offending deletion of $B_D$ and give $D$ the pair $V$ instead. Now the three observers of this subset of an old bundle all improve. All other targets have at most two goods, so this gives four capped agents in partial EFX. Hence $v_J(V)<m_J$. If $J$ has a favourite outside $V,Q,\{h\}$, give it that singleton and use $V,Q,\{h\}$ for $D,H,R$. This too gives four capped agents. Thus $J$ can take a packet containing a favourite from $\{h\},Q$, with $H$ taking the other. Agent $H$ reaches its cap on either.

Given a pair $P$ in assertion 1, if it strictly improves $R$, give $R$ that pair, $D$ the pair $V$, and $H,J$ the two packets just established. Only $R$ needed to improve and its capped utility strictly increases. If $J$ reaches its cap on $P$, give it $P$ and use $V,Q,\{h\}$ for $D,H,R$. All deletion tests in both assignments leave at most one individually affordable good. This proves assertion 1.

Inside $W$ choose $Z$ inclusion-minimal subject to exceeding one of the thresholds

$$
(t_D,t_R,t_H,t_J)=(v_D(V),u_R,u_H,m_J).
$$

Such a subset exists because $J$ prefers $W$ to its old bundle. Agent $H$ cannot be a witness. If $J$ witnesses, give it $Z$ and use $V,Q,\{h\}$ for $D,H,R$. If $R$ witnesses, give it $Z$, give $D$ the pair $V$, and divide $\{h\},Q$ between $H,J$ as above. Everyone reaches their threshold in either construction, so minimality checks every deletion from $Z$. Each construction improves (6). Thus only $D$ can witness $Z$; it is a proper subset since $J$ witnesses the whole triple. No singleton exceeds $v_D(V)$. A pair entirely within one of the two parts of $W$ costs $D$ at most $u_D$: it lies within its own old bundle or the unenvied source $B_J$. Consequently $Z$ is the crossing pair in assertion 2.

Agent $H$ cannot envy $V$ since $R\to H$ and the old graph is acyclic. If $H$ valued $z+p$ above $h$, give $R$ the good $h$ and $H$ the pair $z+p$. Both improve, and the new pair has affordable singleton deletions; this works even though $R$ is a nonsource. A pair $e+p$ beating $h$ would give the same improvement along $D\to R\to H$, with $D$ receiving $V$. Finally $H$ prefers $Q$ to the whole unenvied $B_J$, which gives $v_H(L_J)<v_H(p)$. This proves assertion 3. $\square$

**Theorem W (the pair source, then the pair, then the singleton).** If $D$ on the path $D\to R\to H$ holds a pair, Case 9 is closed at a maximizer of (6), whether or not $D$ is capped.

**Proof.** Theorem U handles deficient $D$. Otherwise write $Y=B_D=\{y,r\}$, $U_D=\{y\}$, $B_J=\{x,f,g\}$, and $Q=x+p$. Order the two lower goods so $v_D(f)\ge v_D(g)$. By Lemma V(2), $v_D(y+f)>v_D(V)$. Give $D$ the triple $Y+f$, give $R$ the triple $V+g$, and divide $\{h\},Q$ between $H,J$ as in Lemma V. These are all nine goods.

Agent $D$ can afford the deletion $V$ because $y+f$ already exceeds it. It can afford $z+g$ for either $z\in V$ since $v_D(Y)\ge m_D\ge v_D(z)$ and $v_D(f)\ge v_D(g)$. Agent $R$ accepts every deletion from $Y+f$ by Lemma V(1), even at its old utility. Both accept all singleton deletions from $Q$.

Agent $H$ reaches $u_H$ and can afford $Y$ since it was unenvied. It can afford $V$ by Lemma V(3). Every other deletion from the triples is $e+f$ with $e\in Y$ or $z+g$ with $z\in V$. Each costs less than $e+p$ or $z+p$, respectively, which Lemma V(3) bounds by $u_H$.

Agent $J$ at its cap accepts $V$ and every pair in $Y+f$ by Lemma V. If it could reach its cap on $z+g$ for any $z\in V$, give it that pair, keep the capped source $D$ on its old pair $Y$, give $H$ the pair $Q$, and give $R$ the favourite $h$. All four would be capped with affordable deletions. Thus $J$ also accepts every deletion from $V+g$. The singleton and pair shared between $H,J$ pass their mutual deletion tests at their caps. This proves complete EFX. $\square$

**Theorem X (the capped triple source, then the pair, then the singleton).** If $D$ on the path $D\to R\to H$ holds a triple and is capped, Case 9 is closed at a maximizer of (6). Together with Theorems U and W, this covers every path $D\to R\to H$.

**Proof.** Use Lemma V. Write

$$
B_D=F=\{a,b,c\},\qquad U_D=\{a,b\},\quad L_D=\{c\},\qquad
B_J=\{x,r\},\quad Q=\{x,p\}.
$$

The hard split has this form; the other split is already handled by Lemma 6. Name $a$ so that Lemma V(2) gives

$$
v_D(a+r)>v_D(V)>u_D\ge m_D.
\tag{X1}
$$

Put $W=\{a,b,r\}$. Agent $J$ witnesses $\{a,b,p\}$, and its lower good satisfies $v_J(r)\ge v_J(p)$, so

$$
v_J(W)>u_J\ge m_J.
\tag{X2}
$$

Agent $H$ is reachable from $D$ and hence cannot witness $\{a,b,p\}$. It witnesses $Q$ and does not envy $B_J$, giving $v_H(r)<v_H(p)$. Consequently

$$
v_H(W)<v_H(a+b+p)\le v_H(h)=m_H.
\tag{X3}
$$

If $v_H(x+c)\ge v_H(h)$, assign $H:x+c$, $J:a+b+p$, $D:V$, and $R:\{h\}$. All four agents reach their caps. The three observers of the minimal offer $a+b+p$ attain at least their old utilities, so they accept every deletion from it. Every other target is a singleton or a pair and all observers attain their caps. Corollary 5 therefore applies. In a surviving branch we may assume $v_H(x+c)<v_H(h)<v_H(x+p)$, whence

$$
v_H(c)<v_H(p).
\tag{X4}
$$

For each $z\in V$, we may also assume $v_J(z+c)<m_J$. Otherwise assign $J:z+c$, $D:a+r$, $H:Q$, and $R:\{h\}$. These packets are disjoint, all four agents reach their caps by (X1), and every target has size at most two. Corollary 5 again applies.

Now try the complete partition

$$
D:W,\qquad R:V+c,\qquad H,J:\{h\},Q,
\tag{X5}
$$

where $H,J$ divide the last two packets as in Lemma V, both at their caps. Agent $D$ strictly improves by (X1); agent $R$ strictly improves by positivity. We check every target with more than two goods.

* For $W$, each deletion is a pair in $B_D\cup L_J$. Agent $R$ accepts it even at $u_R$, and agent $J$ accepts it at $m_J$, by Lemma V(1). Agent $H$ accepts the whole $W$ by (X3).
* For $V+c$, the deletion $V$ is affordable to $D$ by (X1), to $H$ by Lemma V(3), and to $J$ by $v_J(V)<m_J$. Its other two deletions are $z+c$, with $z\in V$. Agent $H$ accepts them by (X4) and $v_H(z+p)\le v_H(h)$ from Lemma V(3). Agent $J$ accepts them by the preceding paragraph.

The remaining targets are $\{h\}$ and $Q$. Deleting from the singleton leaves the empty set. Each deletion from $Q$ leaves a good from an old nonsingleton or the pool, and hence is affordable at $u_R$ and at every other holder's cap. The only unchecked inequalities in (X5) are therefore

$$
v_D(W)\ge v_D(z+c)\qquad(z\in V).
\tag{X6}
$$

If both hold, (X5) is complete EFX. If either fails, choose such a $z$ and instead assign

$$
D:z+c,\qquad R:\{h\},\qquad H:Q,\qquad J:W.
\tag{X7}
$$

The other good of $V$ is unallocated. These four packets are disjoint. Agent $D$ reaches its cap because $v_D(z+c)>v_D(W)>u_D\ge m_D$; agent $J$ reaches its cap by (X2), and $R,H$ reach theirs on their favourite $h$ and witnessed offer $Q$, respectively. For the only triple $W$, agent $D$ accepts even the whole target by the strict failure of (X6), agent $H$ accepts it by (X3), and agent $R$ accepts all three pair deletions by Lemma V(1) and $v_R(h)>u_R$. Every other target has at most two goods, so all its deletions are affordable at the four caps. This is partial EFX with all four agents capped. Corollary 5 completes it. $\square$

Theorem X repairs the exact unfinished comparison saved in the original restart notes. No ordering of $c$ within $F$ is assumed: the lower good remains the one determined by the chosen offer. The one-edge paths are completed separately by [SE12](case-nine-singleton-completion.md), [PC4–PC5](case-nine-pair-cuts.md) and [PC12](case-nine-pair-source-endpoint.md). Thus no Case 9 path orientation remains open.
