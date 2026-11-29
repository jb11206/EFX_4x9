# Two singleton holders

Write $m_i=\max_{g\in M}v_i(g)$ and say that an agent is *at its cap* if its own bundle is worth at least $m_i$. A packet $Q$ has affordable deletions at the caps if every agent $i$ values every one-good deletion of $Q$ at most at $m_i$. For a nonempty packet $Q$, write $d_i(Q)=\max_{g\in Q}v_i(Q\setminus\{g\})$.

**Lemma D (two pairs of agents with common favourites).** Partition the agents into two pairs $I,J$. Let $h,k$ be distinct goods such that $h$ is a favourite good of both members of $I$ and $k$ is a favourite good of both members of $J$. Split the other seven goods into nonempty packets $Q,W$. Assume the following.

1. $Q$ has affordable deletions at the caps.
2. Some member of $J$ values $Q$ at least at its cap.
3. Some member $j_0\in J$ has $v_{j_0}(W)\ge d_{j_0}(Q)$.

Then there is a complete EFX allocation or a partial EFX allocation with at least three agents at their caps.

**Proof.** First suppose some agent values $W$ at least at its cap. Choose $Z\subseteq W$ inclusion-minimal subject to attaining some agent's cap. Every proper subset of $Z$ lies below every cap. If a member of $I$ attains its cap with $Z$, give it $Z$ and give its partner $h$. Give $Q$ to a member of $J$ attaining its cap with $Q$ and give its partner $k$. All four reach their caps. The two nonsingleton packets have affordable deletions there.

In the other possibility, $Z$ attains the cap of a member of $J$. Let one member of $I$ choose its preferred packet from $Q,Z$ and give $h$ to the other. The packet left over attains the cap of at least one member of $J$, whichever packet the chooser took. Give it to such a member and give $k$ to its partner. The three capped agents accept every deletion. The chooser accepts the only rival packet that could be a nonsingleton, since it chose first. This is partial EFX.

Now suppose $v_i(W)<m_i$ for all four agents. Anyone receiving $h$ or $k$ as their favourite, or receiving an acceptable $Q$, then accepts all of $W$. If some $i\in I$ has $v_i(W)\ge d_i(Q)$, give it $W$, give its partner $h$, and give $Q,k$ to $J$ with $Q$ going to a member that reaches its cap. This is complete EFX. Otherwise give $Q$ to any $i\in I$ and $h$ to its partner. This recipient strictly prefers $Q$ to $W$ since $v_i(W)<d_i(Q)\le v_i(Q)$. Give $W$ to $j_0$ and $k$ to its partner. The holder of $W$ accepts every deletion from $Q$ by hypothesis 3. This too is complete EFX. $\square$

For the terminal arguments we may maximize the following triple lexicographically over all partial EFX allocations:

$$
\left(\#\{i:v_i(B_i)\ge m_i\},\
      \sum_i\min(v_i(B_i),m_i),\
      \sum_i v_i(B_i)\right).                                      \tag{6}
$$

A strict Pareto improvement strictly increases (6). The transfers in [Theorem 13 and Lemma 14](proof.md) either complete the allocation or increase a deficient agent's capped utility without decreasing any other capped utility. They therefore retain their force for (6).

**Proposition E (disjoint edges in Cases 2 and 6).** If a maximizer of (6) in either of these rows has two positive-length paths in its source cycle, the profile admits a complete EFX allocation.

**Proof.** Such a cycle uses the four vertices. The graph has disjoint edges $A\to a$ and $B\to b$, each ending in a singleton, and $b$ witnesses a globally minimal offer $Q=U_A+p$ from $A$'s bundle. Let $a,b$ hold $h,k$ respectively. Every good outside these two singletons is individually worth at most the old utility to every agent. The absence of cross edges says that $A,a$ do not envy $k$, and $B,b$ do not envy $h$. Thus $h$ is a favourite of both $A,a$ and $k$ a favourite of both $B,b$. Exactly $a,b$ reach their caps, since each source strictly envies its singleton.

Apply Lemma D with $I=\{A,a\}$ and $J=\{B,b\}$. Every deletion of $Q$ is affordable at the old utilities by minimality. Here those utilities are at most the caps: the two source utilities are strictly below their caps and the two singleton utilities equal their caps. Moreover $b$ values $Q$ strictly above $k$. The remaining packet $W=M\setminus(\{h,k\}\cup Q)$ contains the whole old bundle of $B$, so $v_B(W)\ge u_B\ge d_B(Q)$. All three hypotheses hold. A partial allocation with at least three agents at their caps would strictly increase the first coordinate of (6), while a complete allocation proves the desired existence directly. $\square$

Thus in both two-singleton rows a remaining obstruction must have a cycle with exactly one positive path, subject also to the restrictions on its mixed bundle in [Section 3](proof.md). If three agents are at their caps, the envy graph of such a state is particularly restricted. Both singleton bundles have an incoming edge, and only a deficient agent can strictly envy any singleton. The deficient agent is therefore a source with edges to both singleton holders, and the other source is isolated. No agent can have an edge to either of the two source bundles.

**Proposition F (one deficient agent).** Suppose exactly three agents are at their caps in Case 2 or 6. Write $D$ for the deficient source, $J$ for the isolated source, and $H,K$ for the holders of singletons $h,k$. Choose an offer $C_J=U_J+p$ from $J$. If $D$ witnesses it, Corollary 8 applies. Otherwise name the singleton holders so that $H$ witnesses it. The case is closed whenever $J$ has a favourite good different from $k$. When $k$ is its unique favourite, the following proof gives further necessary conditions.

**Proof.** Agent $J$ must witness the offer $C_D=U_D+p$, since every other vertex is reachable from $D$. Write $L_J=B_J\setminus U_J$ and put

$$
Q=C_J,\qquad V=U_D+L_J .
$$

These packets are disjoint. Agent $J$ values $V$ strictly above its old bundle, since it witnesses $U_D+p$ and values $L_J$ at least at $p$. Agent $H$ values $V$ strictly below $u_H$: it values $L_J$ below $p$ because it witnesses $Q$ and did not envy $B_J$, and it values $C_D$ at most at $u_H$ by reachability. Every deletion from $Q$ is affordable at the old utilities.

If none of $D,H,K$ values $V$ above its old utility, give $V$ to $J$, $Q$ to $H$, $h$ to $D$, and keep $k$ with $K$. This is a strict Pareto improvement. Otherwise choose $Z\subseteq V$ inclusion-minimal subject to being worth strictly more than the old utility to at least one of $D,H,K$. Every deletion from $Z$ is affordable at their old utilities. Its witness is $D$ or $K$ since $H$ does not envy $V$.

For any one of $D,H,K$ receiving a packet that beats its old utility, the two other agents in this group can take the two singletons. If $D$ receives the packet, the old singleton owners keep their goods. If either singleton owner receives it, $D$ takes that owner's good, which it strictly envies. In every case $D$ improves, and both $H,K$ remain at their caps. Assign $J$ its preferred packet from $Q,Z$, and use the remaining packet in this rule. If that preferred packet attains $m_J$, the assignment increases (6). Indeed $J$ accepts the other packet by preference, and every other holder accepts the deletions from both packets at its old utility.

It remains that $v_J(Q),v_J(Z)<m_J$. If $J$ has a favourite $g$ outside $\{h,k\}$, give it $g$. Use whichever of $Q,Z$ avoids $g$, with its own witness and the two singletons as above. Agent $J$ values even the entire chosen packet below $g$, and all other agents accept deletions from that packet. This again increases (6).

If $J$ has $h$ as a favourite, give $J$ the singleton $h$ and give $H$ the packet $Q$. Use $Z$ for its witness among $D,K$, and give $k$ to the other of these two agents. Both packets are worth less than $m_J$ to $J$, and their deletions are affordable to the other three. The same improvement follows.

Finally suppose $J$ has the unique favourite $k$. Give $J$ that good. If $K$ witnesses $Z$, give $K$ the packet $Z$, $H$ the packet $Q$ and $D$ the good $h$. If $D$ witnesses $Z$ and $K$ witnesses $Q$, give $D$ the packet $Z$, $K$ the packet $Q$ and $H$ the good $h$. If $D$ witnesses $Z$ and $h$ is also a favourite of $K$, instead give $D$ the packet $Z$, $H$ the packet $Q$ and $K$ the good $h$. Each assignment passes the same deletion tests and increases (6).

Thus a surviving profile requires all the following: $J$'s unique favourite is $k$; $K$ values $h$ strictly below $k$; $K$ does not witness $Q$; and every inclusion-minimal $Z$ as above is witnessed only by $D$ and satisfies $v_J(Z)<m_J$. It also requires $v_J(Q)<m_J$. These are necessary conditions for the subsequent complete arguments [TS8–TS14](README.md); they are not an outstanding obligation in the completed proof. $\square$

**Lemma G (removing a lower good).** In the surviving branch of Proposition F, $v_J(B_D)<m_J$ and every $f\in L_J$ satisfies $v_J(B_J-f)<m_J$.

**Proof.** If $B_D$ attains $m_J$, give it to $J$, give $H$ its offer $Q$, give $D$ the singleton $h$, and keep $k$ with $K$. Every observer of $B_D$ meets its old utility, and $J$ values the entire $Q$ below $m_J$. This increases (6).

Suppose instead $v_J(B_J-f)\ge m_J$ for some $f\in L_J$. Choose $T\subseteq B_D+f$ inclusion-minimal among the sets some member of $D,H,K$ values strictly above its old utility. Such a set exists since $D$ values the whole enlargement strictly above its own bundle. Give $T$ to a witness and distribute $h,k$ to the other two by the singleton assignment in Proposition F. If $J$ accepts the deletions from $T$ while holding $B_J-f$, give it $B_J-f$. The other agents accept that subset of the old source bundle and all deletions from $T$. The capped utilities of $H,K,J$ are preserved and $D$ strictly improves.

Otherwise $J$ values a proper subset $T'$ of $T$ above $v_J(B_J-f)\ge m_J$. Give $T'$ to $J$, $Q$ to $H$, $h$ to $D$, and $k$ to $K$. The packets $T',Q$ are disjoint because $f\in L_J$. Every proper subset of $T$ was affordable to $D,H,K$ by minimality. Agent $J$ values even $Q$ below $m_J$, so all deletion tests pass. Again (6) increases. $\square$

**Proposition L (number of capped agents).** If at least three different agents can take distinct favourite goods, a maximizer of (6) already has at least three capped agents: simply give them those singletons and leave the fourth bundle empty. In Cases 2 and 6 the same conclusion, or a complete allocation, follows when the agents have unique favourites and split into two pairs with distinct common favourites.

**Proof of the two-pair assertion.** Work at a surviving state with at most two capped agents. A deficient agent must have a favourite among the two old singleton goods, since every other good is individually affordable at its old utility. At least one singleton holder is at its cap: if both were below their caps they would strictly envy each other, a directed cycle. We can restrict attention to a cycle with one positive path by Corollary 8 and Proposition E.

If both singleton holders are capped, the two favourite goods are their old singletons $h,k$ and both sources are deficient. The endpoint of the positive path is one of the singleton holders, say the holder of $h$. It witnesses an offer $Q$ from the trivial-path source $J$. Agent $J$ cannot favour $h$, since then it would strictly envy $h$ and reach its own witness. The two-pair assumption now forces the other source to favour $h$. Apply Lemma D with the $h$-pair as the group receiving $Q$ (interchange the names of the two favourite goods in that lemma). Every old utility is at most its cap, so all deletions from $Q$ are affordable there. The complement of $Q$ outside the singleton goods contains the whole old bundle of the other source, which can therefore afford its deletions. This gives the claimed completion or a third capped agent.

Suppose just one singleton holder is capped. The two singleton holders favour the same good $k$, the one held by the capped agent: the deficient singleton holder can only envy the other singleton. Both sources must therefore have the other favourite good $h$. If both sources are deficient, $h$ must be the other old singleton. Both sources reach its holder, and through that holder also reach the owner of $k$. Corollary 8 handles this graph.

Otherwise one source $J$ is capped and the other $D$ is deficient, since a source starting a positive path to a singleton strictly envies a singleton. The favourite of $D$ identifies $h$ as the other old singleton. The capped source $J$ is isolated: the only targets with incoming edges are singletons. Thus $J$ witnesses an offer $C_D$ from $D$, since all other vertices are reachable from $D$. Choose a subset $Q$ of $B_J$ inclusion-minimal subject to attaining $m_J$ for $J$. All its deletions are affordable at every cap: for $J$ this follows by minimality, and for the others the unenvied source $B_J$ was affordable at their old utilities, all at most their caps. The complement of $Q$ outside $h,k$ contains $C_D$, valued strictly above $u_J$ by $J$. Apply Lemma D with the two sources as the group receiving $Q$. This concludes the proof. $\square$

**Theorem P (both singleton holders on one path).** In either Case 2 or Case 6, suppose a source cycle has the positive path $D\to K\to H$ and the trivial source $J$. Write $k,h$ for the old singleton goods of $K,H$. At a maximizer of (6) the profile admits a complete EFX allocation.

**Proof.** Agent $J$ is isolated: neither old source can have an incoming edge, and reaching $K$ or $H$ would let $J$ reach its own offer's witness $H$. In particular $J$ is at its cap, since it envies neither singleton and all other goods are individually affordable. The good $h$ is a favourite of both $K,H$: $K$ envies $h$ and $H$ cannot envy $k$ in the acyclic graph. Agent $D$ is deficient, since it envies $k$. The only agents at their caps are $J,H$.

Write $Q=U_J+p$ for the offer witnessed by $H$ and $C_D=U_D+p$ for an offer from $D$, necessarily witnessed by $J$. Set $V=U_D+L_J$ as in Proposition F. It is disjoint from $Q$. Agent $J$ values $V$ above its old utility since it values $L_J$ at least at $p$ and witnesses $C_D$. Agent $H$ values $V$ below its old utility since it values $L_J$ below $p$ and cannot witness $C_D$.

For any of $D,K,H$ that receives a packet worth strictly more than its old utility, assign $h,k$ to the other two as follows. If the recipient is $D$, keep both old singleton holders in place. If it is $K$, give $D$ the singleton $k$ and leave $h$ with $H$. If it is $H$, give $D$ the singleton $k$ and $K$ the singleton $h$. In each case $D$ strictly improves, $K,H$ weakly improve, and no singleton has a nonempty deletion.

If none of $D,K,H$ envies $V$, give it to $J$ and use $Q$ for its witness $H$ with this rule. This strictly Pareto improves. Otherwise choose $Z\subseteq V$ inclusion-minimal subject to beating an old utility of $D,K,H$. The two packets $Q,Z$ are disjoint and all three agents can afford every deletion from both at their old utilities. The witness of $Z$ is $D$ or $K$. If $J$'s preferred packet of $Q,Z$ reaches its cap, give it that packet and use the other packet for its own witness with the singleton assignment just described. Agent $J$ accepts the other packet by preference; its capped utility is preserved. This increases (6).

Now both packets have value strictly below $m_J$ to $J$. If $J$'s favourite is outside $\{h,k\}$, give it that good. At least one of $Q,Z$ avoids the good. Use that packet with its witness and the singleton assignment. If $J$ favours $h$, give it $h$, give $H$ the packet $Q$, and give $Z$ to its witness among $D,K$. Give $k$ to the other of these two. Agent $D$ strictly improves on $Z$ or $k$, and $K,H$ weakly improve. Agent $J$ accepts both packets at its cap and the other three accept deletions by construction.

Finally suppose $J$ favours $k$. If $D$ also favours $k$, apply Lemma D with the two groups $\{H,K\}$ and $\{J,D\}$, whose common favourites are $h,k$. The packet for $\{J,D\}$ is an inclusion-minimal subset of $B_J$ attaining $m_J$ for $J$. Its deletions are affordable to $J$ at its cap by minimality and to all others because $B_J$ was unenvied and their old utilities are at most their caps. Its complement outside $h,k$ contains $C_D$, which $J$ values above $u_J$. Lemma D yields a completion or three capped agents, a contradiction to (6). This argument permits tied favourites. Otherwise $D$ favours $h$, since a deficient agent's favourite must be one of the two singletons. Give $k$ to $J$ and $Q$ to $H$. If $D$ witnesses $Z$, give it $Z$ and give $K$ its favourite $h$. If $K$ witnesses $Z$, give it $Z$ and give $D$ its favourite $h$. In both alternatives $D$ strictly improves, the other three preserve or improve their capped utilities, and all comparisons with the two residual packets hold at the guaranteed utilities. This proves the assertion. $\square$

## The remaining one-edge paths

**Proposition Q.** For the reduction on profiles with unique favourites, a surviving one-edge path in Case 2 or 6 has the following form. Write $D\to H$ for that edge, $h$ for its singleton, $J$ for the other source and $K$ for the holder of the other singleton $k$.

1. Agent $D$ reaches both singleton holders. Agent $K$ is a sink and shares its favourite $k$ with $J$. Every favourite is $h$ or $k$.
2. Every minimal offer from $D$ has $J$ as its sole witness. Every minimal offer from $J$ has $H$ as its sole witness.
3. Fix any such offers $U_D+p,U_J+p$. Every globally minimal envied subset of $U_D+L_J$ has only $D$ as a witness.

**Proof.** If $K$ envied $H$, then $J$ could not reach $K$ because $H$ witnesses an offer from $J$. The nonsource $K$ would have to receive an edge from $D$. This would give the length-two path of Theorem P to $H$. Thus $K$ has no outgoing edge, and its singleton $k$ is its favourite. If some nonsource witnesses a minimal offer from $D$, it must be $K$, reached exclusively from $J$. Together with the witness $H$ reached exclusively from $D$, this gives two positive paths and Proposition E applies. Hence only $J$ witnesses offers from $D$. A witness $D$ of any offer from $J$ would give a direct cycle, so its witnesses can only be $H,K$.

If $J$ is deficient, it must favour $k$ and point to $K$, since it cannot reach $H$. Thus $K$ cannot witness any offer from $J$. If $H$ envied $K$ as well, then only $K$ would be at its cap, contrary to [Theorem O](two-capped-agents.md). Consequently $H,K$ are both at their caps. Were $D$ to favour $h$, the two pairs $\{D,H\}$ and $\{J,K\}$ would have distinct common favourites, and Proposition L would give a completion or a third capped agent. Thus $D$ favours $k$ and also reaches $K$. Since $J$ reaches $K$, any minimal envied subset of $U_D+L_J$ witnessed by $K$ yields the first two-path promotion of Lemma 7 with source $J$. Agent $H$ values the entire mixed packet below $u_H$ by the endpoint inequality in Section 3. Only $D$ can witness a globally minimal subset there.

If $J$ is capped, it is isolated: its only possible targets are singletons. Therefore $D$ reaches both singleton holders. If $H,K$ are both capped, Proposition F forces $J$'s unique favourite to be $k$. It also rules out $K$ as a witness of a globally minimal envied subset in $U_D+L_J$, by applying its proof to that subset (a witness at $J$ would already allow Lemma 7). If $K$ witnessed any offer from $J$, apply Proposition F with $K$ as the endpoint instead. Its required unique favourite for $J$ would then be $h$, a contradiction.

The remaining graph has $H\to K$ and $J$ isolated. Any offer from $J$ witnessed by $K$ would give the length-two path $D\to H\to K$ of Theorem P. Fix $Q=U_J+p$ witnessed by $H$. Put $V=U_D+L_J$; as in Proposition F, $J$ values $V$ above $u_J$ and $H$ below $u_H$. If none of $D,H,K$ envies $V$, give $J$ that packet, $H$ the offer $Q$, $D$ the good $h$, and $K$ its old $k$. Otherwise choose $Z\subseteq V$ inclusion-minimal for strict envy by $D,H,K$. Its witness is $D$ or $K$. Whichever of $Q,Z$ is assigned to its witness, promote along the original path from $D$ to that witness, using only the two old singleton bundles for preceding vertices and keeping every off-path singleton in place. In particular a witness $K$ uses $h$ for $D$ and $k$ for $H$. Every such promotion strictly improves $D$ and weakly improves $H,K$.

If $J$ can reach its cap on its preferred packet of $Q,Z$, give it that packet and promote with the other. If it has a favourite outside $\{h,k\}$ and values both packets below its cap, give it that good and promote with a packet avoiding it. These moves increase (6); minimality and the old inequalities cover all deletions as in Theorem P. If $J$ favours $h$ and both packets lie below its cap, give $J$ the singleton $h$ and $H$ the packet $Q$. When $D$ witnesses $Z$, give it $Z$ and keep $k$ with $K$. When $K$ witnesses $Z$ and $D$ envies $k$, give $K$ the packet $Z$ and $D$ the singleton $k$. If $D$ does not envy $k$, then $D,J$ favour $h$ and $H,K$ favour $k$; the two-pair argument with a trimmed $B_J$ at the end of Theorem P applies since just $J,K$ are at their caps. Thus $J$ must favour $k$. If $K$ witnesses $Z$, give $J$ the singleton $k$, $K$ the packet $Z$, $H$ the packet $Q$ and $D$ its envied good $h$. Again (6) increases. This rules out $K$ as a witness of any globally minimal envied subset of $V$: choose that subset as $Z$ if it has such a witness. A witness at $J$ would allow Lemma 7, and $H$ does not envy $V$. These arguments establish all the assertions. $\square$

The reduction to unique favourites uses only density and closedness for **complete** allocations, as stated in [the initial reduction](reduction.md). The proposition restricts where to seek the missing general construction; a completion for the remaining profiles is still required.
