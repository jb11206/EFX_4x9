# Obtaining two agents at their favourite-good values

For agent $i$ write $m_i=\max_g v_i(g)$ and say a bundle reaches its cap when its value is at least $m_i$. Call a nonempty packet *safe at the caps* if $d_i(P)=\max_{z\in P}v_i(P\setminus\{z\})\le m_i$ for every $i$; set $d_i(\varnothing)=0$. We work on positive profiles as in the [initial reduction](reduction.md).

**Lemma N (a choice between two acceptable packets).** Suppose all four agents have a common favourite $k$. Let $P,Q,L$ be disjoint packets outside $k$, all safe at the caps. An agent $i$ can reach its cap on either $P$ or $Q$. If some other agent $c$ has

$$
v_c(L)\ge\max\{d_c(P),d_c(Q)\},
$$

there is a partial EFX allocation with at least two agents at their caps.

**Proof.** For each $j\ne i$ put $t_j=\max\{v_j(P),v_j(Q)\}$. If some such agent values $L$ above $t_j$, choose $Z\subseteq L$ inclusion-minimal subject to beating one of these three thresholds. Give it to a witness $j$. Let either of the two remaining agents other than $i,j$ choose its preferred packet from $P,Q$, give $i$ the other packet, and give the last agent $k$. The witness values $Z$ above both $P,Q$. The chooser can afford every deletion from $Z$ by minimality and accepts the other packet by preference. The two capped holders accept deletions from $P,Q,Z$; for $Z$ this follows from $Z\subseteq L$ and cap-safety of $L$. Every deletion from $k$ is empty.

Otherwise each $t_j\ge v_j(L)$. Give $c$ the whole packet $L$, let another agent distinct from $i,c$ choose its preferred packet from $P,Q$, give $i$ the other, and give the fourth agent $k$. The bound in the statement makes $c$'s deletion tests hold, the chooser values its bundle at least at the whole $L$, and both capped holders accept the three packets. $\square$

In particular, if three disjoint packets outside the common favourite are safe at the caps and each reaches some agent's cap, at least two agents can be capped in a partial EFX allocation. If the packets have three distinct representatives who reach their caps, assign them and give $k$ to the fourth agent. If no such choice exists, some agent $i$ reaches its cap on two packets $P,Q$; otherwise their nonempty sets of possible representatives would be pairwise disjoint. If the third packet $L$ reaches the cap of another agent $c$, its value to $c$ covers $d_c(P),d_c(Q)$ and Lemma N applies. If only $i$ reaches its cap there, all three packets reach $i$'s cap. Select another agent $c$ and name its favourite of the three packets $L$. The other two can serve as $P,Q$ in Lemma N.

**Theorem O.** For four agents with positive additive valuations on any nonempty finite set of goods, either a complete EFX allocation exists or a partial EFX allocation has at least two agents at their caps.

**Proof.** If two agents can take distinct favourite goods, give them those two singletons and leave the other bundles empty. This is partial EFX. Otherwise all agents have the same unique favourite $k$. Give $k$ to agent 0. Use the bounded-charity route's [three-agent theorem](three-agent-lemma.md) to divide the remaining goods completely among agents 1, 2 and 3, obtaining $Y_1,Y_2,Y_3$. All deletion comparisons between these three agents hold.

Call an old packet $Y_j$ bad if it fails cap-safety for any of the four observers. For each bad packet select a proper subset whose value exceeds some cap. Inside this subset choose $Z_j$ inclusion-minimal subject to reaching any cap. Then $Z_j$ is safe at the caps, reaches at least one cap, and is a proper subset of $Y_j$. Every other original holder $i\in\{1,2,3\}\setminus\{j\}$ can afford the entire $Z_j$ at $v_i(Y_i)$: the proper subset is contained in an actual one-good deletion from a rival bundle in the three-agent division.

If there are no bad packets, agent 0 accepts all residual deletions at $k$ and the original allocation is complete EFX. If all three are bad, use the three cap-safe packets $Z_1,Z_2,Z_3$ in the consequence of Lemma N.

If just $Y_s$ is bad, first suppose $Z_s$ reaches the cap of agent 0 or agent $s$. Give $Z_s$ to that agent, $k$ to the other, and keep the other two original bundles in place. Both capped holders accept the unchanged packets by cap-safety. The unchanged holders can afford the whole $Z_s$ and accept one another by the original division. Otherwise let another original holder $i$ reach its cap on $Z_s$. Its unchanged packet $Y_i$ reaches its cap as well, since it can afford the whole $Z_s$. Write $c$ for the remaining original holder. Apply Lemma N to $P=Z_s$, $Q=Y_i$, $L=Y_c$. Both unchanged packets are safe at the caps and $c$'s original utility covers deletions from $P,Q$.

Finally suppose exactly two packets are bad, say $Y_1,Y_2$, and put $L=Y_3$. If $L$ reaches any cap, the three cap-safe packets $Z_1,Z_2,L$ all reach caps, which was handled above. Otherwise agent 3 cannot reach its cap on either $Z_1$ or $Z_2$, since $v_3(L)$ bounds both of their entire values. If two distinct members of $\{0,1,2\}$ can reach their caps on the respective $Z_1,Z_2$, allocate them those packets, give $k$ to the remaining member, and leave $L$ with agent 3. All tests hold by cap-safety and agent 3's two bounds. Otherwise both packets reach the cap of the same agent $i\ne3$. Use Lemma N with $P=Z_1$, $Q=Z_2$, $L=Y_3$, and $c=3$. This exhausts the possibilities. $\square$

In particular, if the maximizer of [potential (6)](two-singletons.md) has only one capped agent, the original profile admits a complete EFX allocation. Thus any remaining incomplete obstruction in Cases 2 and 6 must have **at least two** capped agents. The theorem uses the three-agent result of the bounded-charity route and does not depend on a solver certificate.
