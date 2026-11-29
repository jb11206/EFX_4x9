# Hand arguments for the terminal allocations

**Complete theorem:** all nine cases are closed. [Theorem 30](#7-the-complete-theorem) assembles the proof for arbitrary nonnegative additive valuations and every physical deletion.

Use the positive nine-good instance in the [bounded-charity reduction](reduction.md). Write $u_i=v_i(B_i)$ for the old utility. An expression such as $U+p$ denotes adjoining the labelled good $p$ to the set $U$. Call a set *safe* if $v_i(S\setminus\{h\})\le u_i$ for every agent $i$ and every $h\in S$. Every old bundle is safe, including for its own holder. Any subset of an old bundle is safe by monotonicity. A single good from any old nonsingleton has value at most $u_i$ to every $i$, since it survives deletion of a different good. Each pool good also has this bound, since $v_i(P)\le u_i$. Consequently **any pair of goods taken from old nonsingletons or the pool is safe**, even when the two goods came from different bundles.

Write $m_i=\max_g v_i(g)$. Among partial EFX allocations first maximize the number of agents whose utility reaches $m_i$, then $\sum_i\min\{v_i(B_i),m_i\}$, then $\sum_i v_i(B_i)$. Every strict Pareto improvement increases this ordered potential, so the allocation admits none of the original updates. In Theorem 13 and Lemma 14 an agent can lose utility while staying above $m_i$ and another strictly improves from below $m_i$. Those moves preserve or increase the count and strictly increase the capped sum. The separate fixed-priority test in Lemma 10 can be used here when its particular move increases this ordered potential. [Extremum (6) and the two-singleton argument](two-singletons.md)

## 1. A cycle with one pool good

The upper and lower parts used here follow the construction in Sections A.3–A.4 of the route's [three-agent appendix](three-agent-lemma.md). The arguments below use global inclusion-minimality of each offer and the number of goods in the parts.

Fix $p\in P$. For each source $s$, choose an inclusion-minimal envied subset $C_s$ of $B_s\cup\{p\}$ and a witness for it. Such a set exists because $s$ strictly prefers the enlargement to $B_s$. All proper subsets of $C_s$ are worth at most $u_i$ to every $i$. Moreover,

$$
C_s=U_s\cup\{p\},\qquad
\varnothing\ne U_s\subsetneq B_s,\qquad L_s=B_s\setminus U_s .
$$

Indeed, the source bundle is unenvied, and $p$ alone is unenvied. If $C_s=B_s\cup\{p\}$, the whole enlargement is safe and adding $p$ to $s$ is an available update. At a terminal state every agent $t$ reachable from $s$, including $s$ itself, satisfies $v_t(C_s)\le u_t$. Otherwise the single-source path update in the reduction promotes this witness. In particular,

$$
v_s(L_s)\ge v_s(p).
\tag{1}
$$

There is a cycle of distinct sources $s_0,\ldots,s_{k-1}$ with paths $s_j\leadsto t_j$ such that $t_j$ witnesses $C_{s_{j-1}}$ (indices modulo $k$). To see this, map each source to a source reaching its chosen witness, then take a directed cycle of this map. The witnesses on the cycle are distinct. Choose a shortest cycle among all such choices of reaching sources, witnesses and paths for this $p$. Two paths cannot meet. If they meet, exchange the suffixes after a common vertex. The two arcs between those paths in cyclic order become two shorter cycles, retaining the witness of each offered set. The length-one path update excludes $k=1$.

**Lemma 1 (rotation of pair sources).** Suppose all sources on such a cycle hold pairs and at most one path has positive length. Then there is a strict Pareto improvement preserving partial EFX.

**Proof.** Each $U_s$ and $L_s$ is a singleton. If $s_j=t_j$, give this agent $U_{s_{j-1}}\cup L_{s_j}$. By (1) it values this pair at least as highly as the offered $C_{s_{j-1}}$, which beats $u_{t_j}$. On the one positive-length path, if present, give each vertex before the endpoint its successor's old bundle and give the endpoint $U_{s_{j-1}}\cup\{p\}$. Every path participant strictly improves. All off-path agents keep their bundles. Each upper part is used exactly once. The lower part at the start of the positive-length path returns to the pool. If every path has length zero, $p$ stays in the pool. These assignments are disjoint. The new targets are old bundles and pairs of individually bounded goods, so all are safe. $\square$

**Corollary 2 (Cases 1, 4 and 5).** In Cases 1 and 4 there are three pair sources and only one other vertex. In Case 5 all four vertices are pair sources. The disjoint paths in Lemma 1 can use at most one nonsource in the first two cases and none in the last. This proves a strict improvement for every graph in all three rows. In Case 1 the second pool good can stay unallocated throughout this move.

**Corollary 3 (Cases 3 and 8).** When the only sources are two pair holders $A,B$, Lemma 1 applies unless the graph consists of two disjoint edges $A\to a$, $B\to b$, and only $b$ can witness a minimal set from $B_A+p$ while only $a$ can witness one from $B_B+p$.

**Proof.** Each source's witnesses are unreachable from that source and reachable from the other. A witness that is the other source gives a cycle with a trivial path. If neither offer has such a witness, the two offers require different nonsources, each reachable exclusively from the opposite source. There are exactly two nonsources. A path from its source to either exclusive vertex must go directly there, since it cannot pass through the other exclusive vertex or another source. Any further edge would give one of the exclusive vertices another ancestor or put an incoming edge into a source. This proves the assertion. $\square$

## 2. Four disjoint acceptable pairs

**Theorem 4.** Suppose there are four disjoint pairs $B_i$ with

$$
v_i(B_i)\ge m_i,\qquad m_i=\max_{g\in M}v_i(g).
$$

Then the nine goods have a complete EFX allocation. In particular this closes Cases 3, 4 and 5 from the given state itself.

**Proof.** Choose any fixed priority order of the agents. Among all such four-pair allocations, take a lexicographic maximum of the utilities in that order. Denote its unused good by $p$. Every pair target is safe. An envy cycle would rotate to a strict Pareto improvement in this same family. Also, for each $i$, both items of $B_i$ are worth at least $v_i(p)$ to $i$. Otherwise replace its cheaper item by $p$, improving that agent and retaining four acceptable pairs.

If a source can take $p$ while preserving EFX, we are done. Otherwise, at every source $s$ some pair $\{x_s,p\}$ in its enlargement beats a rival's old utility. The old source pair is unenvied, and singletons are bounded by $m_i$. Each such offered pair is therefore minimal. A reachable witness yields the original single-path update entirely within the four-pair family. The proof of Lemma 1, also entirely within this family, rules out any witness cycle with at most one positive-length path. With just one source all vertices are reachable. With three or four sources at most one path has positive length. Thus Corollary 3 leaves two disjoint edges $A\to a$, $B\to b$, with $b$ witnessing $\{x_A,p\}$ and $a$ witnessing $\{x_B,p\}$.

Orient the names so that the first-priority agent is either $A$ or $b$; exchanging $(A,a)$ with $(B,b)$ accomplishes this for every choice of first agent. Give $A$ the pair $B_a$, and give $b$ the pair $\{x_A,p\}$. Both agents improve strictly. Let $a$ choose its preferred whole pair $H$ from $B_B,B_b$, and give the other to $B$. Agent $B$ weakly improves because it envied $B_b$. These four pairs are disjoint.

It remains to prove $v_a(H)\ge m_a$. Agent $a$ witnesses $\{x_B,p\}$, while $\{x_A,p\}$ cannot beat $u_a$ because $a$ is reachable from $A$. The same reasoning works for *either* good $z\in B_A$, since $\{z,p\}$ is a pair with safe deletions. Thus $v_a(x_B)>v_a(z)$ for both such goods. Moreover,

$$
v_a(x_B)>u_a-v_a(p)\ \ge\ \max_{h\in B_a}v_a(h)\ \ge\ v_a(p),
$$

using the swap observation above. The chosen $H$ has value at least $v_a(B_B)$ and $v_a(B_b)$, so it covers every singleton in those two pairs and $x_B$ itself. The displayed comparisons cover both other pairs and $p$. This proves acceptability for $a$, even if its utility fell. The lexicographic maximum has been contradicted because the first-priority agent strictly improved. A complete allocation must therefore have been available. $\square$

In an old EFX allocation consisting of four pairs, each holder already meets the hypothesis. A good in a rival pair survives deletion of its mate, and the pool is unenvied. The proof also applies to any other terminal row in which the goods can be rearranged into four such pairs.

**Corollary 5.** It also suffices to find a partial EFX allocation, of any bundle sizes, in which each $i$ receives at least $m_i$.

**Proof.** While there is a pool good and a bundle of size less than two, add the good to that bundle. Its deletions leave at most a singleton, which every observer can afford. The recipient's utility weakly increases. If a good still remains when this stops, four bundles of size at least two use at most eight goods, so they are four acceptable pairs. Apply Theorem 4. This argument also works when a value or an improvement from adding a good is zero. $\square$

## 3. Offers from larger sources

**Lemma 6.** In the cycle of Section 1 write $U_{j-1}=U_{s_{j-1}}$ and $L_j=L_{s_j}$. At all but at most one index, suppose there is a subset $D_j\subseteq L_j$ such that

$$
v_{t_j}(U_{j-1}\cup D_j)>u_{t_j}
\quad\text{and}\quad U_{j-1}\cup D_j\text{ is safe.}
$$

Then a strict Pareto improvement is possible. In particular, any trivial path with $|U_{j-1}|=|L_j|=1$ meets these conditions.

**Proof.** Along each path give every nonendpoint its successor's old bundle. Give endpoint $t_j$ the displayed safe set, using $U_{j-1}\cup\{p\}$ at the one exceptional index. This last set is its witnessed minimal offer and hence is safe. Each source supplies its upper part once and supplies at most its own lower part to the endpoint of its path. All unused goods return to the pool. Every changed agent strictly improves. At a trivial path with singleton parts, (1) gives the strict improvement and the pair is safe. $\square$

For Case 7, if the cycle uses the triple source, exactly one of its two parts has two goods. Thus there is just one index where the incoming upper part or the local lower part has two goods. If every path is trivial, or if the only positive-length path is at that index, Lemma 6 gives an improvement. This includes every cycle of sources witnessing each other's offers directly. In Case 9 the same argument applies to a cycle of the two sources with both paths trivial. In Case 2 it applies to such a cycle when the quartet splits $1+3$ or $3+1$. In Case 6 it applies, for example, when both paths are trivial and one triple supplies a two-good upper part while the other supplies a two-good lower part. Those large parts occur at the same index of the two-cycle.

In particular Case 7 is closed whenever all three sources envy the singleton. Its holder is then reachable from every source and cannot witness any source's offer, so a cycle of direct witnesses exists. If exactly two sources envy the singleton, call them $A,B$ and call the remaining source $C$. In the absence of a direct cycle the offer from $C$ must have the singleton holder as a witness: otherwise every source has a source witness and the finite map gives a direct cycle. Offers from $A,B$ have source witnesses. At least one of them, say the offer from $A$, is witnessed by $C$, since otherwise $A$ and $B$ witness each other. Use the cycle on $A,C$, with $A$ taking the singleton holder's bundle along its one-edge path. This leaves an unresolved branch only if this cycle includes the triple and the two-good part occurs at the trivial junction at $C$. This argument also permits interchanging $A,B$ when both offers have $C$ as a witness.

**Lemma 7 (two disjoint offers).** Suppose $A,B$ are the only sources. Fix minimal offers $C_A=U_A+p$ and $C_B=U_B+p$, where $+$ denotes disjoint union. Let $D_A,D_B$ be disjoint subsets of $B_A\cup B_B$ such that $D_A$ avoids $U_A$ and $D_B$ avoids $U_B$. If both $D_A$ and $D_B$ are envied at the old utilities, there is a strict Pareto improvement. It also suffices for $D_A$ alone to contain a minimal envied set witnessed by someone reachable from $A$, or for $D_B$ alone to have the corresponding property for $B$.

**Proof.** Every witness of $C_A$ is reachable from $B$ and unreachable from $A$; every witness of $C_B$ has the reverse reachability. If $K_A\subseteq D_A$ is minimal envied with a witness reachable from $A$, use a path from $A$ to that witness and a path from $B$ to a witness of $C_A$. They are disjoint since an intersection would let $A$ reach the witness of $C_A$. Promote along both paths, giving their endpoints $K_A$ and $C_A$. The two sets are disjoint, use only the two old source bundles and $p$, and have safe deletions. Everyone on either path strictly improves. The argument for $D_B$ exchanges the two source names.

Suppose now both sets are envied and neither preceding construction applies. Choose minimal envied $K_A\subseteq D_A$ and $K_B\subseteq D_B$. The witness of $K_A$ is reachable exclusively from $B$, the witness of $K_B$ exclusively from $A$. Take the two paths to these respective witnesses. They are disjoint since meeting would destroy exclusivity. Promote along the paths and give the endpoints their witnessed sets. Disjointness of $D_A,D_B$ makes this assignment feasible. It uses no pool good and strictly improves every path agent. $\square$

**Corollary 8 (direct two-source cycle, all sizes).** In Cases 2, 3, 6, 8 and 9, if each source witnesses an offer from the other, a strict improvement exists for every possible split of their bundles.

**Proof.** Choose the offers they witness. Put $D_A=U_B+L_A$ and $D_B=U_A+L_B$. Agent $A$ prefers $U_B+p$ to $B_A$, and $v_A(L_A)\ge v_A(p)$ by (1), so it envies $D_A$. Agent $B$ envies $D_B$ by the same two inequalities with the source names exchanged. Lemma 7 applies. $\square$

Two consequences narrow the residual obligations. First, in any two-source row, if both nonsources are reachable from both sources, the only possible witnesses of the two minimal offers are the opposite sources. Corollary 8 closes all of these graphs; in Case 9 this includes the full ancestry class $\{0,1\},\{0,1\}$. Second, at an extremal state every agent must value $L_A\cup L_B$ at most its old utility. Indeed, a minimal envied subset of this union avoids *both* $U_A$ and $U_B$. A source reaching its witness supplies the first path in Lemma 7, and the corresponding offer supplies the second. More generally, the lower parts can be distributed arbitrarily between the two upper parts in that lemma.

For Cases 2 and 6 a cycle with two positive-length paths uses all four vertices. Its two witnesses must then be the two singleton holders, each reached exclusively from the opposite source. [Proposition E](two-singletons.md) closes this alternative. For a cycle with one positive path, let $K$ be its source, let $t$ be its endpoint, and let $J$ be the other source. The mixed bundle $U_K+L_J$ beats $u_J$. If it is safe, give it to $J$, promote along the path from $K$, and give $C_J$ to $t$. Otherwise at an extremal state Lemma 7 forces $U_J+L_K$ to be unenvied by everyone. Every minimal envied subset of $U_K+L_J$ must have its witnesses reachable exclusively from $K$. None of them is $t$, since

$$
v_t(U_K+L_J)<v_t(U_K+p)\le u_t.
$$

The strict inequality uses $v_t(C_J)>u_t\ge v_t(B_J)$ and additivity. In particular, the following sizes are necessary for a surviving one-positive-path case. All other splits in these rows give a safe pair at $J$.

| Case | Trivial-path source $J$ | Necessary split |
|---:|---|---|
| 2 | Quartet | Its lower part has at least two goods. |
| 2 | Pair | The quartet's upper part has at least two goods. |
| 6 | Either triple | $|U_K|+3-|U_J|\ge3$. |

### Completion of Cases 2 and 6

The residual sizes just listed are now fully handled by the continuation arguments. [Theorem P](two-singletons.md) closes a path through both singleton holders; Proposition Q gives the witness and reachability restrictions for a single-edge path. In Case 2, [TS8](two-singletons-continuation.md) and [TS10](two-singletons-quartet.md) cover the quartet at the positive-path source, while [TS12–TS13](two-singletons-pair-source.md) cover the pair there. In Case 6, [TS9](two-singletons-continuation.md), [TS11](two-singletons-triple.md), and [TS14](common-pair-offers.md) cover respectively no pair offer at the other source, no pair offer at the positive-path source, and pair offers at both. These alternatives are exhaustive. Together with Corollary 8 and Proposition E, they close both terminal configurations.

## 4. The disjoint-edge graph of Case 8

Write $S\to H$ and $R\to T$ for the edges, where $H$ owns the singleton $h$ and $T$ owns the triple $F$. Use $S_0,R_0$ for the old pairs of agents $S,R$. The only possible witnesses of an offer from $R_0+p$ and $S_0+p$ are respectively $H$ and $T$, by Corollary 3. Write $\{y,p\}$ for an offer witnessed by $H$, and write $r$ for the other good of $R_0$. Then $v_H(p)>v_H(r)$, since $v_H(R_0)\le u_H<v_H(y+p)$. Every $z\in S_0$ satisfies $v_H(z+p)\le u_H$, since $H$ is reachable from $S$ and the deletions of $\{z,p\}$ are safe.

Consider the complete allocation

$$
Y_S=\{h\},\qquad Y_H=\{y,p\},\qquad Y_R=F,\qquad Y_T=D=S_0\cup\{r\}.
$$

Agents $S,H,R$ improve strictly. Agent $H$ accepts every deletion from $D$. Deleting $r$ leaves the unenvied source pair $S_0$. Each other deletion leaves $z+r$, worth less to $H$ than $z+p$, which was just bounded by $u_H$.

**Lemma 9.** This graph has a complete EFX allocation if any of the following holds.

1. Agent $R$ strongly envies $D$ in the displayed allocation.
2. $v_S(h)\ge d_S(D)$ and $v_T(D)\ge\max\{d_T(F),v_T(y),v_T(p)\}$, where $d_i(Z)=\max_{g\in Z}v_i(Z\setminus\{g\})$ for a nonempty bundle $Z$.
3. The two agents $R,T$ each value both $F$ and $D$ at least as highly as their respective favourite single good, and $v_S(h)\ge d_S(D)$.

**Proof.** In part 1 the objection must be to a pair $\{z,r\}\subset D$. Indeed $R$ values $S_0$ at most $u_R<v_R(F)$. Give $R$ the offending pair, give $T$ its old triple $F$, and let $S,H$ keep their displayed bundles. All new targets other than $F$ are singletons or safe pairs. All four agents weakly improve over the old allocation, so the deletions of $F$ are safe as well. Moreover $h$ was the favourite good of $S$, since it envied $h$ and every good outside that singleton was individually bounded by $u_S$. For $H,R,T$ every good had value at most their old utilities: $H$ owned $h$ and neither $R$ nor $T$ envied it. Thus the new partial allocation meets the hypothesis of Corollary 5.

In part 2 we may assume part 1 does not apply. $S,H,R$ accept every deletion of the old triple and the safe pair since they improved. Their only other rival nonsingleton needing a check is $D$, covered for $S$ by hypothesis, for $H$ above and for $R$ by the assumption about part 1. The displayed bound for $T$ is exactly its test against the two rival nonsingletons.

For part 3, keep the bundles of $S,H$ fixed and divide subsets of the two packets $F,D$ between $R,T$. Both packets and their subsets pass the deletion tests of $S,H$. If $R,T$ prefer different packets, give each its preference. If they both weakly prefer one packet $J$, call the other $K$. If either agent is indifferent, each can be given a favourite. Otherwise choose a subset $W\subseteq J$ inclusion-minimal subject to someone among $R,T$ strictly preferring it to $K$. Give $W$ to a witness and $K$ to the other. The witness does not envy $K$; every deletion from $W$ is worth at most $K$ to the other agent. Both receive at least the value of their less preferred original packet, hence at least their respective favourite singleton. This also covers their tests against $\{y,p\}$ and $\{h\}$. The fixed agents already meet their favourite-singleton bounds. Apply Corollary 5. $\square$

**Lemma 10 (choice of two old bundles).** Suppose the envy graph consists of the disjoint edges $A\to a$, $B\to b$. Choose offers $C_A,C_B$ witnessed by $b,a$, respectively. The source sizes may be arbitrary. If

$$
\max\{v_a(B_B),v_a(B_b)\}
\ \ge\ \max\{d_a(B_a),d_a(C_A)\},                       \tag{2}
$$

there is a partial EFX allocation in which $A$ and $b$ strictly improve and $B$ weakly improves. If (2) also holds with $(A,a)$ and $(B,b)$ interchanged, the old state cannot be a lexicographic maximum for any fixed priority order.

**Proof.** Give $A$ the old bundle $B_a$, and give $b$ its offer $C_A$. Let $a$ choose the preferred of $B_B,B_b$, and give $B$ the other. These are disjoint and all are safe against old utilities. Only $a$ could have lost utility. It does not envy $B$ and (2) covers the two other rival targets. For the last assertion, orient the two edges so the first-priority agent is either $A$ or $b$. The strict gain for that agent suffices. One can use a fixed lexicographic maximum over all partial EFX allocations in the reduction, since every Pareto improvement in that reduction strictly increases this potential. $\square$

In the two-disjoint-edge subcases of Cases 2 and 6, the endpoints $a,b$ are singleton holders. If $a$ values $p$ at most as highly as every good in $U_A$, (2) is automatic: $d_a(B_a)=0$ and $d_a(C_A)=v_a(U_A)<v_a(U_B)\le v_a(B_B)$. The strict comparison follows by cancelling $p$ in $v_a(C_B)>u_a\ge v_a(C_A)$. If the corresponding comparison of $p$ with $U_B$ also holds for $b$, Lemma 10 rules out the configuration at a lexicographic maximum.

For the pair sources of Case 8, $d_a(C_A)=\max\{v_a(x),v_a(p)\}$ where $C_A=\{x,p\}$. The other offer $\{y',p\}\subseteq B_B+p$ strictly beats $u_a$ while $v_a(x+p)\le u_a$ by reachability. Thus $v_a(B_B)\ge v_a(y')>v_a(x)$ and only $v_a(p)$ needs to be tested in this term of (2). In particular the two orientations give explicit sufficient bounds

$$
\begin{aligned}
\max\{v_H(R_0),v_H(F)\}&\ge v_H(p),\\
\max\{v_T(S_0),v_T(h)\}&\ge \max\{d_T(F),v_T(p)\}.
\end{aligned}                                                     \tag{3}
$$

Both bounds together exclude the state at a fixed lexicographic maximum. If the first fails, $H$ values $p$ above every good of $R_0$ and $F$, and above every good of $S_0$ by the strict upper-good comparison. Thus only its old singleton can be worth more than $p$ to $H$. These bounds use the actual envy comparisons; they do not require dividing by a utility or perturbing ties.

**Lemma 11 (the common favourite).** Choose the other crossed offer $\{x,p\}$ witnessed by $T$ in $S_0+p$, and write $l$ for the other good of $S_0$. A complete EFX allocation exists if either $S$ or $H$ values a pair contained in $F+l$ or in $R_0+l$ at least as highly as $h$.

**Proof.** The favourite single good of both $S$ and $H$ is $h$. Give the acceptable pair to its witness $W\in\{S,H\}$, give $h$ to the other agent of that pair of agents, and give $\{x,p\}$ to $T$. For a witnessing pair in $F+l$, give $R$ its old pair $R_0$. Every holder now covers its favourite good, and every target has size at most two. For a witnessing pair in $R_0+l$, give $R$ the old triple $F$ instead. $R$ strictly prefers it to $R_0$. Each observer of $F$ has at least its own old utility, since $S,H$ both attain the value of $h$ and $T$ takes its witnessed offer. The old deletion inequalities for $F$ therefore apply. Both constructions give partial EFX at the favourite-singleton bounds. Corollary 5 completes them. $\square$

At a remaining profile every pair inside each of $F+l$ and $R_0+l$ is strictly below $h$ for both $S,H$. There is also a direct complete allocation to try under precisely those bounds. Give $T$ its offer $\{x,p\}$, let one of $S,H$ hold $h$, and let the other, denoted $W$, choose its preferred packet from $F,R_0+l$. Give $R$ the other packet. $T$ accepts all deletions: $F$ is its old bundle, and a deletion of $R_0+l$ leaves either $R_0$ or $z+l$ with $z\in R_0$. $T$ values $l$ below $p$ and $z+p$ at most $u_T$ by reachability from $R$. The singleton holder accepts $F$ by old EFX and accepts $R_0+l$ by the pair bounds. $R$ strictly improves whichever packet it takes. Hence this is complete EFX whenever $W$'s chosen packet covers $x,p$ in its valuation and $R$ values its own packet at least as highly as every deletion from $W$'s. This leaves explicit numerical tests even when the common-favourite test alone does not settle the graph.

**Proposition 12 (two complete partitions).** In the disjoint-edge Case 8 let $S_0=\{x,l\}$ and $R_0=\{y,r\}$ as above. Write

$$
Q=\{x,p\},\quad Q'=\{y,p\},\quad
D= S_0+r,\quad E=R_0+l .
$$

After the preceding improvements and completions, a surviving extremal profile must satisfy **all five** of the following strict inequalities:

$$
\begin{aligned}
v_R(y+l)&>v_R(F),\\
d_S(E)&>\max\{v_S(Q),v_S(F)\},\\
d_H(E)&>\max\{v_H(Q),v_H(F)\},\\
d_R(F)&>\max\{v_R(D),v_R(Q')\},\\
d_T(F)&>\max\{v_T(D),v_T(Q')\}.
\end{aligned}                                                     \tag{4}
$$

**Proof.** The pair $\{l,r\}$ is unenvied by the lower-part consequence of Lemma 7. We can assume $S,H$ accept all deletions of $E$ while holding $h$, since otherwise Lemma 11 applies. The first partition is $h,Q,F,E$. Agent $T$ can take either $Q$ or $F$. Both are worth at least $u_T$ to it. Deletions of $E$ are safe for $T$, as shown after Lemma 11. Agent $R$ can always take $E$, which contains its old pair, and can also take $F$ if $d_R(E)\le v_R(F)$. In this latter case let $S$ take its favourite among $Q,F,E$ and give $H$ the singleton. If $S$ takes $Q$, give $T$ the triple $F$ and $R$ the triple $E$. If $S$ takes $F$, give $T$ the pair $Q$ and $R$ the triple $E$. If $S$ takes $E$, give $T$ the pair $Q$ and $R$ the triple $F$. These choices are EFX.

Hence the remaining case requires $d_R(E)>v_R(F)$. Of the three deletions from $E$, $y+r$ is $R$'s old bundle and $r+l$ is unenvied. This proves the first inequality of (4). Even then, if either $W\in\{S,H\}$ values its favourite of $Q,F$ at least at $d_W(E)$, let it take that favourite, give $h$ to the other, give $E$ to $R$, and give the remaining one of $Q,F$ to $T$. $W$ accepts both rival packets and a singleton. The holder of $h$ accepts $E$ by Lemma 11, $F$ by old EFX, and $Q$ because $h$ is its favourite good. This proves the necessity of the second and third inequalities.

For the second partition note that $x+r$ is now unenvied by every agent. If it were envied, the two disjoint envied pairs $x+r$ and $y+l$ could be used as the two sets in Lemma 7: $y+l$ avoids $x$ and $x+r$ avoids $y$. Consequently every deletion from $D$ is unenvied at the old utilities; the other two deletions are the unenvied $S_0$ and $l+r$. Consider $h,Q',F,D$. Both $R,T$ accept $F$ because each values it at least at its old utility and the other nonsingleton targets are safe. If either of them values its favourite of $D,Q'$ at least at its deletion bound for $F$, give it that favourite and the other one $F$. If the packet left over is $Q'$, give it to its witness $H$ and give $h$ to $S$. If the packet is $D$, give it to $S$ and give $h$ to $H$. Agent $S$ strictly prefers $D$ to its old bundle, and both possible singleton recipients accept the safe targets at their old utilities. This is a complete EFX allocation, proving the last two necessary inequalities. $\square$

In (4) we may insert $v_R(h)$ and $v_T(h)$, respectively, among the terms on the last two right-hand sides. Indeed, give $S$ the triple $D$, $H$ its offer $Q'$, and either $R$ or $T$ its affordable singleton $h$ if its value is at least its deletion bound for $F$. Give the other agent $F$. The last two inequalities in (4) ensure the singleton recipient can afford $D$ and $Q'$ as well. All other recipients are happy as in the preceding construction.

Consequently a favourite two-good subset of $F$ is now an acceptable pair for **each** of $R,T$. It covers every non-$F$ singleton by the strengthened last two inequalities, and covers every singleton of $F$ by nonnegativity. The first inequality also gives $R$ an acceptable pair $y+l$ disjoint from $T$'s acceptable pair $x+p$. Therefore in a surviving profile every pair of $F+r$ is strictly below $h$ for both $S,H$. Otherwise give that pair and $h$ to $S,H$ in the appropriate order and use those two disjoint pairs for $R,T$, invoking Theorem 4.

More generally, a pair of the five goods $x,l,y,r,p$ worth at least $h$ to $S$ or $H$ must meet **both** $y+l$ and $x+p$. Otherwise assign it to its witness, give $h$ to the other common-favourite agent, keep the disjoint one of those two acceptable pairs, and use the other recipient's favourite pair of $F$.

**Theorem 13 (Case 8).** If Case 8 occurs at the following extremum, a complete EFX allocation exists. Among all partial EFX allocations maximize the ordered pair

$$
\left(\sum_i \min\{v_i(B_i),m_i\},\quad \sum_i v_i(B_i)\right)
\qquad\text{lexicographically},\qquad m_i=\max_g v_i(g).
\tag{5}
$$

**Proof.** Every strict Pareto improvement increases (5). The original reduction, Corollary 3, Lemma 7 and the direct completions in Lemma 11 and Proposition 12 therefore apply at this extremum. The lexicographic test in Lemma 10 is unnecessary here. It suffices to treat (4) with its strengthened $h$ bounds. Assume that no four disjoint acceptable pairs exist, since otherwise Theorem 4 completes the allocation.

Let $f$ be a least-valued good of $F$ to $T$, so $F-f$ is an acceptable pair for $T$. The favourite pair of $F$ for $R$ is acceptable for $R$ as well. For either good $z\in S_0$ we claim

$$
v_H(z+f)<m_H,\qquad v_R(z+f)<m_R,\qquad v_T(z+f)<m_T .
\tag{6}
$$

Each contrary weak inequality gives a packing for Theorem 4. In the following constructions an agent receiving its favourite singleton can add any unused good to make an acceptable pair; each construction leaves at least one such good.

* If $H$ can take $z+f$, give $S$ the singleton $h$, $R$ its old acceptable pair $R_0$, and $T$ the acceptable pair $F-f$.
* If $R$ can take $z+f$, give $S$ the singleton $h$, $H$ its acceptable offer $y+p$, and $T$ the pair $F-f$.
* If $T$ can take $z+f$, it can take $z+g$ for **every** $g\in F$, since $f$ was least for $T$. Choose $g$ least for $R$. Give $T$ the pair $z+g$, $R$ its favourite pair $F-g$, $H$ the pair $y+p$, and $S$ the singleton $h$.

These allocations use disjoint goods. The third construction permits the two agents to rank the triple differently. This proves (6), including the equality cases.

Now give $S$ the triple $S_0+f$, give $T$ the pair $F-f$, and keep $R_0$ and $h$ with their old owners. The pool remains $\{p\}$. Every deletion from $S_0+f$ leaves $S_0$ or $z+f$. The old source pair $S_0$ was unenvied by $R,H$, and $T$'s new utility $d_T(F)$ exceeds $v_T(D)\ge v_T(S_0)$ by (4). Inequalities (6) bound the two mixed deletions by each rival's new utility, since $H,R,T$ all attain their respective $m_i$. The other nonsingleton targets are pairs of goods from old nonsingleton bundles. Their deletions are individual goods affordable to $H,R,T$, and to $S$ by old EFX and its strict improvement. The singleton target has an empty deletion. This verifies partial EFX.

Only the utilities of $S,T$ changed. Agent $T$ still attains $m_T$. Agent $S$ previously envied its favourite singleton $h$, so $u_S<m_S$. Adding the positive good $f$ strictly increases its contribution to the first coordinate of (5), even if its new utility exceeds $m_S$. This contradicts maximality and proves the theorem. $\square$

The following terminal example satisfies all five strict inequalities, including the strengthened bounds involving $h$. It illustrates the branch closed by Theorem 13. It also has a direct complete EFX allocation in which the old singleton holder accepts less than the value of its favourite good.

| Agent / good | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $T=0$ | 10 | 10 | 4 | 1 | 3 | 7 | 1 | 6 | 18 |
| $R=1$ | 15 | 2 | 3 | 14 | 4 | 1 | 8 | 7 | 1 |
| $S=2$ | 2 | 8 | 4 | 1 | 13 | 12 | 11 | 26 | 5 |
| $H=3$ | 20 | 4 | 1 | 19 | 8 | 1 | 1 | 29 | 19 |

At $(012,34,56,7)$ the own values are $(24,18,23,29)$. The only envy edges are $R\to T$ and $S\to H$. The largest rival deletions are $(7,18,13,24)$ and the pool values are $(18,1,5,19)$. Enlarging either nonsource leaves its envied old bundle as a deletion. At the two source pairs the only witnesses of minimal offers are $T$ for $58$ and $H$ for $38$. They are unreachable from the offering sources. The largest singleton in each row is less than half the row total. With $x=5,l=6,y=3,r=4$, the five comparisons in (4), evaluated with the additional $h$ terms, are $22>20$, $24>17$, $27>25$, $18>15$ and $20>19$.

An acceptable pair for $S$ must contain 7, since $13+12<26$. Once 7 goes to $S$, $H$ needs two of goods $0,3,8$. Without 7, $R$ needs at least one of $0,3$, and $T$ needs either 8 or the pair $01$. If $H$ takes $03$, then $R$ fails. If $H$ takes $08$, then $T$ fails. If $H$ takes $38$, then $T$ needs $01$, which leaves $R$ without either required good. Thus no four acceptable pairs exist.

One complete EFX allocation is $(48,356,7,012)$. Its own values are $(21,23,26,25)$ and the largest rival deletion values are $(20,18,23,20)$. The four maxima come respectively from goods $01$, $02$, $56$ and $35$ (or $36$), which survive actual deletions. This verifies the example only.

## 5. Ancestry and witness-path coverage in Case 9

Let $A=0$ be the triple source and $B=1$ the pair source. For each nonsource, write $0$, $1$ or $01$ according as its reaching sources are $\{A\}$, $\{B\}$ or $\{A,B\}$. The two entries in the table refer in order to the nonsource pair holder and the singleton holder.

| Ancestries | Forced witness or remaining alternatives |
|---|---|
| $(01,01)$ | The sources witness each other's offers. Corollary 8 gives an improvement. |
| $(0,0),(0,01),(01,0)$ | Only $B$ can witness $C_A$. Its path is trivial. A positive path from $A$ requires further work only if $|U_A|=2$. |
| $(1,1),(1,01),(01,1)$ | Only $A$ can witness $C_B$. Its path is trivial. A positive path from $B$ requires further work only if $|U_A|=1$. |
| $(0,1),(1,0)$ | The two envy edges are disjoint. Direct and one-positive-path cycles have the same tests as above. [Theorem K](case-nine-edges.md) closes both orientations whenever a cycle uses two positive paths. |

Indeed, a witness cannot be reached by the source whose offer it takes. If the other source has no exclusive nonsource descendant, that other source must itself be the witness. Two exclusive descendants of different sources force two disjoint edges by the graph argument in Corollary 3, which uses no bundle sizes. If just one path has positive length, all its nonendpoints can receive old bundles. At the trivial path the recipient strictly prefers the mixed bundle consisting of the incoming upper part and its own lower part. If both parts there have size one, that pair is safe and Lemma 6 applies. If $A$ has the positive path, the mixed target at $B$ has size $|U_A|+1$. If $B$ has the positive path, the mixed target at $A$ has size $1+3-|U_A|$. This proves the size tests in the table.

There is a further necessary condition in either unresolved one-positive-path case. Call the trivial root $J$, the positive-path root $K$ and its endpoint $t$. Set

$$
D_J=U_K+L_J,\qquad D_K=U_J+L_K .
$$

Here $D_J$ is a triple and $D_K$ is a pair. At an extremal state $D_K$ must be unenvied by *every* agent, since $D_J$ is envied by $J$ and Lemma 7 would otherwise apply. Giving $D_J$ to $J$, the safe offer $C_J$ to $t$, and old successor bundles along the path strictly improves all participants. If it fails EFX, a pair inside $D_J$ beats an observer's new utility, hence its old one. That pair is minimal envied since all its singletons were individually bounded. It uses a good from each of $U_K,L_J$, since each of those parts lies in an unenvied source bundle. Every witness of such a pair must be reachable exclusively from $K$, or Lemma 7 applies. The endpoint $t$ cannot be that witness. It values $L_J$ below $p$ because it witnesses $C_J$ but did not envy $B_J$. It also values $U_K+p$ at most $u_t$ because $K$ reaches it. Consequently $v_t(D_J)<u_t$.

This leaves the positive-path source and possibly the other nonsource as witnesses for the obstructing pair. [Theorems S–X](pair-matching.md) close both length-two witness-path orientations, for both source sizes and all cap statuses. [Theorem SE12](case-nine-singleton-completion.md) closes all one-edge singleton endpoints. [PC4–PC5](case-nine-pair-cuts.md) and [PC12](case-nine-pair-source-endpoint.md) close every pair endpoint, including the capped pair-source, capped pair-endpoint, deficient-triple disjoint-edge pattern. In particular, the envy graph can contain a longer path without the last vertex witnessing the chosen offer; that distinction must not be omitted from coverage.

## A further transfer in Case 7

**Lemma 14.** Suppose the cycle has a pair source $S$ with an edge to the singleton holder $H$, and a triple source $T$ on a trivial path. Write $S_0=\{y,r\}$ and $F=B_T$. Suppose $T$ witnesses the offer $y+p$ and $H$ witnesses the offer $x+p$ for $x\in F$. Let $R$ be the remaining pair source. If the best pair of $F$ for $T$ is worth at least $m_T$, this cannot be a final state for (5). The argument allows $R$ also to envy the singleton.

**Proof.** Write $h$ for the singleton. It is the favourite good of $S$ and $H$; $S$ is below its cap and $H$ is at its cap. $T$ must be at its cap: if $T$ envied $h$, it could reach $H$, the witness of the offer from $T$ itself. All other individual goods are bounded by $u_T$. Every allocation in the proof using only pairs of old nonsingleton or pool goods, and $h$ as a singleton, is EFX as soon as each holder can afford these individual non-$h$ goods. Keeping or increasing the old utility, or attaining $m_i$, suffices.

If $F-x$ is acceptable to $T$, give $S$ the singleton $h$, $H$ its pair $x+p$, and $T$ the pair $F-x$. Keep $R$'s old pair. This raises the capped utility of $S$ and preserves the other three capped utilities. Otherwise choose a least good $f$ of $F$ for $T$. The acceptable pair $F-f$ contains $x$; denote its other good by $g$. Consider giving $S$ the triple $S_0+f$, $T$ the pair $x+g$, and leaving $H,R$ unchanged. Agent $S$ strictly improves from below its cap, and $T$ stays at its cap. Only the triple can cause a deletion failure.

If $H$ objects, its offending pair in $S_0+f$ beats $h$. Give it that pair, give $S$ the singleton, keep $x+g$ with $T$ and leave $R$'s old pair in place. If $T$ objects, its offending pair is acceptable since $T$ was holding $x+g$. Give it that pair, let $H$ take $x+p$, let $S$ take $h$, and leave $R$ unchanged. The good $x$ is outside $S_0+f$, so these packets are disjoint. Both constructions increase (5).

If $R$ objects, its offending pair is $z+f$ for $z\in S_0$, since $S_0$ was unenvied. Give $R$ this pair, a strict improvement for $R$. The remaining question is who witnesses an offer $w+p$ from $R$'s old pair, with $w\in B_R$. At a terminal state such a witness exists and cannot be $R$.

* If $H$ witnesses it, give $H$ the pair $w+p$, $S$ the singleton $h$, and $T$ the acceptable pair $x+g$.
* If $T$ witnesses it, then $v_T(w)>v_T(x)$ since $v_T(x+p)\le u_T<v_T(w+p)$. Give $T$ the acceptable pair $w+g$, $H$ its pair $x+p$, and $S$ its favourite $h$.
* If $S$ witnesses it, give $S$ the pair consisting of $w$ and the good of $S_0$ different from $z$. Each of $S$'s old goods is worth at least $p$ to $S$: replacing the other good by $p$ would otherwise give $S$ a self-witness with safe singleton deletions. Thus $S$ strictly improves. Keep $x+g$ with $T$ and keep $h$ with $H$.

Every such choice gives disjoint bundles, passes all pair and singleton deletion tests, and increases the capped utility of $S$ without decreasing another capped utility. This proves the lemma. In this branch a surviving triple holder must value its favourite single good strictly above every pair of its own triple. $\square$

**Lemma 15 (one extra good for two pair holders).** Let $A,B$ hold pairs $Y,V$ respectively, with neither envying the other. Suppose they can use an extra positive good $f$, worth no more to either agent than its own pair. There is an assignment to them strictly increasing at least one of their utilities and weakly improving the other, with no strong envy between the two. It either gives them two pairs, or it adds $f$ to one of their old pairs and leaves the other pair in place.

**Proof.** If either holder strictly improves by replacing one of its own two goods by $f$, make that swap. The observing holder can afford $f$ by hypothesis and the retained old good by absence of envy. The improving holder can afford every singleton of the other old pair. If there is no such swap, each old good is worth at least $f$ to its own pair holder. Try adding $f$ to $Y$ and then, separately, to $V$. If both trials fail the internal deletion tests, $B$ values $z+f$ strictly above $V$ for some $z\in Y$, and $A$ values $w+f$ strictly above $Y$ for some $w\in V$. The old pairs themselves were unenvied. Swap $z,w$, leaving each holder its other old good. Both strictly improve since the retained good is worth at least $f$. They accept each other's pair deletions because they can afford every good in both old pairs. $\square$

**Proposition 16 (both pair holders envy the singleton in Case 7).** Suppose both pair holders $A,B$ strictly envy $H$'s singleton $h$ and that the triple holder $T$ does not. At a maximizer of (6) this case yields a complete EFX allocation.

**Proof.** Each of $A,B,H$ has $h$ as a favourite, and $A,B$ are below their caps. Agent $T$ is at its cap. Write $Y,V,F$ for the old bundles of $A,B,T$. If there is a direct cycle, Lemma 6 applies. Otherwise Section 3 yields a cycle on $T$ and a pair holder with a positive path from the latter to $H$. The only difficult split is $C_T=x+p$ with $x\in F$: if its upper part has two goods, its one-good lower part and the incoming one-good upper part at $T$ form a safe pair. Thus $H$ strictly prefers $x+p$ to $h$. In particular $v_H(F-x)<v_H(p)$ since $F$ was unenvied.

Fix $f\in F-x$. No pair contained in $Y+f$ or $V+f$ can attain $m_T$ for $T$ in a surviving state. If such a pair exists, give it to $T$, give $x+p$ to $H$, give $h$ to the old holder of the pair $Y$ or $V$ from which goods were used, and leave the other pair holder its old pair. These bundles are disjoint, $T,H$ attain their caps, and one deficient agent reaches its cap while the other keeps its utility. All targets are singletons or pairs, and the only agent below its cap can afford every non-$h$ singleton by old EFX and the pool bound. This increases (6).

If $T$ has a favourite $g$ outside $\{h,x,p\}$, give it $g$ and give $H$ the pair $x+p$. Give $h$ to the old owner of $Y$ or $V$ containing $g$, if either does, and to either of these owners otherwise. The remaining agent keeps its old pair. The same checks increase (6).

It remains that some favourite of $T$ is in $\{h,x,p\}$. If it is $h$, give $h$ to $T$ and $x+p$ to $H$. If it is $x$ or $p$, give that single good to $T$ and keep $h$ with $H$. In either assignment $T,H$ are at their caps and accept one another's deletions. Keep $A,B$ on their old pairs for the moment. The good $f$ is still available. Agent $T$ can afford every deletion from either enlarged pair $Y+f,V+f$ by the preceding pair bound. Agent $H$ can also afford every such deletion. The old pairs are unenvied, and for any $z\in Y\cup V$ one has $v_H(z+f)<v_H(z+p)\le v_H(h)$. The last bound holds because $H$ is reachable from the source containing $z$, so a minimal offer $z+p$ witnessed by $H$ would give a path improvement. Its singleton deletions are safe.

Use Lemma 15 for the two deficient agents. Each values $f$ at most at its old utility since $f$ belonged to the old triple. The two fixed agents can afford every resulting pair deletion since they are at their caps, and the preceding paragraph checks the only possible new triple. The improving pair holders accept the fixed singleton or pair targets at their old utilities: $x,p$ are individually bounded and $h$ stays a singleton whenever assigned. At least one deficient agent strictly improves, and nobody's capped utility falls. This contradicts (6). $\square$

**Proposition 17 (the triple holder and one pair holder envy the singleton).** These are the other Case 7 states with precisely two incoming edges to the singleton. If such a state maximizes (6), the profile admits a complete EFX allocation.

**Proof.** Write $D,S$ for the deficient holders of the triple $F$ and pair $Y$. Let $C$ hold the remaining pair and let $H$ hold $h$. Agents $D,S,H$ have favourite $h$; $C$ is at its cap. Direct cycles have already been handled. An offer $x+p$ from $C$ must have $H$ as a witness: both other sources have source witnesses, since both reach $H$, and if all three sources had source witnesses there would be a direct cycle. Write $B_C=\{x,l\}$. Thus $v_H(l)<v_H(p)$.

At a surviving state $C$ cannot witness an offer from the pair $Y$, since the two pair sources would give the cycle in Lemma 1 with one positive path from $S$ to $H$. Therefore $D$ witnesses an offer from $Y$. In turn $S$ cannot witness any offer from $F$, since $D,S$ would form a direct cycle. If any pair $z+p$ with $z\in F$ beats an old utility, it has affordable singleton deletions. Its witness must be $C$: the preceding direct cycle excludes $S$, and $D,H$ are reachable from $D$. But then the cycle on $D,C$ uses $x+p$ at $H$ and the safe mixed pair $z+l$ at $C$. Lemma 6 improves the state. Consequently **every** $z+p$ with $z\in F$ is unenvied at the old utilities.

It follows that every triple $(F-z)+p$ has affordable deletions at the old utilities. If $H$ envied any such triple it would be a minimal offer with a witness reachable from $D$. Therefore $v_H((F-z)+p)\le v_H(h)$ for each $z\in F$. Since $v_H(l)<v_H(p)$ and $F$ was unenvied, $H$ at $h$ accepts every deletion from $F+l$. It also accepts every deletion from $Y+l$: $Y$ was unenvied, and $v_H(w+p)\le v_H(h)$ for each $w\in Y$ by reachability from $S$.

We may assume $v_C(F),v_C(Y)<m_C$. Indeed, if $C$ can reach its cap on $F$, give $C$ the old triple, give $D$ its favourite $h$, give $H$ the pair $x+p$, and leave $Y$ with $S$. All observers of $F$ weakly improve and the other rival deletions are individually affordable. If $C$ can reach its cap on $Y$ and $v_C(F)<m_C$, use $Y$ for $C$, give $h$ to $S$, give $x+p$ to $H$, and leave $F$ with $D$. Agent $C$ can afford all of $F$, and the other observers again weakly improve. Either assignment increases (6).

If $C$ has a favourite good $g$ outside $\{h,x,p\}$, give it $g$ and give $H$ the pair $x+p$. Give $h$ to whichever of $D,S$ held $g$ if either did, and to either otherwise. The other agent keeps its old bundle. Agent $C$ can afford that whole old bundle, and the remaining deletion tests follow from the old utilities. This increases (6). Hence take a favourite $g\in\{h,x,p\}$ of $C$. Temporarily give $C$ the singleton $g$. Give $H$ the pair $x+p$ if $g=h$, and its old singleton $h$ otherwise. Keep $D,S$ on $F,Y$. In this temporary allocation both fixed agents are at their caps, $l$ is free, and $F,Y$ are unenvied. The temporary allocation is EFX, even if $C$'s raw utility fell.

For each $E\in\{F,Y\}$ take an inclusion-minimal envied subset of $E+l$, measured at the **temporary** utilities. Its owner envies the entire enlargement by positivity. If $C$ witnesses such a subset $Z$, give $Z$ to $C$, give $h$ to the old owner of $E$, give $x+p$ to $H$, and keep the other active agent on its old bundle. All proper subsets of $Z$ were affordable at the temporary utilities. Everyone has weakly improved from those utilities. The old rival bundle is affordable to $C$, the pair $x+p$ has affordable singleton deletions, and the original deficient owner of $E$ now reaches its cap. Thus (6) increases over the original state.

If the chosen minimal set is the full enlargement, its owner can take it. If it has its owner as a witness, that owner can take the minimal set instead. Every changed target then has affordable deletions, the other active agent stays put, and a deficient agent strictly improves. In all other cases the set is proper and cannot be witnessed by $H$, by the deletion bounds on $F+l,Y+l$. It contains $l$ and a nonempty proper upper part of $E$, since both $E$ and $l$ were unenvied. Thus only the opposite active agent can witness it.

The two active agents now witness each other's offers with common good $l$. Each values its own lower part at least at $l$, because it does not witness its own offer. The pair splits $1+1$; the triple splits $1+2$ or $2+1$. At the junction with two one-good parts use the opposite upper part plus the recipient's lower part. This safe pair strictly improves its recipient. At the other junction use the witnessed minimal offer with $l$, also safe and strictly improving. These bundles are disjoint, the fixed targets stay affordable, and both deficient agents improve. This is the rotation of Lemma 6 on the temporary allocation. Every alternative increases (6). $\square$

Consequently the remaining Case 7 graphs have exactly one edge, from a single deficient source to $H$. The other two sources are at their caps; direct cycles and the additional subcase in Lemma 14 still have their stated conclusions.

**Lemma 18 (a pair acceptable to both capped sources).** In the single-edge Case 7 let the deficient source $S$ hold the pair $Y$, the capped source $T$ hold the triple $F$, and the other capped source $R$ hold the pair $V$. Suppose $H$ witnesses $Q=x+p$ with $x\in F$. If $v_T(V)\ge m_T$, the profile has a completion or an increase of (6). This conclusion does not require a specified witness for an offer from $V$.

**Proof.** The singleton $h$ is a favourite of $S,H$. The pair $V$ attains the caps of both $T,R$. Put $L=F-x$. Any pair from $Y+L$ attaining the cap of either $T$ or $R$ gives four capped agents: give it to its acceptor, $V$ to the other, $Q$ to $H$, and $h$ to $S$. All rival targets have at most two goods. Thus assume every such pair lies strictly below both caps. For any $f\in L$, $H$ accepts every deletion from $Y+f$ while holding $h$. Indeed $f$ is worth less than $p$ to $H$, $Y$ is unenvied, and each $z+p$ with $z\in Y$ is affordable by reachability. Both $T,R$ accept these deletions at their caps by the pair bound.

If one of $T,R$ reaches its cap on $Q$, give it $Q$, the other $V$, $H$ the singleton $h$, and $S$ the triple $Y+f$. If one has favourite $h$, give it $h$, the other $V$, $H$ the pair $Q$, and $S$ the triple $Y+f$. Every deletion from the triple has just been checked. All other rival targets are pairs of individually affordable goods or singletons. Both constructions strictly improve $S$ while keeping the other agents at their caps.

It now suffices to consider $T,R$ whose favourite goods lie in $V$. A favourite in $Q$ would have made $Q$ acceptable, and a favourite in $Y+L$ would give an acceptable pair there. If the two agents have distinct favourites in $V$, give them those singletons, give $Q$ to $H$ and give $h$ to $S$. Otherwise their common unique favourite is $v\in V$. Write $w$ for its mate. Temporarily give $R$ the singleton $v$, give $T$ its old triple $F$, keep $h$ with $H$ and keep $Y$ with $S$. If $R$ objects to a deletion from $F$, give it that offending pair instead and give $v$ to $T$. In both choices $T,R$ reach their caps, all agents accept the assigned old triple or its subset, and $w$ is free.

Try adding $w$ to $Y$. If there is no objection, $S$ improves from below its cap. If $H$ objects, give it the offending pair, give $S$ the singleton $h$, and keep $T,R$ on their temporary bundles. They can afford individual rival goods, and $S,H$ both attain the value of $h$, which covered every deletion of $F$ at their old utilities. If $T$ or $R$ objects, give the offending pair to that agent and the singleton $v$ to the other. Give $Q$ to $H$ and $h$ to $S$. The pair lies in $Y+w$, disjoint from $Q$ and $v$. All agents attain their caps and the targets have at most two goods. These alternatives complete the proof. $\square$

**Proposition 19 (using the two released goods).** Retain the single-edge setting of Lemma 18 and suppose $T$ witnesses $y+p$ from $Y=\{y,r\}$. In a surviving profile $T$ has a favourite in $\{h,p\}$ and $v_T(V)<m_T$. Write $F=\{x,f,g\}$ with $v_R(f)\le v_R(g)$. Then $R$ must strictly prefer $y+f$ to $V$, and $H$ must strictly prefer $w+g$ to $h$ for some $w\in V$. In particular this branch is closed if $H$ is not a witness of an offer from $V$.

**Proof.** Lemma 18 deals with $v_T(V)\ge m_T$. If $T$ has a favourite outside $V\cup\{h,x,p\}$, give it that singleton, give $H$ the offer $Q=x+p$, give $S$ its favourite $h$, and keep $V$ with $R$. This gives four capped holders with at most two goods per target. Also $x$ cannot be a favourite of $T$: the pair $x+p$ cannot beat its own old utility by self-promotion, whereas $y+p$ beats it. Thus use a favourite $p$ or $h$ for $T$. When $T$ takes $p$, leave $h$ with $H$. When $T$ takes $h$, give $Q$ to $H$. Denote $H$'s resulting utility by $b_H\ge v_H(h)$. These two agents are at their caps and $f,g$ are free.

Try $Y+f$ for $S$ with $R$ on $V$. Agent $H$ accepts the triple as in Lemma 18. If $T$ objects, its offending pair attains its cap; give it that pair, give $Q$ to $H$, $h$ to $S$, and keep $V$ with $R$. These are disjoint. Thus $T$ accepts the triple in a surviving profile. If $R$ also accepts, $S$ has improved with every other agent still at its cap. Accordingly $R$ strictly prefers some $z+f$ with $z\in Y$ to $V$; the other possible deletion is the unenvied $Y$ itself.

Next use both $Y+f$ and $V+g$, keeping the two fixed holders. Agent $R$ on $V+g$ accepts $Y+f$ because it values each $z\in Y$ at most at $V$ and values $g$ at least at $f$. If $S$ objects to $V+g$, its offending pair is $w+g$ with $w\in V$, since it did not envy $V$ originally. Give $S$ this pair and $R$ its disjoint pair $z+f$; both strictly improve, and the two fixed capped agents accept all pair deletions. If $T$ objects, give $T$ the offending pair from $V+g$, $R$ the pair $z+f$, $H$ its offer $Q$ and $S$ its favourite $h$. These packets are again disjoint and all four reach their caps.

If $H$ also accepts $V+g$, both new triples are EFX and $S$ strictly improves. Hence $H$ must object. Its offending pair is $w+g$ with $w\in V$, since it valued $V$ at most at its original $h$ in the single-edge graph. We have $v_H(w+g)>b_H\ge v_H(h)$, and $v_H(g)<v_H(p)$ because $H$ witnessed $Q$. Thus $w+p$ is an offer from $V$ witnessed by $H$ at the original utilities. Finally, if $z=r$, give $H$ its newly acceptable pair $w+g$, $R$ the pair $r+f$, $T$ its original witnessed pair $y+p$, and $S$ the singleton $h$. These are disjoint and all reach their caps. Therefore $z=y$ is necessary. $\square$

In fact the triple holder's only surviving favourite is $h$. If $T$ can reach its cap on the singleton $p$, give it $p$, give $H$ the pair $w+g$, give $R$ the disjoint pair $y+f$, and give $S$ the singleton $h$. Each holder reaches its cap and every target has size at most two. Moreover $R$ must value $f$ strictly above $p$. Otherwise $R$ would also witness $y+p$, and the offer $w+p$ witnessed by $H$ would give a cycle involving just the two pair sources, with the one positive path $S\to H$. Lemma 1 handles that cycle.

The [Case 7 continuation](case-seven-continuation.md) adds Lemmas 20–24 and Theorem 25. Theorem 25 closes every shortest three-source cycle on the single-edge graph. [Theorem 29](case-seven-pair-source.md) also closes the deficient-pair two-source cycle. The deficient-triple two-source cycle is completed by [CT1–CT3](case-seven-triple-source.md), [CT4–CT6](case-seven-triple-completion.md) and [CT7](case-seven-final-offer.md). Corollary CT8 assembles exhaustive Case 7 coverage.

## 6. Relabelling Case 9

After naming the triple source 0 and the pair source 1, the remaining pair holder is 2 and the singleton holder is 3. Let $\sigma$ map original agents to these roles. Write the original triple as $a_0,a_1,a_2$ in weakly increasing order of value to the original agent $\sigma^{-1}(0)$. Use the same observer to sort the source pair as $b_0,b_1$ and the other pair as $c_0,c_1$. Call the singleton $d$ and the pool good $p$. The original-to-sorted bijection $\pi$ is given by

| Original good | $a_0$ | $a_1$ | $a_2$ | $b_0$ | $b_1$ | $c_0$ | $c_1$ | $d$ | $p$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Sorted label | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |

Transport every valuation by $v'_{\sigma(i)}(k)=v_i(\pi^{-1}(k))$. This uses a single bijection for all four observers. Each old bundle, the pool, the envy graph and every witness comparison correspond under the two bijections. Break ties in any order and retain that same bijection on the return trip. From a complete allocation $Y$ on sorted labels form $X_i=\{\pi^{-1}(k):k\in Y_{\sigma(i)}\}$. This partitions the original goods. For each actual $h\in X_j$,

$$
v_i(X_j\setminus\{h\})=
v'_{\sigma(i)}(Y_{\sigma(j)}\setminus\{\pi(h)\})
\le v'_{\sigma(i)}(Y_{\sigma(i)})=v_i(X_i).
$$

The equality also applies when $v_i(h)=0$.

For the numerical example in the source audit, $\sigma$ is the identity and $\pi$ interchanges $3,4$ and $5,6$. The sorted allocation $(48,123,7,056)$ returns to $(38,124,7,056)$ on the original goods, writing each bundle as a string of labels. The following are direct sums on the original profile. For each rival we take its largest value after an actual deletion. Original profile

| Observer | Own value | Largest rival deletion |
|---:|---:|---:|
| 0 | 2044 | $1843+120=1963$ |
| 1 | 2067 | $1062+985=2047$ |
| 2 | 34473 | $27728+5444=33172$ |
| 3 | 6568 | $5609$ |

The example illustrates the transport. The hand arguments in the [case ledger](README.md) now give the general Case 9 construction, and the displayed inverse map returns each resulting allocation to the original physical labels.

## 7. The complete theorem

**Theorem 30 (four agents and at most nine goods).** Let \(M\) be a set
of at most nine indivisible labelled goods. For each of four agents
\(i\), let \(v_i\) be a finite nonnegative additive valuation. There
is a complete allocation \(X=(X_1,X_2,X_3,X_4)\) such that

\[
v_i(X_i)\ge v_i(X_j\setminus\{g\})
\qquad
(i\ne j,\quad g\in X_j).
\tag{30.1}
\]

The quantifier includes every physical good \(g\), even when
\(v_i(g)=0\), and permits all valuation ties.

**Proof.** First take nine goods and strictly positive valuations
with distinct singleton values within each agent's row. The reduction
allows this dense domain and supplies the later extension. If an
agent has a dominant good, use the dominant-good construction with
the retained bounded-charity route's own three-agent appendix.
Hence suppose no such construction applies.

Assume for contradiction that the profile admits no complete EFX
allocation. Theorem O supplies a partial EFX allocation with at
least two capped agents. Among all partial EFX allocations choose
a maximizer of (6). The family is finite: each physical good has
five possible destinations, including the pool. Thus a maximizer
exists and has at least two capped agents. If it has four, Corollary
5 already gives a completion, so that alternative is excluded.

Every strict Pareto improvement increases (6). Consequently the
chosen allocation has no envy cycle and admits none of the original
bounded-charity updates. Its pool is unenvied; all bundles are
nonempty; each source holds at least two goods. The counting
argument in the credited [reduction](reduction.md) gives

\[
q<s\le b\le5-q.
\]

Since the allocation is assumed incomplete, this places it in
exactly one of the nine terminal configurations. Each is excluded
or completed by the following hand arguments:

| Configuration | Exhaustive closure |
|---|---|
| 1 | Corollary 2, retaining the second pool good. |
| 2 | Corollary 8; Proposition E and Theorem P; Proposition Q followed by TS8/TS10 or TS12–TS13 according to the source orientation. |
| 3, 4, 5 | Theorem 4 and the pair rotations, including the disjoint-edge graph. |
| 6 | Corollary 8; Proposition E and Theorem P; then TS9, TS11 or TS14, according to pair-offer availability. |
| 7 | The incoming-edge arguments and Theorem 25; Theorem 29 for a deficient pair; CT1–CT7 for a deficient triple. Corollary CT8 verifies the exhaustive source-cycle coverage. |
| 8 | Theorem 13, whose deficient-agent improvement also increases (6). |
| 9 | Corollary 8, Theorem K, Theorems S–X, Theorem SE12, Theorems PC4–PC5 and Corollary PC12. |

The [case ledger](README.md) links every statement in this table.
The closures either construct a complete EFX allocation directly,
construct a partial EFX allocation with four capped holders and
invoke Corollary 5, or produce an increase of (6). All alternatives
contradict the assumed incomplete maximizer without a completion.
This proves existence on the stated positive dense domain.

For clarity, the Case 9 coverage includes both the graph and the
chosen witness path. With two sources, a shortest source-witness
cycle has zero, one or two positive paths. Direct cycles and two
positive paths are handled by Corollary 8 and Theorem K. A sole
positive path has length one or two, since there are only two
nonsources. Theorems S–X handle both length-two orientations. SE12
handles a length-one singleton endpoint; PC4–PC5 and PC12 handle a
length-one pair endpoint. A longer graph path without the relevant
endpoint witness is therefore not silently substituted for a
proved witness path.

Now fix nine labelled goods and an arbitrary nonnegative profile.
For each complete labelled allocation \(X\), let \(\mathcal E_X\)
be the set of profiles satisfying every inequality in (30.1).
Each inequality is a closed linear inequality in the 36 singleton
values. There are finitely many inequalities and finitely many
complete allocations, so

\[
\mathcal E=\bigcup_X\mathcal E_X
\]

is closed. Profiles with strictly positive and pairwise distinct
singleton values in each row are dense in the nonnegative orthant:
first perturb zero entries positively and then avoid the finitely
many singleton-equality hyperplanes. The positive proof puts this
dense set inside \(\mathcal E\), hence closedness puts every
nonnegative profile inside \(\mathcal E\). All physical deletion
inequalities remain among the defining inequalities in the limit.
In particular a deletion whose removed good acquires value zero is
still checked; it is not discarded.

For fewer than nine goods, add universally zero-valued dummy goods,
apply the nine-good theorem, and remove the dummies. For each
original target good the observer's own value and the value after
that physical deletion are unchanged. Thus (30.1) holds on the
original instance, including the empty instance.

Finally, the terminal-case arguments may name agents or goods by
convenient roles. Section 6 proves the inverse map for Case 9:
\(X_i=\pi^{-1}(Y_{\sigma(i)})\). Its deletion identity holds for
each original physical good, including ties and zero values. The
returned allocation is therefore a complete allocation of the
original labelled instance with precisely (30.1). This proves the
theorem. \(\square\)

The analytical reduction and its three-agent input retain the
attributions in their source files. The terminal closures, their
coverage and the limiting argument above do not use any computed
certificate or any of the excluded proof tracks. Independent
reviews are recorded in [audit-continuation.md](audit-continuation.md).
