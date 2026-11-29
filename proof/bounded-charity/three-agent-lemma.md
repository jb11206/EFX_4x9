# Appendix A. Complete EFX for three agents

The dominant-good reduction in the four-agent proof uses the following theorem. Three agents with nonnegative additive valuations on any finite set of goods have a complete allocation satisfying every actual-good deletion inequality. The argument below follows the champion-graph proof of Chaudhury, Garg and Mehlhorn. [EFX Exists for Three Agents](https://arxiv.org/abs/2002.05119)

## A.1 Reduction to nondegenerate positive profiles

Let the three labelled agents be

$$
N_3=\{1,2,3\}
$$

and let $H$ be any finite labelled good set. A three-agent partial allocation is a tuple $X=(X_1,X_2,X_3)$ of pairwise disjoint subsets of $H$. The unassigned goods form the pool. The allocation is $\mathrm{EFX}_0$ when

$$
v_i(X_j\setminus\{g\})\le v_i(X_i)
\quad(i,j\in N_3,\ i\ne j,\ g\in X_j).
$$

A profile is **nondegenerate** when, for every agent $i$ and every two distinct subsets $A,B\subseteq H$,

$$
v_i(A)\ne v_i(B).
$$

For additive nonnegative valuations, nondegeneracy implies $v_i(g)>0$ for every singleton, because otherwise $v_i(\varnothing)=v_i(\{g\})$.

**Lemma A.1 (dense nondegeneracy and closedness).** To prove three-agent $\mathrm{EFX}_0$ existence on $H$, it is enough to prove it for nondegenerate profiles.

**Proof.** For a fixed complete allocation $Y$, the set of profiles for which $Y$ is $\mathrm{EFX}_0$ is a finite intersection of closed linear halfspaces. There are only $3^{|H|}$ complete allocations, so the set of profiles admitting at least one $\mathrm{EFX}_0$ allocation is closed.

The profiles that are not nondegenerate lie in the finite union, over $i\in N_3$ and distinct $A,B\subseteq H$, of the proper linear hyperplanes

$$
\sum_{g\in A\setminus B}v_i(g)-
\sum_{g\in B\setminus A}v_i(g)=0.
$$

Each forbidden hyperplane has empty interior. Their complements are open and dense, and a finite intersection of open dense sets is dense. Thus every positive profile is arbitrarily close to a positive nondegenerate profile. Every nonnegative profile is in turn a limit of positive profiles. Closedness gives the lemma. $\square$

For the rest of this section, fix a nondegenerate profile and a partial $\mathrm{EFX}_0$ allocation $X$. Write

$$
A>_i B\quad\text{for}\quad v_i(A)>v_i(B),
$$

and use $\max_i$ and $\min_i$ to select the more and less valuable of two bundles for observer $i$. Use the corresponding convention for $<_i,\ge_i,\le_i$. Agent $i$ **strongly envies** a set $S$ when

$$
S\setminus\{g\}>_i X_i
$$

for at least one actual good $g\in S$. Thus $X$ is $\mathrm{EFX}_0$ exactly when no agent strongly envies another allocated bundle.

Fix once and for all an ordered priority list $(a,b,c)$, which is a permutation of $(1,2,3)$, and define

$$
\phi(X)=\bigl(v_a(X_a),v_b(X_b),v_c(X_c)\bigr).
$$

We order these triples lexicographically. An allocation $Y$ **priority-dominates** $X$ when $\phi(Y)>_{\mathrm{lex}}\phi(X)$. A Pareto improvement is automatically a priority improvement.

## A.2 Envy cycles, most-envious agents and champions

The ordinary envy graph $E_X$ has vertex set $N_3$ and edge $i\to j$ exactly when $X_j>_iX_i$.

**Lemma A.2 (envy-cycle elimination).** From every partial $\mathrm{EFX}_0$ allocation $X$, one can obtain, by permuting its three allocated bundles and leaving the pool fixed, a partial $\mathrm{EFX}_0$ allocation $Y$ whose envy graph is acyclic and which Pareto weakly improves $X$. If $E_X$ contains a directed cycle, the improvement is strict for every agent on the eliminated cycle.

**Proof.** If

$$
i_0\to i_1\to\cdots\to i_{r-1}\to i_0
$$

is a directed cycle, give $i_k$ the old bundle $X_{i_{k+1}}$, with indices modulo $r$, and leave every other bundle fixed. Every cycle agent strictly improves and the other agents retain their bundles. Every new target bundle is an old target bundle. For any observer, the new own value is at least the old own value, so every old deletion inequality remains true. If the observer was the old owner of the new target, nonnegativity gives

$$
v_i(X_i\setminus\{g\})\le v_i(X_i)
$$

and the new own value is at least $v_i(X_i)$. Thus $\mathrm{EFX}_0$ is preserved.

Repeat while a directed cycle exists. Only finitely many permutations of the three old bundles are possible, and each rotation strictly improves at least one agent while worsening none, so no permutation repeats. The procedure terminates with an acyclic envy graph. $\square$

Now fix an unallocated good $g$. For a set $S\subseteq H$, define

$$
\kappa_X(i,S)=
\min\{|T|:T\subseteq S,\ T>_iX_i\},
$$

with value $+\infty$ when agent $i$ does not envy any subset of $S$. If at least one agent envies a subset of $S$, put

$$
\kappa_X(S)=\min_{i\in N_3}\kappa_X(i,S),
\qquad
A_X(S)=\{i:\kappa_X(i,S)=\kappa_X(S)\}.
$$

The members of $A_X(S)$ are the **most-envious agents** for $S$, where envy is measured by the minimum number of goods needed to beat the current own bundle.

Because $g$ is positive to every agent,

$$
X_j\cup\{g\}>_jX_j.
$$

Consequently $A_X(X_j\cup\{g\})$ is nonempty for every $j$. Agent $i$ **champions** $j$, with respect to $g$ and $X$, when

$$
i\in A_X(X_j\cup\{g\}).
$$

The champion graph $M_X$ has edge $i\to j$ exactly when $i$ champions $j$. Every vertex has at least one incoming champion edge, so the finite directed graph $M_X$ contains a directed cycle.

Suppose $i$ champions $j$. Order the goods of $X_j\cup\{g\}$ from least to most valuable to $i$. Let $G_{ij}$ be the largest initial segment of this order whose removal leaves a set still strictly preferred by $i$ to $X_i$. Define the corresponding **champion core**

$$
C_{ij}=(X_j\cup\{g\})\setminus G_{ij}.
$$

For each cardinality $r$, the $r$ goods of largest value to agent $i$ form a subset of maximum $i$-value among all $r$-element subsets. The construction of $G_{ij}$ retains exactly such a largest-value suffix, and stops precisely when removing one further least-valued retained good would leave a set worth at most $X_i$. Hence no subset of smaller cardinality beats $X_i$, while $C_{ij}$ does. Therefore $C_{ij}$ has the minimum possible cardinality $\kappa_X(i,X_j\cup\{g\})$ among subsets of $X_j\cup\{g\}$ that agent $i$ envies.

**Lemma A.3 (champion-core safety).** If $i$ champions $j$, then both statements hold.

1. for every agent $k$ and every $h\in C_{ij}$,

   $$
   C_{ij}\setminus\{h\}\le_k X_k.
   $$

2. if $k$ does not champion $j$, then

   $$
   C_{ij}\le_kX_k.
   $$

**Proof.** Since $i$ champions $j$,

$$
|C_{ij}|=\kappa_X(i,X_j\cup\{g\})=
\kappa_X(X_j\cup\{g\}).
$$

For every $k$,

$$
\kappa_X(k,X_j\cup\{g\})\ge |C_{ij}|.
$$

The set $C_{ij}\setminus\{h\}$ has cardinality one less, so it cannot beat $X_k$. This proves part 1.

If $k$ does not champion $j$, then either it envies no subset, or

$$
\kappa_X(k,X_j\cup\{g\})>|C_{ij}|.
$$

Thus even $C_{ij}$, whose cardinality is $|C_{ij}|$, cannot beat $X_k$. $\square$

**Lemma A.4 (promotion along an envy path).** Let $s$ be an agent, let $i$ champion $s$, and suppose $i$ is reachable from $s$ in $E_X$. Then there is a partial $\mathrm{EFX}_0$ allocation $Y$ that Pareto improves $X$, and agent $s$ improves strictly.

**Proof.** Choose a simple path

$$
s=t_1\to t_2\to\cdots\to t_r=i
$$

in $E_X$. Give $t_k$ the old bundle $X_{t_{k+1}}$ for $k<r$, give $i$ the champion core $C_{is}$, leave all other agents unchanged, and return all discarded goods to the pool.

Every nonendpoint path agent receives a bundle it envies. The endpoint receives $C_{is}>_iX_i$. Thus every path agent, including $s$, strictly improves, and nobody else worsens.

A new target bundle other than $C_{is}$ is an old bundle, so old $\mathrm{EFX}_0$ and the observer's weakly larger own value prove every deletion inequality. For target $C_{is}$, Lemma A.3(1) bounds every one-good deletion by the observer's old own value, hence by the observer's new own value. Thus $Y$ is $\mathrm{EFX}_0$. $\square$

**Corollary A.5.** If $X$ is incomplete and acyclic, then a Pareto-improving $\mathrm{EFX}_0$ allocation exists under either of the following conditions.

1. $E_X$ has a unique source.
2. some agent champions itself.

In the first case the unique source improves strictly. In the second case the self-champion improves strictly.

**Proof.** In a finite acyclic directed graph, every vertex is reachable from some source. If the source is unique, it reaches every vertex, in particular one of its champions. Apply Lemma A.4. A self-champion is reachable from itself by the length-zero path, so Lemma A.4 also applies. $\square$

For all remaining cases, we may therefore assume that $E_X$ is acyclic with at least two sources and that $M_X$ has no loop.

## A.3 Upper and lower parts of championed bundles

Suppose $i$ champions $j$ and $i$ does not envy $j$, so $X_i\ge_iX_j$.

**Lemma A.6.** Under these hypotheses,

$$
g\notin G_{ij},\qquad G_{ij}\subseteq X_j,
\qquad G_{ij}<_ig.
$$

**Proof.** Since $C_{ij}=(X_j\cup\{g\})\setminus G_{ij}>_iX_i\ge_iX_j$, additivity gives

$$
v_i(g)-v_i(G_{ij})>0.
$$

Hence $G_{ij}<_ig$, which also rules out $g\in G_{ij}$. $\square$

In this situation call

$$
U_j^{ij}=X_j\setminus G_{ij}
$$

the upper part and $G_{ij}$ the lower part of $X_j$. Then

$$
C_{ij}=U_j^{ij}\cup\{g\}.
$$

**Lemma A.7.** If $i$ champions $j$ and $j$ does not champion itself, then

$$
G_{ij}\ne\varnothing,
\qquad
G_{ij}\ge_j\{g\}.
$$

If in addition $i$ does not envy $j$, then the last inequality is strict.

**Proof.** Since $j$ does not champion itself, Lemma A.3(2) gives

$$
C_{ij}\le_jX_j.
$$

Writing $C_{ij}=(X_j\cup\{g\})\setminus G_{ij}$ and using additivity yields

$$
v_j(g)\le v_j(G_{ij}).
$$

Positivity makes $G_{ij}$ nonempty. Under the additional hypothesis, Lemma A.6 gives $G_{ij}\subseteq X_j$, so $G_{ij}$ and $\{g\}$ are distinct. Nondegeneracy turns the weak comparison into a strict one. $\square$

**Lemma A.8 (upper-part comparison).** Suppose $i$ champions $j$ and does not envy $j$. Suppose $i'$ champions $k$ and does not envy $k$. If $i$ does not champion $k$, then

$$
X_j\setminus G_{ij}>_iX_k\setminus G_{i'k}.
$$

**Proof.** By Lemma A.6, neither removal set contains $g$. Therefore

$$
C_{ij}=(X_j\setminus G_{ij})\cup\{g\},
\qquad
C_{i'k}=(X_k\setminus G_{i'k})\cup\{g\}.
$$

The first core beats $X_i$. Because $i$ does not champion $k$, Lemma A.3(2) gives $C_{i'k}\le_iX_i$. Hence $C_{ij}>_iC_{i'k}$. Cancelling the common singleton $g$ proves the claim. $\square$

## A.4 Three sources in the envy graph

If the acyclic graph $E_X$ has three sources, it has no edges, so $X$ is envy-free. The loop-free champion graph contains a directed cycle. We first handle a champion 2-cycle.

**Lemma A.9 (champion 2-cycle).** Suppose agents 1 and 2 champion each other, neither self-champions, agent 1 does not envy $X_2$, agent 2 does not envy $X_1$, and agent 3 envies neither $X_1$ nor $X_2$. Then there is a partial $\mathrm{EFX}_0$ allocation that Pareto improves $X$.

**Proof.** In the application with three envy-graph sources, all agents envy no other bundle. The slightly more general hypothesis stated here will also be used in Section A.5.

Because agent 1 champions 2 and does not envy 2, and agent 2 champions 1 and does not envy 1, define

$$
U_2=X_2\setminus G_{12},
\qquad
U_1=X_1\setminus G_{21}.
$$

By Lemma A.8 and the absence of self-champions,

$$
U_2>_1U_1,
\qquad
U_1>_2U_2.
$$

Swap these upper parts and keep the lower parts with their old owners to obtain

$$
Y_1=U_2\cup G_{21},
\qquad
Y_2=U_1\cup G_{12},
\qquad
Y_3=X_3.
$$

Agents 1 and 2 improve strictly, and agent 3 is unchanged.

Agent 1 values $Y_2$ below $X_2$ because it prefers $U_2$ to $U_1$. It did not envy $X_2$, and its own value increased. The same argument applies symmetrically to agent 2 observing $Y_1$. Any old bundle $X_3$ remains safe because agents 1 and 2 improved and $X$ was $\mathrm{EFX}_0$. For agent 3, the total value of $Y_1$ and $Y_2$ equals that of $X_1$ and $X_2$. Since agent 3 envies neither old bundle, it cannot envy both new bundles. Thus, if $Y$ is not $\mathrm{EFX}_0$, agent 3 strongly envies exactly one of $Y_1,Y_2$. Relabel agents 1 and 2 if necessary so that it strongly envies $Y_2$.

Replacing $G_{12}$ in $Y_2$ by $g$ gives

$$
Z_1=U_2\cup G_{21},
\qquad
Z_2=U_1\cup\{g\}=C_{21},
\qquad
Z_3=X_3.
$$

Agent 2 strictly prefers $C_{21}$ to $X_2$. Agent 1 retains its strict improvement, and agent 3 is unchanged, so $Z$ Pareto improves $X$.

It remains to prove $\mathrm{EFX}_0$. Nobody strongly envies target $Z_2=C_{21}$ by Lemma A.3(1), because no observer's own value fell. Agent 2 does not envy $Z_1$ because $U_2<_2U_1$, so

$$
Z_1=U_2\cup G_{21}<_2U_1\cup G_{21}=X_1\le_2X_2<_2Z_2.
$$

It cannot strongly envy $Z_3=X_3$, because old $\mathrm{EFX}_0$ made every deletion of $X_3$ safe against $X_2$, and agent 2's own value has increased. Agent 1's only changed rival target is $Z_2$, already handled by core safety. Every old target remains safe because its own value increased. Agent 3 did not envy $Z_1=Y_1$, by the choice that its only possible envy in $Y$ was towards $Y_2$, and target $Z_2$ is safe by core safety. Therefore $Z$ is $\mathrm{EFX}_0$. $\square$

Now suppose the champion graph has no 2-cycle. With three vertices, no loop, at least one incoming edge at every vertex, and no 2-cycle, it must be exactly one directed 3-cycle. Relabel so that

$$
2\text{ champions }1,
\qquad
3\text{ champions }2,
\qquad
1\text{ champions }3.
$$

Put

$$
U_1=X_1\setminus G_{21},
\quad
U_2=X_2\setminus G_{32},
\quad
U_3=X_3\setminus G_{13}.
$$

Lemmas A.6 to A.8 give the strict comparisons in this table.

$$
\begin{array}{c|c|c}
\text{agent}&\text{upper parts}&\text{lower parts}\\ \hline
1&U_3>_1\max\{U_1,U_2\}&G_{21}>_1g>_1G_{13}\\
2&U_1>_2\max\{U_2,U_3\}&G_{32}>_2g>_2G_{21}\\
3&U_2>_3\max\{U_3,U_1\}&G_{13}>_3g>_3G_{32}.
\end{array}
$$

**Lemma A.10 (champion 3-cycle).** Under these conditions there is a partial $\mathrm{EFX}_0$ allocation that Pareto improves $X$.

**Proof.** First cyclically shift the upper parts so that every agent receives its favourite one while retaining its own lower part. This gives

$$
Y_1=U_3\cup G_{21},
\qquad
Y_2=U_1\cup G_{32},
\qquad
Y_3=U_2\cup G_{13}.
$$

Every agent improves strictly.

Agent 2 does not envy agent 1, because it prefers both $U_1$ to $U_3$ and $G_{32}$ to $G_{21}$. Similarly, agent 3 does not envy agent 2, and agent 1 does not envy agent 3. Hence the only possible strong-envy directions in $Y$ are

$$
1\to2,
\qquad
2\to3,
\qquad
3\to1.
$$

If none is strong, $Y$ is $\mathrm{EFX}_0$. If all three are strong, rotate the three whole bundles along this directed cycle. Each agent then receives the one bundle it strongly envied. Every other target is a bundle it did not strongly envy in $Y$, and each observer's own value has increased. Thus the rotated allocation is $\mathrm{EFX}_0$ and Pareto improves $Y$, hence $X$.

It remains to consider one or two strong edges. Cyclically relabel so that 1 strongly envies 2 and 3 does not strongly envy 1. Agent 2 may or may not strongly envy 3.

From $Y_2>_1Y_1$, one obtains

$$
U_2<_1U_1<_1U_3,
\qquad
G_{13}<_1g<_1G_{21}<_1G_{32}.
$$

Indeed, if $U_1\le_1U_2$, then

$$
Y_2=U_1\cup G_{32}\le_1U_2\cup G_{32}=X_2
\le_1X_1<_1Y_1,
$$

a contradiction. If $G_{32}\le_1G_{21}$, then

$$
Y_2\le_1U_1\cup G_{21}=X_1<_1Y_1,
$$

again a contradiction. The remaining inequalities were already known.

Replacing agent 2's lower part by $g$ gives

$$
Z_1=U_3\cup G_{21},
\qquad
Z_2=U_1\cup\{g\}=C_{21},
\qquad
Z_3=U_2\cup G_{13}.
$$

Agents 1 and 3 retain their strict improvements. Agent 2 also improves because it receives its champion core. Agent 1 now envies nobody because it prefers both parts of $Z_1$ to the corresponding parts of $Z_2$, and it did not envy $Z_3=Y_3$. Agent 3 likewise prefers both parts of $Z_3$ to those of $Z_2$, and it did not strongly envy $Z_1=Y_1$. Agent 2 prefers both parts of $Z_2$ to the corresponding parts of $Z_1$. Therefore the only possible strong envy is from agent 2 to agent 3.

If that edge is not strong, $Z$ is $\mathrm{EFX}_0$. Suppose it is strong. The same contradiction argument gives

$$
U_3<_2U_2<_2U_1,
\qquad
G_{21}<_2g<_2G_{32}<_2G_{13}.
$$

For example, if $U_2\le_2U_3$, then

$$
Z_3=U_2\cup G_{13}\le_2U_3\cup G_{13}=X_3
\le_2X_2<_2Z_2,
$$

contradicting envy of $Z_3$. Similarly, if $G_{13}\le_2G_{32}$, then $Z_3=U_2\cup G_{13}\le_2U_2\cup G_{32}=X_2<_2Z_2$.

Now

$$
T=U_1\cup G_{13}>_2X_2.
$$

Choose a subset $W\subseteq T$ of minimum cardinality subject to $W>_2X_2$. Then

$$
W\setminus\{h\}\le_2X_2
\qquad(h\in W).
$$

The good $g$ is not in $T$.

If $W>_3X_3$, set

$$
Q_1=U_3\cup\{g\}=C_{13},
\qquad
Q_2=X_2,
\qquad
Q_3=W.
$$

Agents 1 and 3 improve and agent 2 is unchanged. Target $Q_1$ is safe by Lemma A.3(1). Target $Q_2$ is an old bundle, while agents 1 and 3 improved. Agent 1 does not envy $W$, because it prefers $U_3$ to $U_1$ and $g$ to $G_{13}$, so $Q_1>_1T\ge_1W$. Agent 2 does not strongly envy $W$ by minimum cardinality. Thus $Q$ is $\mathrm{EFX}_0$.

If $W\le_3X_3$, set

$$
Q_1=U_3\cup G_{32},
\qquad
Q_2=W,
\qquad
Q_3=U_2\cup\{g\}=C_{32}.
$$

Agent 2 improves by the definition of $W$, and agent 3 improves by championing 2. Agent 1 improves because

$$
U_3\cup G_{32}>_1U_3\cup G_{21}>_1U_3\cup\{g\}>_1X_1.
$$

Agent 2 does not envy $Q_1$, since $U_3<_2U_2$ gives

$$
Q_1<_2U_2\cup G_{32}=X_2<_2W.
$$

Agent 3 does not envy $Q_1$, since it prefers both $U_2$ to $U_3$ and $g$ to $G_{32}$. Agent 1 does not envy $W$, because it prefers both parts of $Q_1$ to the corresponding parts of $T$. Agent 3 does not envy $W$, because $W\le_3X_3<_3Q_3$. Finally, target $Q_3=C_{32}$ is safe by Lemma A.3(1), and observers 1 and 2 have improved. Hence $Q$ is $\mathrm{EFX}_0$.

The alternatives $W>_3X_3$ and $W\le_3X_3$ are exhaustive. $\square$

**Lemma A.11 (three-source improvement).** If $X$ is incomplete, $\mathrm{EFX}_0$, acyclic, and $E_X$ has three sources, then there is a Pareto-improving partial $\mathrm{EFX}_0$ allocation.

**Proof.** The champion graph has a cycle. A loop is handled by Corollary A.5. A 2-cycle is handled by Lemma A.9. If there is neither, the graph is the 3-cycle handled by Lemma A.10. $\square$

## A.5 Two sources in the envy graph

Assume now that $E_X$ has exactly two sources. Relabel them 1 and 2, and relabel the nonsource 3 so that $1\to3$ is an envy edge. There are two possibilities.

If also $2\to3$, then agent 3 is reachable from both sources. If agent 3 champions either source, Lemma A.4 applies. Otherwise, no self-champion and nonempty champion sets force agent 2 to champion 1 and agent 1 to champion 2. Agent 3 envies neither source bundle because both are sources. Lemma A.9 applies.

It remains to treat the exact envy graph with the single edge

$$
1\to3.
$$

If agent 3 champions 1, Lemma A.4 applies along the edge $1\to3$. Otherwise agent 2 must champion 1. If agent 1 champions 2, Lemma A.9 applies. Otherwise agent 3 must champion 2. The remaining configuration has the following champion edges.

- agent 2 champions 1.
- agent 3 champions 2.
- agent 3 does not champion 1.
- agent 1 does not champion 2.
- no agent self-champions.
- the champions of target 3 are one or both of agents 1 and 2.

Because source bundles have no incoming envy edge, agent 2 does not envy 1 and agent 3 does not envy 2. Put

$$
U_1=X_1\setminus G_{21},
\qquad
U_2=X_2\setminus G_{32}.
$$

Lemmas A.6 and A.7 give

$$
g\notin G_{21}\cup G_{32},
\qquad
G_{21}\ne\varnothing,
\qquad
G_{32}\ne\varnothing.
$$

We now prove a priority improvement. The construction depends on the first priority agent $a$.

### A.5.1 First priority agent 1 or 3

Start with

$$
Y_1=X_3,
\qquad
Y_2=U_1\cup G_{32},
\qquad
Y_3=U_2\cup\{g\}=C_{32}.
$$

Agent 1 improves because $1\to3$. By Lemma A.8, agent 2 prefers $U_1$ to $U_2$, so agent 2 improves. Agent 3 improves because it receives its champion core. Thus $Y$ Pareto improves $X$.

The only possible strong envy is from agent 1 to agent 2. Neither rival envies $Y_1=X_3$. Agent 2 did not envy $X_3$ and has improved, while agent 3 owned $X_3$ and has improved. Target $Y_3=C_{32}$ is safe by Lemma A.3(1). Agent 2 does not envy $Y_3$, because agent 2 does not champion target 2, so Lemma A.3(2) gives $C_{32}\le_2X_2<_2Y_2$. Finally, agent 3 does not envy $Y_2$. Lemma A.6 gives $G_{32}<_3g$, while Lemma A.3(2), applied because agent 3 does not champion target 1, gives

$$
U_1\cup\{g\}=C_{21}\le_3X_3.
$$

Therefore

$$
Y_2=U_1\cup G_{32}<_3U_1\cup\{g\}\le_3X_3<_3Y_3.
$$

If $Y$ is $\mathrm{EFX}_0$, it is already a Pareto improvement. Otherwise agent 1 strongly envies $Y_2$. Agent 2 strictly prefers $Y_2$ to each of $Y_1=X_3$ and $Y_3=C_{32}$. The first comparison follows from $X_3<_2X_2<_2Y_2$, because the only envy edge is $1\to3$. The second follows from Lemma A.3(2) and the absence of a self-champion at target 2. Choose a minimum-cardinality subset

$$
W\subseteq Y_2
$$

such that

$$
W>_2\max_2\{Y_1,Y_3\}.
$$

Then every one-good deletion of $W$ is worth at most that maximum to agent 2.

If $W<_1X_3$, allocate

$$
Z_1=X_3,
\qquad
Z_2=W,
\qquad
Z_3=C_{32}.
$$

Agents 1 and 3 retain strict improvements over $X$. Agent 1 does not envy $W$ by the case assumption. Agent 3 does not envy $W$, because $W\subseteq Y_2$ and the preceding paragraph proved $Y_2<_3Y_3=C_{32}$. Agent 2 values $W$ above both rival bundles. Hence $Z$ is $\mathrm{EFX}_0$, and it priority-dominates $X$ when $a$ is 1 or 3.

Suppose instead $W>_1X_3$. Allocate

$$
Z_1=W,
\qquad
Z_2=\max_2\{C_{32},X_3\},
\qquad
Z_3=\min_2\{C_{32},X_3\}.
$$

Agent 1 improves strictly over $X_3$, hence over $X_1$. Agent 3 receives either $X_3$ or $C_{32}>_3X_3$, so it does not fall below its old value.

This allocation is $\mathrm{EFX}_0$. Agent 1 does not envy $X_3$. It does not envy $C_{32}$ either. Agent 1 does not champion target 2, so Lemma A.3(2) gives $C_{32}\le_1X_1<_1X_3<_1W$. Agent 2 receives its preferred bundle among $C_{32}$ and $X_3$, and does not strongly envy $W$ by the minimum-cardinality definition. Agent 3 does not envy $W$, since $W\subseteq Y_2<_3X_3$, and target $C_{32}$, when not owned by agent 3, is safe by Lemma A.3(1).

If $a=1$, this finishes the case. Let $a=3$. If agent 3 receives $C_{32}$, it improves strictly and we are done. The only remaining subcase is

$$
Z_1=W,
\qquad
Z_2=C_{32},
\qquad
Z_3=X_3.
$$

Here agent 2 weakly envies agent 1 but does not strongly envy it, and agent 3 envies agent 2. Agent 1 envies nobody. Thus the envy graph is the path

$$
3\to2\to1
$$

with unique source 3. A good of the nonempty set $G_{21}$ is unallocated. Corollary A.5 gives a Pareto-improving $\mathrm{EFX}_0$ allocation in which agent 3 improves strictly. That allocation priority-dominates the original $X$.

### A.5.2 First priority agent 2

Set

$$
T=U_1\cup\{g\}=C_{21}.
$$

Because agent 2 champions 1, $T>_2X_2$.

**Lemma A.12.** For each $i\in\{1,3\}$,

$$
X_3>_iX_2
\qquad\text{and}\qquad
X_3>_iT.
$$

**Proof.** Agent 3 owns $X_3$ and does not envy source bundle $X_2$, so $X_3\ge_3X_2$. Agent 3 does not champion target 1, so Lemma A.3(2) gives $T=C_{21}\le_3X_3$.

Agent 1 does not envy source bundle $X_2$, so $X_2\le_1X_1$, while the edge $1\to3$ gives $X_1<_1X_3$. Agent 1 does not self-champion at target 1, so Lemma A.3(2) gives $T\le_1X_1<_1X_3$. Nondegeneracy makes every comparison with distinct sets strict. $\square$

For $i\in\{1,3\}$, let $\kappa_i$ be the smallest cardinality of a subset of $X_3$ that $i$ values above both $X_2$ and $T$. Lemma A.12 guarantees existence. Let $w$ be the agent with the smaller $\kappa_i$, breaking a tie in favour of agent 1, and let $\ell$ be the other agent.

Consider

$$
Y_w=X_3,
\qquad
Y_\ell=\max_\ell\{X_2,T\},
\qquad
Y_2=\min_\ell\{X_2,T\}.
$$

The only possible strong envy is from $\ell$ to $w$. Agent $w$ values $X_3$ above both alternatives by Lemma A.12. Agent 2 receives one of $X_2,T$, both worth at least $X_2$ to it. If agent $\ell$ receives $T$ while agent 2 receives $X_2$, Lemma A.3(1) makes every deletion of $T=C_{21}$ safe for agent 2. Agent 2 did not envy $X_3$ in the old envy graph. Finally, agent $\ell$ receives its preferred alternative and therefore does not envy agent 2.

If $\ell$ does not strongly envy $X_3$, then $Y$ is $\mathrm{EFX}_0$. If agent 2 receives $T$, it improves strictly and we are done. Otherwise

$$
Y_w=X_3,
\qquad
Y_\ell=T,
\qquad
Y_2=X_2.
$$

By Lemma A.12, $\ell$ envies $w$, agent 2 envies $\ell$, and $w$ envies nobody. The envy graph is the path

$$
2\to\ell\to w.
$$

A good of $G_{21}$ is unallocated, so Corollary A.5 gives a Pareto improvement in which agent 2 improves strictly.

It remains to suppose that $\ell$ strongly envies $X_3$. Starting from $X_3$, repeatedly remove the currently least valuable good according to $w$ until $\ell$ no longer strongly envies the remaining set. Call the remaining set $Z$. Use

$$
Y_w=Z,
\qquad
Y_\ell=\max_\ell\{X_2,T\},
\qquad
Y_2=\min_\ell\{X_2,T\}.
$$

**Lemma A.13.** Agent $w$ values $Z$ above both $X_2$ and $T$.

**Proof.** Removing the least-valued goods of $w$ leaves, for each cardinality, the most valuable subset of $X_3$ of that cardinality. Hence every remaining set of size at least $\kappa_w$ beats both alternatives for $w$.

Suppose $|Z|<\kappa_w$. Let $h$ be the last removed good. Immediately before its removal, $\ell$ strongly envied $Z\cup\{h\}$. Hence for some $h'\in Z\cup\{h\}$,

$$
(Z\cup\{h\})\setminus\{h'\}>_\ell
\max_\ell\{X_2,T\}.
$$

This is a subset of $X_3$ of cardinality $|Z|<\kappa_w\le\kappa_\ell$, contradicting the definition of $\kappa_\ell$. Thus $|Z|\ge\kappa_w$, proving the claim. $\square$

Now $Y$ is $\mathrm{EFX}_0$. Agent $w$ envies neither alternative by Lemma A.13. Agent $\ell$ does not strongly envy $Z$ by construction and does not envy agent 2 because it receives the preferred alternative. Agent 2 does not envy $Z\subseteq X_3$, since it did not envy $X_3$ while holding $X_2$, and it now receives a bundle worth at least $X_2$. Every deletion from $T$ is safe by Lemma A.3(1).

If agent 2 receives $T$, it improves strictly. Otherwise

$$
Y_w=Z,
\qquad
Y_\ell=T,
\qquad
Y_2=X_2.
$$

Agent 2 envies $\ell$. If $\ell$ envies $w$, the envy graph is again the path $2\to\ell\to w$, and Corollary A.5, using an unallocated good of $G_{21}$, strictly improves agent 2.

Assume finally that $\ell$ does not envy $w$. The envy graph then has the single edge $2\to\ell$, with sources 2 and $w$. Choose two distinct unallocated goods. Take

$$
g'\in G_{21}
$$

and let $g''$ be the last good removed from $X_3$ in forming $Z$. Consider champions with respect to the current allocation $Y$.

If source 2 has a champion reachable from 2 when $g'$ is offered, Lemma A.4 strictly improves source 2. The reachable vertices are 2 and $\ell$. We may therefore assume that $w$ champions 2.

With respect to the other unallocated good $g''$, agent $\ell$ is the unique champion of $w$. Agent 2 does not even envy $Z\cup\{g''\}\subseteq X_3$, because it did not envy $X_3$ while holding $X_2$. The good $g''$ was the least valuable good to $w$ in $Z\cup\{g''\}$. Thus every proper subset of that set with cardinality $|Z|$ has value at most $v_w(Z)=v_w(Y_w)$. Every smaller subset can be enlarged, using positivity, to a $|Z|$-element subset of strictly larger value, so it too cannot beat $Y_w$. On the other hand, positivity gives $Z\cup\{g''\}>_w Z=Y_w$. Consequently

$$
\kappa_Y(w,Z\cup\{g''\})=|Z|+1.
$$

Immediately before removing $g''$, agent $\ell$ strongly envied $Z\cup\{g''\}$, so

$$
\kappa_Y(\ell,Z\cup\{g''\})\le |Z|.
$$

Hence $\ell$ is the unique most-envious agent for $Z\cup\{g''\}$.

Let $G_{w2}$ be the removal set for $w$'s championship of source 2 with good $g'$, and let $G_{\ell w}$ be the removal set for $\ell$'s championship of $w$ with good $g''$. Define

$$
Q_w=(Y_2\cup\{g'\})\setminus G_{w2},
$$

$$
Q_\ell=(Y_w\cup\{g''\})\setminus G_{\ell w},
$$

$$
Q_2=Y_\ell=T.
$$

Every agent improves strictly from $Y$. The first two receive champion cores, and agent 2 receives $T>_2X_2=Y_2$. Target $Q_w$ is safe for agents 2 and $\ell$ by Lemma A.3(1), and both observers have improved. Target $Q_\ell$ is safe for agents 2 and $w$ by the same lemma. Target $Q_2=Y_\ell$ was not envied by $w$, while $\ell$ owned it. Both now improve. Thus $Q$ is $\mathrm{EFX}_0$ and agent 2 improves strictly.

We have proved the following.

**Lemma A.14 (two-source priority improvement).** If $X$ is incomplete, $\mathrm{EFX}_0$, acyclic, and $E_X$ has exactly two sources, then for every fixed priority order $(a,b,c)$ there is a partial $\mathrm{EFX}_0$ allocation $Y$ with

$$
\phi(Y)>_{\mathrm{lex}}\phi(X).
$$

**Proof.** The cases with two edges into the nonsource, a reachable champion, or a champion 2-cycle were disposed of at the beginning of Section A.5 by Pareto improvements. In the remaining graph and champion configuration, Section A.5.1 gives a priority improvement when $a\in\{1,3\}$, and Section A.5.2 gives one when $a=2$. These exhaust the three possible first-priority agents. $\square$

## A.6 Completion of the three-agent theorem

**Theorem A.15 (complete three-agent $\mathrm{EFX}_0$).** For every finite labelled good set $H$, every three labelled agents with additive nonnegative valuations admit a complete labelled literal $\mathrm{EFX}_0$ allocation.

**Proof.** By Lemma A.1 it is enough to consider a nondegenerate profile. Start from the all-empty partial allocation, which is $\mathrm{EFX}_0$. Fix any priority order $(a,b,c)$.

At each incomplete state, first apply Lemma A.2 to eliminate envy cycles. This preserves $\mathrm{EFX}_0$ and does not decrease the priority potential. Choose any unallocated good $g$. The acyclic envy graph has one, two or three sources.

- With one source, Corollary A.5 gives a Pareto improvement.
- With two sources, Lemma A.14 gives a strict priority improvement.
- With three sources, Lemma A.11 gives a Pareto improvement.
- A self-champion, in any source case, is already handled by Corollary A.5.

Thus every incomplete $\mathrm{EFX}_0$ state has another partial $\mathrm{EFX}_0$ state with strictly larger lexicographic potential. There are only

$$
4^{|H|}
$$

partial allocations, because each good is assigned to agent 1, agent 2, agent 3, or the pool. Strict lexicographic increase prevents a state from repeating. Therefore the process terminates after finitely many updates. It cannot terminate while a good remains unallocated, because one of the exhaustive source cases would provide another update. The terminal state is complete and $\mathrm{EFX}_0$.

Finally, Lemma A.1 passes from nondegenerate profiles to all nonnegative profiles. $\square$
