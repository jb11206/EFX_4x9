# Completing around a singleton

The following test applies to any of the nine configurations. It uses the [three-agent lemma from the bounded-charity route](three-agent-lemma.md) and a two-agent extension argument. Throughout the proof all values are positive, as allowed by the [initial reduction](reduction.md). An $\mathrm{EFX}_0$ comparison quantifies over every physical good in the target.

**Lemma A (Pareto extension for two agents).** Let two additive agents hold a partial EFX allocation of a finite set $D$. The remaining goods can be allocated, allowing the old bundles to change, so that the complete allocation is EFX and neither agent loses utility.

**Proof.** Among the partial EFX allocations weakly improving both initial utilities, maximize their sum. A strict envy cycle between the two agents could be rotated to increase the sum. If someone envies the pool, give an inclusion-minimal envied subset of it to a witness, returning the witness's old bundle to the pool. Its proper subsets were affordable to both, so this also increases the sum. Thus the envy graph is acyclic and the pool is unenvied.

Suppose $p$ remains in the pool. At any source $s$, appending $p$ is a strict improvement if all rival deletions are affordable. Otherwise choose an inclusion-minimal envied $C_s\subseteq B_s+p$. It contains $p$ since $B_s$ was unenvied. Its deletions are affordable to both agents. A witness reachable from $s$ yields the usual strict promotion along the path. With a unique source this handles every witness. With two sources only the opposite agent can witness each offer, and $v_s(C_s)\le v_s(B_s)$.

Write $C_s=U_s+p$ and $L_s=B_s\setminus U_s$. Each agent strictly prefers the opposite upper part to its own: its witnessed offer beats its old utility, while the offer from its own bundle does not. Exchange $U_1,U_2$, leaving the lower parts with their old owners. Each agent strictly improves. For agent 1 the other new target $U_1+L_2$ is worth strictly less than the old unenvied bundle $U_2+L_2$. Agent 2 has the same comparison with the names interchanged. The exchange is envy-free, so it contradicts maximality. A complete allocation follows. This is the two-agent special case of the upper-part exchange in the route's appendix. $\square$

For a set $D$ with at least two goods, put

$$
L_i(D)=\max\{v_i(W):W\subseteq D,\ |W|\le |D|-2\}.
$$

Equivalently, subtract from $v_i(D)$ the values of the two least goods of $D$ to $i$. A deletion from either part of a division of $D$ into two nonempty bundles has value at most $L_i(D)$. One missing good was deleted and another belongs to the other part.

**Lemma B (one contested residual bundle).** Give an agent $a$ a singleton $h$ and use the route's three-agent lemma to divide the other eight goods completely among the remaining agents. If $a$ objects to a deletion from $Y_b$, take a proper subset of $Y_b$ that $a$ values above $h$. Within it choose an inclusion-minimal subset $Z$ valued above $h$ by at least one of $a,b$. Give $Z$ to such a witness $w$ and name the other of $a,b$ by $s$. Put $D=M\setminus(Z\cup\{h\})$. A complete EFX allocation exists if

$$
L_s(D)\le v_s(h),\qquad L_w(D)\le v_w(Z).
$$

**Proof.** Keep $h$ with $s$ and $Z$ with $w$. Agent $s$ accepts all deletions from $Z$ by its minimality for these two agents. The two remaining agents $c,d$ keep $Y_c,Y_d$ temporarily. These are nonempty: in a complete positive three-agent EFX division of eight goods, an empty holder would object to any target with at least two goods. Each of $c,d$ values the entire $Z$ at most at its old utility, since $Z$ is a proper subset of the old rival bundle $Y_b$. In particular each can afford every deletion from $Z$.

Now apply Lemma A on $D$ starting from $Y_c,Y_d$. These agents keep at least their old utilities, remain EFX to one another, and can still afford deletions from $Z$. Their new bundles remain nonempty by positivity of the old utilities. Their deletions are affordable to the two fixed holders by the bounds on $L_s(D),L_w(D)$. The singleton $h$ has an empty deletion for every observer. All goods have now been assigned. $\square$

**Corollary C (two disjoint sets on at most six goods).** It is sufficient that there be a good $h$ and a prospective singleton holder $a$ with the following property. For each $b\ne a$ there are no disjoint sets $Z,W\subseteq M\setminus\{h\}$ with $|Z|+|W|\le6$ such that each set is valued strictly above $h$ by at least one of $a,b$. The two sets may have the same witness.

**Proof.** Form the division in Lemma B. If $a$ accepts all rival deletions, the division is already complete EFX. Otherwise use any offending $Y_b$ and the set $Z$ from that lemma. Failure of either displayed bound in Lemma B supplies $W\subseteq D$ valued above $h$ by one of $s,w$, since $v_w(Z)>v_w(h)$. Also $|W|\le |D|-2=6-|Z|$. This contradicts the assumed property for $a,b$. $\square$

Thus a remaining hard profile must have such two disjoint sets for each choice of $h,a$, with some $b$ depending on that choice. This is a reusable sufficient test. The independent terminal arguments in the [case ledger](README.md) now complete all nine configurations, whether or not this test applies.
