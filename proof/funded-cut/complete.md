# Complete EFX for four agents and nine goods, with the supporting hand proofs

**Theorem.** For four agents with finite nonnegative additive valuations on nine distinct indivisible goods, there is a complete allocation $(X_1,X_2,X_3,X_4)$ such that
$$
v_i(X_i)\ \ge\ v_i(X_j\setminus\{g\})
\qquad\text{for every }i,j\text{ and every physical }g\in X_j.
$$
A good may cost its observer zero. Ties may occur anywhere.

The argument below uses the audited three-agent proof as its starting point. The linked propositions contain the hand proofs of the reductions. The supporting proofs follow the theorem in this file. Local names such as $S,T,K,Y$ are reintroduced in each lemma.

## 1. Funded receipts and the last partial shape

Let $f_i=\max_{g\in G}v_i(g)$, and call a receipt **funded** at $i$ if it is worth at least $f_i$. For a packet $B$, let $H_i(B)$ be its largest actual one-good deletion price, setting $H_i(\varnothing)=0$. A partial allocation may leave goods unassigned. Let $M$ be the largest number funded in any partial EFX allocation.

If $M=4$, complete EFX follows. To see the new four-agent step, maximize the four funded receipts in fixed lexicographic order and then maximize assigned cardinality. With goods free, an empty packet or singleton can take one: its new heads are affordable atoms. Thus an unfinished optimum has four pairs and one free good. A request for a whole pair or for a specified atom with the free good gives a directed edge. Each pair owner values either old atom at least as highly as the free good. A cycle of whole requests, atom requests, or a single consecutive block of atom requests strictly improves its participants. The remaining cycle alternates the two kinds on four agents. Each atom-requesting agent's global favorites must lie in its successor's pair, since an edge elsewhere closes a shorter cycle. Giving one of those agents the successor pair keeps it funded and lets the other three strictly improve. There are two such choices, so the first-priority agent can strictly improve. This is impossible. [Funded completion and the alternating exchange](#lemma-funded-kernel)

For $M<4$, maximize the number funded before the secondary priorities used below. The small-bundle and whole-envy exchanges imply that an unfinished maximum which still needs analysis has one free good. With positive unique favorites, the two-singleton shapes can be eliminated or settled; the remaining packet sizes are $1,2,2,3$. At every row, all goods outside the bare singleton $h$ cost at most the old receipt. Every unfunded agent therefore has $h$ as its unique favorite, and the singleton owner also favors $h$. The applicable maxima and the elimination of the other shapes are proved in the [shape argument](#lemma-incomplete-shapes), the [two-source exchange](#lemma-common-favorite-low-funding), the [three-funded argument](#lemma-three-funded-general) and the [full favorite-pattern shape proof](#lemma-last-unfinished-shape). It suffices initially to work at positive prices with strict subset comparisons. Weak prices are handled below.

With $M=3$ let $S$ be the unpaid agent and $D$ the owner of $h$. In a source of the strict whole-envy graph, take a smallest subset of its old packet plus the free good $g$ that strictly improves any row. Every deletion of this subset was affordable before the change. A champion reachable from the source can receive it after rotation along a whole-envy path, giving progress. The remaining source construction produces a champion $T$ with a strict promotion $K$ and another funded row $E$ with an available packet $Y$ worth at least $U_E$, its old receipt. The two fans $S,D$ can pay the heads of $K,Y$ from $h$. If the necessary fan assignments are possible, a minimum-cardinality cut of the remaining stock gives progress or a complete allocation. Otherwise the fans make the same strict rejection. Write *forward* for $v_i(K)<H_i(Y)$ in both fan rows and *reverse* for $v_i(Y)<H_i(K)$ in both. The arities are two or three and at most one of $K,Y$ is a triple. [Source and protected-packet construction](#lemma-three-funded-general) · [Assignments for the two fan directions](#lemma-three-funded-two-groups)

## 2. Complete EFX outside one common strict favorite

First take a profile with unique favorites and at least two different favorite goods. Four distinct favorites immediately give four funded singletons. For the other patterns use the following maxima. When two agents share a favorite and the other two have distinct private favorites, funding three representatives is immediate. When there are two groups of two, the [two-group entrance](#lemma-two-favorite-groups) gives a complete allocation or a three-funded start, and the [protected-group choice](#lemma-three-funded-reversed-groups) is made before any source is named. For three agents against one, the [private low-count argument](#lemma-joint-pair-completion) covers $M\le2$: in the $1,2,2,3$ shape the other funded row must be the private agent, and its residual favorite forces a jointly funded pair after the [quartet recut](#lemma-quartet-to-triple). For $M=3$, prioritize the private agent's positive surplus over its favorite price. These different maxima are selected on disjoint input classes.

The following table exhausts the outputs of the three-funded source construction in these profiles.

| Original sizes | Forward rejection | Reverse rejection |
|---|---|---|
| $K$ a pair, $Y$ a triple | [Five-good cut for a triple companion](#lemma-three-funded-triple-companion) | [Old-pair exchange](#lemma-three-funded-reverse-pair-owner); the champion owned a pair. |
| $K$ a triple, $Y$ a pair | [Opposite objections](#lemma-three-funded-rejected-triple-promotion) and [the strict favorite patterns](#lemma-three-funded-one-objector-pairs) | [Forced second whole-envy arrow](#lemma-three-funded-reoriented-triple) and [exchange at the two sources](#lemma-three-funded-two-arrow-completion) |
| Both pairs, old pair at $T$ | [Pair-owner append](#lemma-three-funded-pair-owner-append) | [Reverse old-pair exchange](#lemma-three-funded-reverse-pair-owner) |
| Both pairs, old triple at $T$ | [Both champion rankings](#lemma-three-funded-two-pair-all-ranks) and [the protected two-group exchange](#lemma-three-funded-two-pair-two-groups) | [Second improving triple](#lemma-three-funded-reverse-triple-owner), then the [six-good cut](#lemma-reverse-pair-six-good-cut) if $T$ favors a good outside $h$, or the [private-companion exchange](#lemma-three-funded-reverse-private-companion) if $E$ alone has the private favorite. |

The two-group choice keeps both protected nonsingleton agents funded. The private-agent choice compares truncated surpluses before ordinary receipts; it permits a reduction in the champion's surplus precisely in the stated private-priority exchange. Complete details for the three favorite patterns are given in the [two-group and two-private theorem](#lemma-four-agents-without-three-unique-fans) and the [three-against-one theorem](#lemma-nonunanimous-favorites).

This part also proves existence whenever the four favorite sets are not the same singleton. Select favorites with at least two different representatives. Give each selected favorite a vanishing positive bonus in its row, breaking any remaining subset-price ties by arbitrarily smaller positive changes. The strict result supplies complete EFX allocations. Since the physical inventory is finite, one fixed allocation occurs along an infinite subsequence. Each required inequality passes to the original values.

## 3. One common strict favorite

Suppose all four strictly favor $h$. The case $M\le2$ now has a short proof. In one row $i$, lower its price of $h$ to its most valuable residual atom. Section 2 applies to the resulting top tie. If $h$ is bare or owned by $i$, the complete allocation survives restoration of the original price. Otherwise remove its owner and the owner's nonsingleton packet. The three residual receipts are mutually EFX in their original valuations. Deleting any mate of $h$ shows that the two unchanged residual rows both receive their original global floors. For a common favorite, the maximum four-agent funded count is exactly one plus the maximum funded count in a partial EFX allocation to three of the rows on $G\setminus\{h\}$. This gives $M\ge3$, a contradiction. The identity follows by replacing a residual owner with an excluded observer on a largest offending deletion until the excluded observer can take $h$ bare. Each replacement uses fewer physical goods. [Count identity](#lemma-common-favorite-seed) · [Lowering proof](#lemma-lowering-the-common-favorite)

Only $M=3$ remains. Every reverse rejection in the table is already closed, including an old triple at $T$ when all four favor $h$. In that case the other funded row strictly prefers a triple of four specified goods. If neither funded row can take bare $h$ while paying its heads, both fund the same pair in that triple. A quartet containing the unpaid agent's residual favorite then completes, or one of its actual heads supplies a four-funded seed. [Unanimous reverse exchange](#lemma-three-funded-reverse-unanimous)

On a remaining forward rejection, $Y$ is a pair. Both possible promotion arities force $S,D,E$ to have the same **unique** second favorite, the same physical atom $y\in Y$. They also give disjoint pairs $J,B$ outside $h,Y$ with $v_D(J)>f_D$ and $v_E(B)>v_E(Y)\ge U_E$. Giving $S$ the pair $Y$, $D$ the pair $J$, $E$ the pair $B$ and $T$ bare $h$ is partial EFX. Only $T$ can lose positive surplus. If fewer than three agents have any common unique second favorite the rejection is impossible. If exactly three share $y$, preselect those three ahead of the fourth in the fixed order of truncated surpluses. A surviving $T$ would be that fourth agent, so the strict gains at $D,E$ advance the objective. Thus it remains only to deal with all four sharing the same strict first and second goods $h,y$. [Proof for both arities and the priority choice](#lemma-common-first-and-second-favorites)

## 4. The two final forward exchanges

**Pair promotion.** Write $K=a+g$, $Y=y+z$, the old source $a+s$, and the old champion triple $X=w+x+k$. The earlier rank inequalities apply to every qualifying physical $w$, so choose $w$ highest in $D$'s row. The funded pairs are $J=g+w$ at $D$ and $B=a+x$ at $E$, both strictly above those owners' prices of $Y$. For each $j\in\{a,g,w,x\}$ the four goods $\{j,s,k,z\}$ cost strictly less than $y$ in the rows $S,T$. To obtain this bound, fix one funded pair and reserve another pair with two possible sponsors. If a deletion from the complementary quartet is unaffordable, a minimum funded subset of that head can be assigned to its sponsor; two other sponsors take the pairs and the last row takes $h$. If a surviving quartet can pay $y$, give it whole to that row. Applying this first to $a+y$ and $g+y$, then to $w+y$ and $x+y$, gives all four bounds.

If $S$ pays $B$ from $Y$, assign $(h,Y,J+s,B+k)$ to $(T,S,D,E)$. Otherwise let $f$ be the cheaper of $s,k$ at $D$ and $\ell$ the other. If $v_E(B)\ge v_E(y+f)$, give $(h,Y+f,J+\ell,B)$ to those same four rows. If $v_E(B)<v_E(y+f)$, give them $(h,B+z,J+\ell,y+f)$. Each is complete. The quartet bounds pay all mixed pair heads at $S,T$, the choice of $f$ pays the padded $Y$ at $D$, and the named comparison pays the remaining head at $E$. [Proof of the four bounds and every allocation](#lemma-three-funded-forward-pair-unanimous)

**Triple promotion.** Use $K=u+v+g$, the other triple $L=s+p+q$, and $Y=y+z$. The three rows $S,D,E$ price each of $K,L$ strictly below $y$. The funded pairs are $A=g+p$ at $D$ and $B=u+q$ at $E$, with $v_E(B)>v_E(Y)$. The three remaining goods outside $h,y,A,B$ are $Z=\{v,s,z\}$. A four-funded exchange also forces $v_E(B)>v_E(y+s)$. At $T$ bare $h$ pays both designated pairs, each pair consisting of one designated atom and a light good, all pairs of light goods, and each $y$ plus a light good. For the last assertion, if such a pair funded $T$, its assignment alongside $A,B$ and bare $h$ would already give four funded rows.

Let $b$ be the highest $S$-price on $Z$. If $v_S(y)+b$ covers both $A,B$, give $T$ bare $h$, give $S$ the pair of $y$ and its highest light good, and use one remaining light to enlarge each sponsored pair. If $z$ remains available, assign it to $D$. If $A$ costs $S$ more than $v_S(y)+b$, assign
$$
T:h,\qquad S:A,\qquad D:y+z+s,\qquad E:B+v .
$$
If instead $B$ costs $S$ more than $v_S(y)+b$, let $\ell$ be the most valuable light at $D$ and assign
$$
T:h,\qquad S:B,\qquad D:A+\ell,\qquad E:\{y\}\cup(Z\setminus\{\ell\}).
$$
The two excessive prices cannot occur together since $v_S(K)+v_S(L)<2v_S(y)$. In the first expensive case $D$ pays $B+v$ whole from $y$, and $E$ pays both $y+z$ and $y+s$ from $B$. In the second, $E$ pays $A+\ell$ whole from $y$, and $A+\ell$ at $D$ pays every head of the $y$-triple by the choice of $\ell$. In either case $S$ can pay all heads of the $y$-triple and pays the other sponsored triple even whole. [Derivation and full head checks](#lemma-three-funded-forward-triple-complete)

This exhausts the three-funded shape and both remaining original promotion sizes. To remove any remaining auxiliary genericity throughout the proof, approximate an arbitrary valuation profile by positive additive profiles with all distinct subset values in each row. A constant physical allocation on a subsequence satisfies every limiting weak inequality. The deletion of a good whose limiting price is zero is one of these very same inequalities. This proves the theorem.

<a name="proof-appendices"></a>

## Proof appendices

The six parts below include the starting three-agent theorem, its funded-seed and seven-good arguments, and the four-agent lemmas used above. The two-agent cut used in the entrance arguments can also be obtained by dealing the goods in decreasing order of the cutter's price, always to its currently lower side. Its new deletion head is at most the old lower-side value, including on a zero-price insertion. This proves the cutter accepts either side; the other agent chooses its preferred whole side. Statements that leave a comparison to a subsequent lemma are local reductions. The original development notes contain additional direct cuts and counterexamples.

- [Part 1. The three-agent and two-agent inputs](#part-1)
- [Part 2. Partial allocations and choices of maximum](#part-2)
- [Part 3. The two-funded private-favorite entrance](#part-3)
- [Part 4. Source promotions with a triple or an old champion pair](#part-4)
- [Part 5. The two-pair promotions and the nonunanimous theorem](#part-5)
- [Part 6. The common-favorite domain and the two final cuts](#part-6)

<a name="part-1"></a>

## Part 1. The three-agent and two-agent inputs

<a name="lemma-02-bare-favorite-peeling"></a>

### A two-way cut on seven goods

### A two-way cut of seven goods with no singleton

Fix one cutter's valuation on seven goods. Let `d` be a maximum atom of value `D`, let `z` be a distinct minimum of the other six, and let `K` be the five-set obtained by discarding `d,z`. A cut into two packets of size at least two that is EFX in both directions exists **if and only if** $v(K)\ge D$.

Necessity: if the packet containing `d` has a mate, deleting that mate exposes `d`. Its opposite packet must pay `D`, and is worth at most the five largest atoms outside `d`. Sufficiency: the cut `{d,z} | K` gives both packets at least `D`. Among all cuts with each packet of size at least two, maximize the smaller receipt, then the smallest physical size of a packet attaining that smaller receipt. Suppose the smaller-value packet strictly envies a deletion in its rival. The rival cannot be a pair, since then its head is at most `D`. Move that exact deleted atom into the smaller packet. The donor still strictly exceeds the old smaller receipt, and both sizes are still at least two. If the atom has positive value, the smaller receipt increases. If it has zero value, the unique smaller-value packet grows by one. Either case contradicts the selected cut. It is impossible for the larger-value packet to strictly envy a deletion from the smaller, by nonnegativity.

<a name="lemma-02-funded-seed-completion"></a>

### Completion from a funded partial allocation on eight goods

Let f_i be row i's largest singleton price over the eight physical goods. If there is a partial literal EFX allocation with receipts at least f_i, there is a complete such allocation. No original receipt above its floor is promised. The hypothesis concerns an **already EFX** partial allocation, not merely a packing that pays the floors. This is an independently checked conditional theorem, not a proof of the full eight-good case.

First work with positive, distinct-subset prices. Select the lexicographically greatest receipt vector U among all floor-paid EFX partial allocations, with any fixed priority. Assume it leaves a free good. No packet is empty or singleton, since appending a free to such a packet introduces only atomic heads and strictly raises its receipt. Therefore the only possible shapes are 222 and 322. At every paired owner its two atoms individually cover any free g in its row, or swapping the cheaper atom for g strictly improves the maximum (all new pair heads are atoms).

**222.** Fix one actual free g. Draw a D-edge i→j when i strictly wants j's whole packet, and an H-edge when i strictly wants a witnessed atom of j plus g, compared with U_i. Neither type has a loop. With no incoming edge a packet can take g. Otherwise a simple cycle exists. A pure D-cycle rotates whole packets; a pure H-cycle rotates requested atoms and retains the other atom in each participant's packet, whose value to its owner is at least g. A mixed simple cycle on three vertices has a single consecutive H-block when read cyclically. Its first H-owner receives the requested atom with g, subsequent H-owners each get the requested atom with their own unsent mate, and each D-owner gets the whole successor packet. The unsent mate of the last H-target becomes free. All outputs are pairs and all participants strictly improve, impossible.

**322.** Whole-envy edges form a DAG, since rotating any strict cycle strictly improves receipts. For each source s, choose a smallest-cardinality subset Z_s of X_s+g that strictly exceeds some row's receipt; call any such row a champion of that subset. Every deletion from Z_s is old-paid by minimality. It contains g, since every row pays the whole source packet, and at least one old atom by the floor. Whenever a champion is reachable from s by whole-envy edges (allowing length zero), rotate along that path: each vertex except its last gets its successor's old packet, and the last gets Z_s. The physical leftovers of X_s become free. All participants improve, with old and new heads paid. In particular a unique source is impossible (it reaches all vertices). For a chosen witness write T_s=Z_s−g and L_s=X_s−T_s. No self-champion implies v_s(T_s+g)≤U_s, hence v_s(L_s)≥v_s(g)>0.

If there are three sources, selecting a champion for each source produces a 2- or 3-cycle of source-to-champion arrows; with two sources use the same construction if both can champion one another's chosen witnesses. Rotate on this cycle, giving each participating owner its incoming T and retaining its own L. Each improves since its retained part pays g. Each changed packet has at least two atoms, and only seven are assigned, so at most one changed packet has more than two atoms. If that packet fails a deletion test, replace its retained L by the unused physical g, giving its owner exactly the incoming witness, which still improves that owner and has all heads old-paid. No other changed packet can have a non-atomic head. These are strict Pareto improvements.

Otherwise there are exactly two sources. If both reach the sink, each must have the other source as champion, excluded. Relabel so that the only whole-envy edge is 1→3. Source 1 can only have row 2 as champion of its chosen witness C=T_1+g. Source 2 can only have row 3 as champion of Q=T_2+g, since a champion at row 1 would give a reciprocal exchange. Thus all other rows pay C or Q whole. Write D=X_3, B=X_2 and W=T_1+L_2. The disjoint output D|W|Q (in row order) improves everyone: row 2 prefers T_1 to T_2, since it strictly wants C but pays Q; row 3 strictly wants Q; row 1 wants D. Also v_3(L_2)<v_3(g) because row 3 pays X_2 whole but strictly wants Q. Thus v_3(W)<v_3(C)≤U_3. Row 2 already pays D and Q whole, row 1 pays Q whole, and row 3 pays D whole. The sole potential failure is from row 1 to W. If W is a pair it cannot fail. Otherwise the size budget, and nonempty T_1,L_1,T_2,L_2, force |W|=3 and |D|=|Q|=2: D a triple makes both source packets pairs, and Q a triple makes L_2 and T_1 singletons.

**Hard case, priority row 2.** Put m=max(v_3(B),v_3(C)). Rows 1 and 3 strictly prefer D to both B and C: for row 1 because D is strictly envied and B,C paid, and for row 3 because B,C are paid and subset values distinct. If m≥f_3, give D to row 1, give row 3 its preferred B or C, and row 2 the other. Row 1 rejects both whole; row 2 receives its old B or better C and pays the other packet's old-paid heads and D whole; row 3 pays the other packet whole and D's atomic heads. If row 2 gets C it improves. Otherwise the exact strict-envy graph is 2→3→1 and L_1 remains free. The unique-source path/witness pivot above raises row 2, regardless of the new arity (the reachability argument only needs a free and a source).
If m<f_3, a row-3 maximum atom is outside B,C and D. Indeed a maximum atom in paired D together with its mate (which pays g) would make D at least Q in row 3. The inventory is the disjoint union D,B,C,L_1, so a maximum atom z lies in L_1. Give D to 1, C to 2 and bare z to 3. Rows 1 and 2 strictly improve and pay their foreign old packets as above; row 3 pays C whole and D's atomic heads from f_3.

**Hard case, priority row 1 or 3.** Put b=max(v_2(D),v_2(Q))≤U_2<v_2(W). If b≥f_2 choose a smallest-cardinality subset Z of W worth more than b at 2, with all its deletions at most b there. If b<f_2 choose Z to be a singleton maximum atom of row 2 in W. It lies there because D,Q are worth less than f_2, and v_2(L_1)<v_2(g)≤f_2 follows from strict promotion C and old payment of X_1. If row 1 pays Z whole from D, assign D|Z|Q. Rows 1 and 3 strictly improve; they pay the rival whole packets (Z⊆W), and row 2 pays D,Q whole from its new floor-paid receipt. Otherwise the singleton branch is impossible (row 1 already pays all atoms at U_1<v_1(D)), so b≥f_2. Give Z to 1, let 2 choose its better D or Q, and give 3 the other. Row 1 pays D,Q whole; row 2 pays Z's heads by minimality and pays the remaining packet by choice; row 3 retains D or gets better Q, pays Z whole and pays the other packet's heads by old payment. Row 1 strictly improves. If row 3 is priority and stays at D, the exact envy graph is 3→2→1, and L_1 is free. Its unique-source pivot strictly improves row 3. This excludes every priority and proves completion for positive generic prices.

**Zeros and ties.** Starting with the given seed, append free goods to empty/singleton packets whenever possible. This preserves all inequalities and floors. If it completes there is nothing to prove; otherwise the greedy step has stopped with all packets of size at least two. For row i and atom j, perturb its price by (1+8·1_{j∈X_i})ε+2^j ε², numbering goods 0 to 7. Its old receipt gains at least 9ε; any foreign deletion head gains at most 7ε to first order, and any foreign singleton only ε. Its own atom is automatically covered. The prepared seed thus remains funded and EFX for small positive ε. Subset values are distinct off finitely many ε by the distinct binary subset sums. Choose a sequence decreasing to zero avoiding those exceptions, apply the positive proof, and pass to a constant physical-allocation subsequence. All literal deletion inequalities (including deletions of physical zeros), floors, and complete inventory are preserved at the limit.

The source/champion pivot is the classical idea of [Chaudhury, Garg and Mehlhorn](https://arxiv.org/abs/2002.05119v3), proved here in the required form. The paired-atom graph argument and floor-preserving hard repairs build on prior project lemmas; the reduction treats any eligible EFX seed, not just a three-pair starting state. The small-arity source reductions and terminal floor repairs do not invoke the general three-agent existence theorem or the Akrami complete-partition potential.

<a name="lemma-02-complete-3x8"></a>

### Complete EFX for three additive agents and eight goods

**Theorem.** For any three finite nonnegative additive valuations on eight distinct indivisible goods, there is a complete allocation such that each row values its own packet at least as much as every rival packet after deletion of any one of its physical goods. The deletion requirement includes a good with zero value to the observer.

This is a size-dependent analytical proof. It uses no solver and does not invoke a general three-agent existence theorem or the published method in folder 01. The funded part uses a classical source/champion operation, credited and proved in its required form in the [funded-seed proof](#lemma-02-funded-seed-completion).

For row i let alpha_i be its greatest singleton price over the entire inventory; a packet **funds** row i when its price is at least alpha_i. Write H_i(S) for the greatest price left by physically deleting one atom of S, with H_i(empty)=0. Nonnegativity gives H_i(S)≤v_i(S) and H_i(S)≤H_i(T) when S⊆T: for each actual deletion from S use the same deletion in T. A **seed** means a partial literal EFX allocation that funds all three rows.

### 1. From a seed, finish

The [funded-seed proof](#lemma-02-funded-seed-completion) completes every such partial allocation while retaining the three atomic floors. Its noncomplete positive maxima have only the shapes 2/2/2 and 3/2/2, because empty packets and singletons can safely take a physical free atom. It eliminates the first shape by paid-pair exchanges and the second by the source/champion operation and arity-specific floor-preserving repairs. The perturbation in that proof retains the actual supplied seed and restores all weak literal inequalities at the limit. In the following assume no seed exists.

### 2. Reserve a shared favorite

Choose one physical favorite in each row. If all three are distinct, assigning their three singletons (and leaving the others free) is a seed. Otherwise at least two rows have a common physical favorite h, and R=G−{h} has seven goods. Name the rows sharing h as A,B, and the remaining row as C. If C also favors h, the labels A,B,C may be chosen freely whenever needed.

The rest of the proof treats both cases with the same construction. It never requires h to pay C's own floor when C has a different favorite. See an alternate direct two-shared-favorite construction.

### 3. A safe funded side transfers safety

Suppose C has a two-way literal EFX cut F | G of R, so C accepts either side against deletions from the other. Suppose F funds C, and each of A and B can pay H_i(F) from bare h.

If any nonempty subset W of G funds A or B, take one of smallest cardinality across both rows. Give W to a sponsoring row, h bare to the other row, and F to C. This is a seed:

- the bare owner pays H(W) by minimum cardinality, and pays H(F) by hypothesis;
- C pays H_C(W)≤H_C(G) from F;
- the sponsor of W funds its row and can therefore pay H(F); its other rival is a singleton.

Hence there is no such W. Both A and B can pay G and its heads from h as well. Give h bare to one, let the other choose its better of F,G, and give C the remaining side. This is complete literal EFX.

### 4. When disjoint funded residual sets exist

Suppose R contains two disjoint **nonempty** sets U,V, each funding some row, possibly the same row. Choose them with smallest total cardinality across all choices of sets and sponsors. Every proper nonempty subset of either chosen set is unfunded at **every** row: otherwise that smaller subset together with the opposite set contradicts minimum total size. Empty deletion heads are zero, so all rows pay every head of U and V from their own atomic floors.

We can either get a seed immediately or choose both sets sponsored by the cutter C:

- If all three favor h and the two sponsors are distinct, assign the sets to their sponsors and h bare to the third. If their sponsor is the same, name that sponsor C.
- If only A,B favor h, let y be C's distinct physical favorite in R. If exactly one sponsor is C, assign the two sets to their sponsors and h to the remaining shared row. If neither sponsor is C, one set excludes y because the sets are disjoint. Keep that set with its shared-row sponsor and replace the other set by {y} sponsored by C. This does not increase total size, so by minimum total cardinality the new pair is still a minimizer. Assign h to the remaining shared row. These are both seeds. The only possibility left has both sets sponsored by C.

In each immediate seed, the three receipts are funded and all heads are paid by the minimum-size property or by the bare singleton. Otherwise, keeping the minimum total size and the common sponsor C, choose a pair maximizing v_C(U)+v_C(V). Every unused atom costs weakly less at C than every initially used atom: replacing a cheaper used atom by a more valuable unused atom would retain funding and total cardinality and strictly improve the sum. The minimum-size conclusion about heads applies to the maximizing pair too.

Starting with U | V, append the remaining goods of R in descending C-price, each time to a side of lesser current C-value. The starting cut is two-way EFX because both sides fund C and each deletion head pays from its floor. At each addition the new good is a least-priced atom of the receiving side, so that side's new head equals its old receipt, paid by the opposite side. The receiver's other comparison only improves. This makes a two-way C cut, both sides still funded, and each side keeps its actual original set.

Take F to be the physically shorter final side. It has at most three goods. Its heads are zero, singletons or pairs. A pair E from F cannot fund A or B: it is disjoint from the original C-funded set in the other side. If it funded an outsider, assign it to that outsider, the opposite original set to C and h bare to the third row. This would be a seed, because E has atomic heads and every original-set head is paid by minimum total size. Thus both outsiders pay every head of F from h. Apply the transfer of Section 3.

### 5. Without any disjoint funded residual sets

Assume no two disjoint nonempty residual subsets are funded, even with the same sponsor. Let C form any two-way EFX cut P | Q of R. For example, start with two empty packets and assign each next atom in descending C-value to the lesser-loaded side. The same least-atom comparison as above proves the cut accepts either side, including zeros and ties.

If either A or B pays both heads from h, give it h bare, let the other choose its preferred residual side, and give the rest to C. Otherwise there is an actual head of one side, say Q, that exceeds its observer A's or B's price of h. Choose a **nonempty** W⊆Q of least cardinality with v_i(W)>alpha_i for some i in {A,B}. Name a sponsor A and the other B.

Give W to A, h bare to B, and R−W to C. This partitions all eight goods. Verify all literal comparisons:

- No row can fund R−W, since W is funded and the two are disjoint. In particular A's receipt on W and B's receipt on h pay all heads of R−W.
- B pays all heads of W by the minimum-cardinality choice across A and B; an empty head is zero.
- C receives all of P, which from the two-way cut already pays H_C(Q)≥H_C(W).
- A and C face bare h, which has zero head.

This gives complete EFX and completes the proof. The argument uses the seven-good residual budget at the shorter-side step in Section 4 as well as the eight-good arities in the funded kernel. All allocations preserve physical identity and full inventory; no numerical sampling is used to prove any case.

<a name="part-2"></a>

## Part 2. Partial allocations and choices of maximum

<a name="lemma-funded-kernel"></a>

### Completion from a funded partial allocation at four agents and nine goods

**Theorem.** Let four agents have nonnegative additive valuations on nine distinct physical goods. For each agent $i$, let $f_i$ be the value of her most valuable good in the entire inventory. Suppose a partial allocation is EFX after every physical one-good deletion and gives each agent value at least $f_i$. Then there is a complete EFX allocation in which every agent still receives at least $f_i$.

The conclusion preserves the four floors. A receipt above its floor in the original allocation can fall.

**Proof.** Among the finitely many funded partial EFX allocations, maximize the vector of four receipts lexicographically in a fixed agent order. Among those attaining that vector, maximize the number of assigned goods. Write $X_i$ for an agent’s packet and $U_i=v_i(X_i)$. If any good is free, a packet of size zero or one could take that good. Every new deletion from the packet would leave at most an atom, and its owner would weakly improve. Every other agent can pay for that atom from her floor. A strict receipt gain improves the vector, and otherwise the extra assigned good breaks the tie. Thus an incomplete maximum must consist of four pairs and one free good $g$. For each $i$, both atoms in $X_i$ have value at least $v_i(g)$ to $i$. Otherwise swapping the cheaper atom for $g$ improves $i$ and preserves all four floors and all deletion inequalities.

Draw two types of directed edges on the four owners. Draw $i\to j$ of type D if $v_i(X_j)>U_i$. Draw $i\to j$ of type H if some $x\in X_j$ satisfies $v_i(\{x,g\})>U_i$, recording such a physical witness. There are no loops. For an H-loop the mate of the witness in $X_i$ already pays for $g$. A vertex with no incoming edge could take $g$, since all deletions of the resulting triple leave either its old pair or one old atom with $g$. This would improve its owner or assign an extra good at the same vector. There is therefore a directed simple cycle.

The following operations produce funded EFX partial allocations. In each case every resulting packet is a pair, so every foreign deletion is covered by the observer’s floor.

- On a cycle consisting entirely of D-edges, give each participant the whole packet of her successor. Each strictly improves.
- On a cycle consisting entirely of H-edges, each participant gives the requested atom to her predecessor, keeps the mate, and takes the atom she requested from her successor. Her retained mate pays for $g$, so every participant strictly improves.
- Suppose a mixed simple cycle has only one consecutive block of H-edges in cyclic order. The first H-owner in the block gives her entire packet to her D-predecessor and receives her requested atom together with $g$. Each subsequent H-owner in the block gives the requested atom to her predecessor, retains her own mate, and receives the atom she requested from her successor. Each D-owner receives her successor’s entire packet. The spare mate in the packet targeted by the last H-edge becomes free. These receipts are disjoint and all participants strictly improve.

Each operation contradicts lexicographic maximality. In particular no cycle of length two or three exists. The sole possible cycle left uses all four rows, with alternating types. Denote its rows in cyclic order by $A,B,C,D$. Its edges are a D-edge $A\to B$, an H-edge $B\to C$ witnessed by $c\in X_C$, a D-edge $C\to D$, and an H-edge $D\to A$ witnessed by $a\in X_A$. An extra edge of either type to a predecessor or to the opposite vertex would close a shorter cycle. Hence each vertex has only its displayed successor as a possible outgoing neighbor.

Every global favorite of $B$ lies in $X_C$. Indeed $v_B(c)+v_B(g)>U_B\ge 2v_B(g)$, so a favorite cannot be the free good $g$. If it belongs to some $X_j$, adding it to $g$ witnesses an H-edge $B\to j$. The only possible destination is $C$. By the same argument every favorite of $D$ lies in $X_A$. In particular, $X_C$ funds $B$, and $X_A$ funds $D$.

If $B$ is not the first agent in the fixed priority order, give $A,B,C,D$, respectively, the pairs

$$
X_B,\quad X_C,\quad X_D,\quad \{a,g\}.
$$

Here $B$ remains funded, and the other three agents strictly improve. The mate of $a$ becomes free. If $B$ is first in priority, instead give the four agents

$$
X_B,\quad \{c,g\},\quad X_D,\quad X_A.
$$

Now $D$ remains funded, the other three strictly improve, and the mate of $c$ becomes free. In both cases the highest-priority agent strictly improves in a funded partial EFX allocation, a contradiction. This proves the theorem directly with ties and zero prices, counting every physical deletion.

The four-pair graph extends the D/H operation in folder 02. The extra four-row argument is the location of the H-owners’ favorites on the alternating cycle and the resulting lexicographic improvement.

The three-agent source is the paired-bundle exchange in the [funded-seed proof in folder 02](#lemma-02-funded-seed-completion).

<a name="lemma-incomplete-shapes"></a>

### The small-bundle reduction for an unrestricted partial EFX maximum

There are four agents, nine distinct goods, and nonnegative additive prices. EFX includes the deletion of a physical good with zero price to the observer. The argument allows zero prices and ties directly.

**Proposition.** A lexicographically greatest partial EFX allocation, with assigned cardinality as the final tie-break, is complete or has one free good and sorted packet sizes $1/2/2/3$, $1/1/2/4$, or $1/1/3/3$. In each of the last two shapes, the two nonsingleton owners are the only sources of whole envy. Their minimum-cardinality champion packets cannot have reciprocal source champions.

Choose a fixed priority order and maximize the ordered receipt vector lexicographically over **all** partial EFX allocations. Break ties by maximizing the number of assigned goods. Write $U_i=v_i(X_i)$ for the old receipts. Assume this maximum is incomplete. Every free good $g$ is individually affordable at every row. Otherwise replacing that row’s packet by bare $g$ would improve its receipt while keeping all foreign comparisons valid. Every atom in a packet of size at least two is individually affordable at every row, using additivity and one deletion of a different atom. An empty packet can take a free good. Each singleton must be strictly envied as a whole at some other row, or adding a free good to it would maintain EFX. A weak improvement from appending a free good always suffices here, because the extra assigned good breaks a tie.

**An unfinished maximum must contain a packet of at least three goods.** Suppose every packet has size at most two. If there is no singleton, all packets are pairs and all their atoms and the sole free good are affordable at every row. This is the [four-pair funded case](#lemma-funded-kernel). Its cycle proof also works for the unrestricted maximum because each improvement in the funded subfamily contradicts the unrestricted maximum with the same priority order and tie-break.

Otherwise choose one singleton owner $s$. At most seven atoms have been assigned. Choose $g$ of least value to $s$ among the free goods and choose another free $g'$ with $v_s(g')\ge v_s(g)$. Use whole-envy D-edges to all packets and witnessed H-edges $i\to j$ for $v_i(\{x,g\})>U_i$ only when the target $X_j$ is a pair containing $x$. Every pair owner values each of her two atoms at least as much as $g$, by the same pair-swap argument as in the funded kernel. There are no loops. A vertex without incoming edges could take $g$ and every resulting deletion would be affordable. Thus a directed simple cycle exists.

The pure D, pure H and single-H-block operations from the funded kernel all strictly improve the participating receipts. They maintain EFX here because a targeted old singleton moves whole, while every newly formed pair exposes only an atom of an old pair or a free good. Previously affordable atoms stay affordable at every row. The remaining alternating four-cycle traverses all agents, so it traverses $s$. Every H target is a pair, which forces the singleton $s$ to be an H-owner. Give $s$ its requested atom with $g'$, the second H-owner its requested atom with $g$, and both D-owners their successor’s whole old packets. The disjoint assignments all improve, and new pair heads are once again individually affordable. This contradiction proves the claim.

**Source reductions.** Orient the whole-envy graph $i\to j$ when $v_i(X_j)>U_i$. It is a DAG since a cycle can rotate whole packets. For each source $S$ and free $g$, there must be some proper subset of $X_S\cup\{g\}$ that a row strictly prefers to its own old receipt. Otherwise every head would be old-paid and $S$ could take $g$. Choose a smallest-cardinality such subset $Z_S$, naming one row that strictly prefers it a champion. Its deletions are old-paid by every row. It contains $g$ because all rows pay the source whole, and it contains an old good because all rows can pay a free good. At least one original atom of $X_S$ is outside $Z_S$, by proper containment. If a champion is reachable from $S$, give each nonterminal on that path its successor’s old packet and the terminal $Z_S$. This is a strict Pareto improvement, with every head old-paid. In particular a unique source is impossible, as it would reach all vertices.

If the whole-envy DAG has precisely two sources $S,T$ and at least two free goods $g,f$, choose a champion of $X_S\cup\{g\}$ by this construction and independently one of $X_T\cup\{f\}$. The first champion is reachable from $T$ and not $S$, the second from $S$ and not $T$. The paths from $T$ and $S$ to those respective champions are vertex-disjoint, because an intersection would make both endpoints reachable from both sources. Rotate both paths simultaneously, using the two different free goods in the corresponding champion packets. This again strictly Pareto improves.

**Remaining shapes.** Singletons are not sources. At least two packets have size at least two, and at least one packet has size at least three. With at most eight allocated goods a maximum must contain a singleton. The unordered possibilities are $1/2/2/3$, $1/1/2/3$, $1/1/2/4$, and $1/1/3/3$. In the second shape the two nonsingletons must be precisely the two sources and there are two free goods, excluded above. In each of the other three shapes there is one free good.

**An additional subcase for two sources and two singleton spectators.** Choose smallest-cardinality champion packets $T_S+g$ and $T_T+g$ for the two sources. Here plus denotes disjoint union. Suppose $T$ champions the first and $S$ champions the second. Put $L_S=X_S-T_S$, $L_T=X_T-T_T$. Each $T_i$ and $L_i$ is nonempty by the proper-containment argument above. Absence of self-championship gives $v_i(L_i)\ge v_i(g)$. Swap into $M_S=T_T+L_S$ and $M_T=T_S+L_T$. Each source strictly improves because its retained part pays for $g$. At $S$, the old payment of $X_T$ whole and strict preference for $T_T+g$ give $v_S(L_T)<v_S(g)$, so $v_S(M_T)<v_S(T_S+g)\le U_S$. The symmetric inequality holds at $T$. Thus only the two singleton spectators could fail a deletion test.

If neither packet fails, the swap itself strictly Pareto improves. If only one packet fails, replace its retained $L$ with the physical $g$, giving its owner its champion witness with all heads old-paid. The other mixed packet is unchanged and is still affordable to its opponent from the old receipt. If both packets fail they must both be triples, since both contain at least two atoms and there are only six source atoms in total. No spectator can object to both, as every observer pays the old sources whole and $v_i(M_S)+v_i(M_T)=v_i(X_S)+v_i(X_T)\le 2U_i$. Take distinct spectators $u,v$ objecting to an actual pair head $K\subset M_S$ and $J\subset M_T$, respectively. Such a pair exposes only affordable old atoms.

If $S$ reaches $u$ by whole envy, rotate the path from $S$ to $u$, giving $u$ the desired $K$. Give $T$ its champion $T_S+g$, which is disjoint from $M_S$. All changes are improvements with old-paid heads. Use the symmetric operation if $T$ reaches $v$. Otherwise $u$ is reachable only from $T$ and $v$ only from $S$. Rotate those disjoint paths, giving $u$ and $v$ their respective disjoint pair heads. All participants again improve. Reciprocal source championship is therefore excluded in these two-singleton shapes.

**Source champions in shape $1/2/2/3$.** A directed cycle of two or three sources in which each champions its predecessor’s minimum packet is also impossible here. Each participant receives its predecessor’s $T$ together with its own $L$, which pays for $g$ at its owner. All participants strictly improve. Both parts are nonempty, so every changed packet contains at least two atoms. The original nonsingletons had just one atom in excess of two per packet. The changed packets collectively use their own original atoms, so at most one of them has more than two. Every changed pair has only affordable atomic heads. If the remaining changed packet fails, replace its retained $L$ by $g$ to give its owner the exact champion witness. All its heads are old-paid. Thus the source-to-champion relation cannot contain a cycle entirely on sources in any of the three remaining shapes. The outstanding configurations involve a nonsource champion. If the shape is $1/2/2/3$ with three sources, that nonsource is the singleton.

In that three-source case, direct one edge from a chosen champion to each source. Add a whole-envy edge into the singleton owner $d$. Every vertex has an incoming edge. By the preceding paragraph, a simple cycle uses $d$. Its order is $d,s_1,\ldots,s_k,d$, with a whole-envy edge at the end and a champion edge on every other step. Give $d$ its witness $T_{s_1}+g$, each intermediate source $s_j$ its requested $T_{s_{j+1}}+L_{s_j}$, and $s_k$ the old singleton. Each gains strictly, and their allocations are disjoint. The singleton and the exact witness have old-paid heads. Every intermediate packet has two atoms except possibly one triple, since only one of the source top or leftover parts can have two atoms. Hence a surviving cycle must have an intermediate triple that fails an actual two-atom deletion comparison. In particular the construction succeeds if the original triple source is off the cycle, if its two-atom part appears in $d$'s witness, or if it is the terminal source's unused leftover. This isolates the obstruction to that cycle move.

In either two-singleton shape, if both chosen champions are singleton owners, they must be distinct and reached exclusively from opposite sources. With four vertices the whole-envy graph then consists of precisely two source-to-singleton edges. The two singleton owners pay every atom and each holds its own favorite. The source that envies a given singleton pays all other atoms and strictly prefers that singleton even to its own receipt. Thus each envied singleton is a physical favorite shared with its source.

<a name="lemma-common-favorite-seed"></a>

### Recognizing a funded seed after reserving a common favorite

The following are equivalent.

1. Some partial allocation of the nine goods is EFX and pays all four global floors.
2. On $R$, three of the four agents admit a partial allocation that is EFX among those three and pays each its global floor.

**Proof.** From a four-agent seed, drop the owner of $h$, or any one owner if $h$ was unassigned. The other three bundles prove condition 2.

Conversely, keep the three supplied physical bundles as three disjoint sets of available goods. Within each, one may retain any subset. Among all ways to put distinct agents in those three positions, with the three receipts funded and mutually EFX, minimize the total number of goods retained. The supplied assignment shows that the minimum exists. Give bare $h$ to the agent $d$ outside those positions.

If $d$ objects to any deletion in one of the three bundles, select a physical deletion of greatest value to $d$ over all three bundles. Its remainder $W$ gives $d$ strictly more than $f_d$ and pays every head of the other two bundles at $d$. Put $d$ in that position with $W$ and leave its previous owner outside the three positions. Each continuing owner faces a subset of the packet it previously accepted, so still pays its new heads. The three positions are mutually EFX and funded, with one fewer retained good. This contradicts the minimum. Hence $d$ pays all heads from $h$. The three continuing agents face an empty head after deleting $h$, so we have a four-agent seed. The [four-agent completion lemma](#lemma-funded-kernel) now gives complete EFX.

The argument keeps the physical goods in their original three sets even as their owners change. The equivalence is a test for a three-agent **partial** allocation on $R$ paying the **global** floors. Applying folder 02 to the residual instance immediately guarantees internal EFX, but the residual maximum singleton price can be strictly smaller than $v_i(h)$.

**Consequence for the unresolved case.** With a common favorite and no seed, every choice of three agents and every internally EFX division of the eight remaining goods leaves at least one of those three strictly below its price of $h$. A shared-favorite proof must accommodate such a row.

For arbitrary $h$, the same minimization shows that a mutually EFX partial allocation on $R$ paying three distinct owners their values of $h$ extends to a partial four-agent EFX allocation with $h$ bare and all four receiving at least their respective values of $h$. The global-floor completion theorem applies when all four resulting receipts meet their global floors.

The three-agent starting notion of a funded seed comes from the [folder 02 funded-seed lemma](#lemma-02-funded-seed-completion). The rotating fourth owner and shrinking three fixed physical sets give the equivalence above.

### Exact relation at every funding level

**Theorem.** Fix any physical good $h$. Temporarily use the thresholds $b_i=v_i(h)$ in all four rows. Let $m_4$ be the largest number of rows meeting these thresholds in a partial four-agent EFX allocation of the nine goods. Let $m_3$ be the largest number meeting the same thresholds in a partial three-agent EFX allocation on $R=G\setminus\{h\}$, maximizing over the choice of three agents as well as their disjoint bundles. Then
$$
m_4=1+m_3.
$$
A maximizing count on four rows can be achieved with $h$ bare. For a common favorite these thresholds are exactly the four global favorite floors.

For the upper bound, start from any four-agent allocation realizing $m_4$. Drop the owner of $h$, or any one row if $h$ was free. The three remaining bundles lie in $R$ and remain mutually EFX. At most one receipt meeting its threshold has been lost.

For the lower bound, among all choices of three rows and residual partial EFX allocations meeting $m_3$ thresholds, select one that uses the fewest goods. Put $h$ alone at the fourth row $d$. If $d$ fails a deletion, take an actual head $W$ of maximum $d$-value over all three bundles. It satisfies $v_d(W)>b_d$. Give $W$ to $d$ and drop the previous owner of its packet from the residual triple. The two continuing owners face a smaller packet, while $d$ can pay every head of their packets by the choice of $W$. The residual triple remains mutually EFX. Its number of receipts meeting thresholds has stayed the same or increased, because $d$ meets its threshold and at most one former owner was dropped. It also uses one fewer good. Either possible count contradicts the selection. Thus the excluded row pays every head from $h$, adding one threshold to $m_3$. This proof uses physical deletion even if the deleted good costs zero.

**Complete EFX when the maximum funded count is one.** If $h$ is a common favorite and no partial four-agent EFX allocation funds two rows, reserve $h$ for any chosen $d$. Take any complete EFX allocation of the eight other goods among the remaining three, as supplied by folder 02. If $d$ owes a deletion, assign its maximum-valued head to $d$ and drop the former owner from the residual triple, exactly as above. This produces a partial mutually EFX triple on $R$ with $d$ funded, hence $m_3\ge1$ and $m_4\ge2$, a contradiction. Consequently **every** such residual EFX division completes with the chosen $d$ on $h$.

At the maximum in the [unrestricted shape reduction](#lemma-last-unfinished-shape), exactly one funded row would imply that all four favor the bare good. The preceding argument settles that case. The only unresolved funding counts in the one-free-good shape $1,2,2,3$ are therefore two and three.

### Global floors when the agents outside the favorite group have different representatives

For a physical good $h$ put $R=G\setminus\{h\}$ and now use the **global** floors $f_i=\max_{g\in G}v_i(g)$ in both optimization problems. Suppose the agents who do not favor $h$ can select pairwise distinct physical favorites. This holds whenever at least three agents favor $h$. Write $M_4$ for the maximum number funded in a partial four-agent EFX allocation and $M_3(R)$ for the corresponding maximum over partial EFX allocations on $R$ to any three distinct agents. Then
$$
M_4=1+M_3(R).
$$
The excluded agent or the holder of $h$ need not be fixed.

**Proof.** Dropping the owner of $h$, or any one owner if $h$ is free, proves $M_4\le1+M_3(R)$. For the reverse inequality choose a residual triple reaching $M_3(R)$ with the fewest goods assigned. Its excluded row $d$ can pay every deletion head of the three packets from $f_d$. Otherwise give $d$ a most valuable actual head and drop that packet's old owner. The new triple is EFX, since $d$ pays all other heads and the continuing owners face a subset of an old packet. It funds at least as many rows and uses fewer goods.

If $d$ favors $h$, give it bare $h$ and finish. Otherwise let $y_d$ be its chosen favorite representative. If $y_d$ is free in $R$, assign it bare to $d$ and finish, leaving $h$ free if necessary. If $y_d$ is assigned, replace its entire packet by the singleton $\{y_d\}$ at $d$, displacing the previous owner and keeping a residual triple. This is EFX by the preceding head bound. The number funded cannot fall. Minimality of the number of goods forces the old packet to have been a singleton. Maximality of the number funded forces the displaced owner to have been funded. The new triple therefore has the same two optimal quantities, so the head bound applies anew at its excluded row.

Continue the same operation. Each replacement seats one previously excluded agent on its chosen favorite. No later replacement displaces such a seated agent, because the representatives of the agents outside the $h$ group are distinct. There are finitely many such agents, so a free favorite or an $h$-fan is eventually available. The fourth funded receipt proves the equality. Every deletion and every comparison uses the actual nonnegative prices, including ties.

**Consequence for the two-funded last shape.** At least three agents favor its bare $h$. If $M_4=2$, then $M_3(R)=1$: no internally EFX residual triple, of any three agents with any partial packets, can pay two of their original global floors. This includes the three-to-one favorite pattern, even when the private favorite is very expensive. The [guarded residual-cut argument](#lemma-guarded-residual-cut) uses this constraint.

<a name="lemma-two-favorite-groups"></a>

### Two favorite groups give a complete allocation or a three-funded entrance

Let two agents share $h$ and the other two share a different favorite $y$. Let $L$ be the seven goods outside $h,y$.

### A complete allocation or a three-funded partial allocation

**Theorem.** Under the two-group favorite hypothesis alone, either there is a complete EFX allocation with $h,y$ bare, or a partial EFX allocation funds at least three agents. In particular, if no partial EFX allocation funds three, both favorites can stay bare in a complete allocation.

Give $h,y$ to one member of each group. Let their peers divide the seven other goods into nonempty EFX packets by cut and choose. A two-way cut can be obtained by maximizing its smaller value and then the smallest cardinality of a minimum-value side, as in the two-agent proof. A nonempty cut is available even at zero prices.

If both singleton owners pay all heads, stop. Otherwise call an offending packet $X$ and the other packet $Y$. Within $X$ choose a nonempty set $K$ of smallest cardinality which funds some row $u$. Such a set exists because an actual deletion costs its observer more than its favorite. Every head of $K$ is paid from every global floor. Put $M=L\setminus K$. It contains $Y$, so its old owner $j$ can pay $H_j(K)$ from $M$, by the old two-agent EFX comparison and physical inclusion.

Call the group of $u$ the first group. Choose a row $s$ from the second group, taking $s=j$ if $j$ belongs there. Look for a nonempty $P\subseteq M$ that either pays $H_s(K)$ at $s$ or funds some row. If any exists, take one of minimum cardinality over both tests. Every head of $P$ is then globally floor-paid. Moreover $v_s(K)\ge H_s(P)$, since each nonempty deletion is below $H_s(K)$ at $s$ and an empty deletion costs zero.

- If $s$ can pay $H_s(K)$ from $P$, give $K$ to $u$, $P$ to $s$ and each favorite to the remaining member of its group. The other three agents are funded and all heads are covered.
- Otherwise $P$ has a sponsor. If a sponsor belongs to the second group, give that sponsor $P$, give $u$ the packet $K$, and assign the two favorites within their groups. This funds all four. If the sponsor belongs to the first group, give it $P$, give $s$ the packet $K$, and assign the favorites within the groups. The sponsor and the two singleton owners are funded. The minimum choice of $P$ is exactly what lets $s$ accept $K$ against $P$.

If there is no such $P$, then $M$ is below every global floor and $v_s(M)<H_s(K)$. Since $Y$ is nonempty, $M$ is an admissible test set. Consequently $j$ belongs to the first group: otherwise $s=j$ and the initial cut already shows $v_s(M)\ge H_s(K)$. Give $M$ to $j$ and $K$ to $s$. The other two agents receive their group favorites. Agent $j$ pays the heads of $K$ by the initial cut; $s$ pays all of $M$; and the singleton owners pay the heads of both packets. This uses all nine goods and proves the dichotomy.

<a name="lemma-three-funded-two-groups"></a>

### A three-funded start with two favorite groups

Suppose the four rows form two pairs with distinct strict favorite goods. Thus both members of each group have its designated good as their unique favorite. Ties among other goods and zero prices are allowed. For row $i$ write $f_i$ for the value of its favorite and $H_i$ for the largest physical deletion head. A partial EFX allocation is assumed to fund at least three rows. If all four can be funded at once, the four-agent funded-seed completion theorem applies. Otherwise the maximum possible funded count is three.

Choose a group $B$ whose two members are funded in some three-funded partial EFX allocation, and call the other group $A$. Among the three-funded allocations that fund all of $B$, maximize lexicographically the receipts of both $B$ rows first (in either fixed order), then both $A$ receipts, then the number of assigned goods. Strict Pareto improvements remain admissible or produce a four-funded seed. The [cycle and source reductions for the three remaining shapes](#lemma-incomplete-shapes) therefore still apply. In particular, among the small-packet cycle repairs the sole possible sacrifice occurs on four funded pairs, which would itself be a four-funded seed.

### Elimination of both two-singleton shapes

At an incomplete maximum every singleton is strictly wholly envied; otherwise it could take a free good. The sole unpaid row $S$ is the only agent capable of strictly envying a singleton. It must therefore own a nonsingleton and strictly envy both singleton packets when there are two. In either shape $1/1/2/4$ or $1/1/3/3$, the two nonsingletons are the only sources, so the whole-envy graph consists of the two arrows from $S$ to the singleton owners. Each singleton owner is funded, hence holds its own strict favorite; the two singleton goods are exactly the two group favorites $h_A,h_B$. Call the $A$ singleton owner $D$, the $B$ singleton owner $E$, and the second source $T\in B$.

Write $X=X_S$, $Y=X_T$ and $g$ for the free good. The source $S$ reaches every row other than $T$, so an old-paid minimum champion packet $K\subset X+\{g\}$ can have only $T$ as champion. It gives $T$ strictly more than $U_T=v_T(Y)$ and each row's old receipt covers its heads. Define $L=(X\cup Y\cup\{g\})-K$, which contains $Y$.

Seek a nonempty subset $P\subseteq L$ satisfying at least one of:

- $v_i(P)\ge H_i(K)$ for some $i\in\{S,D\}$.
- $v_T(P)>U_T$.
- $v_E(P)>U_E$.

If such subsets exist, take one of minimum cardinality across all tests. All its heads are old-paid: for $S,D$, absence of the first trigger on nonempty proper subsets gives $H_i(P)\le H_i(K)\le U_i$; for $T,E$ use their own receipt tests. Empty heads are zero.

If the first trigger holds, give $P$ to an accepting $A$ row, $h_A$ to its peer, $K$ to $T$ and $h_B$ to $E$. The $A$ favorite holder receives at least its old value, and the other accepts $K$ by the trigger. If the second holds, give $P$ to $T$, $K$ to either $A$ row, $h_A$ to the other and $h_B$ to $E$. The $A$ row receiving $K$ pays $H_i(P)$ by minimality. In each case $T$ improves, $E$ retains its old receipt, and at least three remain funded. If the third trigger holds, give $K$ to $T$, $P$ to $E$, $h_A$ to $D$ and $h_B$ to $S$. Agent $S$ strictly envied that singleton, both $B$ rows improve, and all new nonsingleton heads were old-paid. Each construction yields lexicographic progress in the chosen family or a four-funded seed.

If no trigger exists, allocate $K$ to $S$, $h_A$ to $D$, $L$ to $T$ and $h_B$ to $E$. The two $A$ rows both value $L$ below their deletion head of $K$, so $S$ pays $L$ from $K$ and $D$ pays it from its favorite. Agent $E$ pays $L$ whole. All three old receipts paid $H(K)$ where needed, and $T$ retains at least its old $Y$ value. This is complete EFX. Therefore both two-singleton shapes are resolved.

### A transfer with one fixed $B$ packet in shape $1/2/2/3$

Let $S$ still be the sole unpaid row, the other $A$ row holding bare $h_A$. Suppose $S$ is a source whose old-paid minimum packet $K\subseteq X_S+\{g\}$ is championed by $T\in B$. Write $Y$ for the old packet of its peer $E\in B$. The pile $L$ of residual goods outside $K,Y,\{h_A\}$ contains the entire old packet of $T$.

Assume one of the $A$ rows accepts $K$ against $H(Y)$, and one of the $A$ rows (possibly the same) accepts $Y$ against $H(K)$. Put $b_i=\max(H_i(K),H_i(Y))$ in each $A$ row. Both heads were affordable from that row’s old receipt. Call a subset $P\subseteq L$ qualifying if $v_i(P)\ge b_i$ at an $A$ row, or $v_T(P)>U_T$, or $v_E(P)>U_E$. As in the preceding proof, a minimum-cardinality qualifying nonempty subset has all heads old-paid, with the two $A$-row heads at most $b_i$.

If an $A$ row qualifies, give that row $P$, its peer $h_A$, $T$ its champion $K$ and $E$ its old $Y$. If $T$ qualifies, give $P$ to $T$, $Y$ to $E$, $K$ to an $A$ row that accepts it versus $Y$, and $h_A$ to its peer. This $A$ recipient's $K$ is worth at least $b_i$ and covers $P$ as well. If $E$ qualifies, give $K$ to $T$, $P$ to $E$, $Y$ to an $A$ row that accepts it versus $K$, and $h_A$ to its peer. Now $Y$ pays $P$ at its $A$ recipient for the same reason. The two $B$ rows weakly improve with at least one strict gain, and the favorite holder in $A$ funds a third receipt. All other foreign heads are old-paid. If no subset qualifies, give $K$ to a $K$-accepting $A$ row, $h_A$ to its peer, $L$ to $T$ and $Y$ to $E$. Both $A$ rows and $E$ pay $L$ whole from the absence of qualifying subsets; the $A$ recipient pays $Y$ by its choice. $T$ retains at least its old receipt. This complete EFX partition resolves the stated subcase.

<a name="lemma-three-funded-general"></a>

### From three funded agents to a single unfinished shape

A four-funded seed already gives complete EFX by the [funded completion theorem](#lemma-funded-kernel). Assume that the maximum number of funded rows in a partial EFX allocation is three. For each agent put $f_i=\max_{g\in G}v_i(g)$ and $U_i=v_i(X_i)$. Use $\rho_i=U_i/f_i$ when $f_i>0$, and $\rho_i=1$ when $f_i=0$. A zero-price row is always funded.

Among partial EFX allocations first maximize the number funded, then maximize the two largest normalized receipts in descending lexicographic order, then the ordinary receipt vector in any fixed row order, and finally the number of assigned goods. A strict Pareto improvement still makes progress. The [small-bundle and source reductions](#lemma-incomplete-shapes) apply: the only earlier exchange that can lower a receipt occurs on four funded pairs, already excluded. An incomplete maximum thus has only one free good, and has shape $1,2,2,3$ or $1,1,2,4$ or $1,1,3,3$.

### Eliminating two singleton packets

Let $S$ be the sole unfunded row. Every free good is individually affordable at every row; otherwise replacing its packet by the free singleton strictly improves it. Each singleton in an incomplete maximum is strictly envied as a whole, since otherwise it could take a free good. Only $S$ can strictly envy a singleton. So $S$ owns a nonsingleton and envies both singleton owners if there are two. Each global favorite of $S$ is bare: a mate would expose it, and a free favorite would be unaffordable. Choose one such good $h$. Its funded singleton owner $D$ also favors $h$. Let $E$ own the other singleton $k$, which is a favorite of $E$. Let $T$ be the other nonsingleton owner.

In the two-singleton shapes $S,T$ are the two sources of strict whole-bundle envy, by the source reduction. The only edges are from $S$ to $D,E$. With free good $g$, select a smallest-cardinality subset $K$ of $X_S\cup\{g\}$ that strictly improves some row. Such a proper subset exists since $S$ cannot simply receive $g$. All heads of $K$ are old-paid. A champion reachable from $S$ would give a strict Pareto improvement by the source-path operation, so its champion must be $T$. In particular $v_T(K)>U_T$. Let $L=(X_S\cup X_T\cup\{g\})\setminus K$, which contains $X_T$.

Seek a nonempty $P\subseteq L$ satisfying any of the following tests.

1. $v_i(P)\ge H_i(K)$ for some $i\in\{S,D\}$.
2. $v_T(P)>U_T$.
3. $v_E(P)>U_E$.

If there is such a set, take one of smallest cardinality over all tests. Every head is old-paid. At $S,D$ we also have $H_i(P)\le H_i(K)$ from the first test and its minimality. Empty heads cost zero.

- In test 1, give $P$ to the accepting row, $h$ to its peer in $\{S,D\}$, $K$ to $T$, and $k$ to $E$. The owner of $P$ pays the heads of $K$. The other three are funded and can pay every head from their old receipts or better.
- In test 2, give $P$ to $T$, $K$ to either of $S,D$, $h$ to the other and $k$ to $E$. At the owner of $K$, its receipt pays $H_i(P)$ by minimality. The other three are funded, and all old head payments still suffice.
- In test 3, give $P$ to $E$, $K$ to $T$, $h$ to $D$ and $k$ to $S$. Row $S$ strictly envied $k$. All receipts weakly improve, all nonsingleton heads are old-paid, and at least three agents are funded.

In all three cases $T$ strictly improves. Its old normalized receipt was a largest one: $\rho_T\ge1$, the singleton owners had ratio exactly $1$, and $\rho_S<1$. A strict champion $T$ has $f_T>0$. Each exchange therefore increases the largest normalized receipt or produces four funded rows. Both are impossible at the chosen maximum. This is the step that allows arbitrary favorite patterns; $T$ need not favor either singleton.

If no test succeeds, give $K$ to $S$, $h$ to $D$, $L$ to $T$ and $k$ to $E$. In both $S,D$ rows, $L$ is below $H_i(K)$, already paid by their new receipts. Agent $E$ pays $L$ whole and the old-paid heads of $K$. Agent $T$ keeps at least $U_T$ because $X_T\subseteq L$, so it pays every head it faces. This is a complete EFX allocation.

### What remains with one singleton

At shape $1,2,2,3$, write $h$ for the singleton, $D$ for its owner, $S$ for the unpaid row and $T,E$ for the other two funded owners. Both $S,D$ favor $h$. The two funded nonsingletons $T,E$ realize the two largest normalized receipts, including possible ties at $1$. An exchange that keeps them both weakly better off, with one strict gain, and leaves one of $S,D$ funded strictly improves the objective. This remains true when the identity of the funded $h$-owner changes.

If $S$ is a source, it reaches itself and $D$, so every minimum champion packet $K\subseteq X_S\cup\{g\}$ is championed by one of the other two rows. Call that row $T$ and put $Y=X_E$. The [protected-packet transfer](#lemma-three-funded-two-groups) applies under exactly its two acceptance tests. Its proof requires only that $S,D$ share $h$, that the two heads are old-paid and that $T,E$ weakly improve with at least one strict gain. It gives complete EFX or contradicts the maximum. If the transfer fails, both $S,D$ reject $K$ against $H_i(Y)$, or both reject $Y$ against $H_i(K)$. These are statements about the same physical packets in both rows.

If $S$ is not a source, the two sources are the two remaining nonsingletons. At least one reaches $S$ and hence $D$. If both do, each can have only the opposite source as champion, a reciprocal source cycle already excluded in this shape. The whole-envy graph must therefore be $P\to S\to D$ with the other source $Q$ isolated. Let $K$ be a minimum champion subset of $X_P\cup\{g\}$; only $Q$ can champion it. Put $Y=X_S$, which $P$ strictly prefers to its old receipt. The same transfer now uses $T=Q$, $E=P$, and $Y$ as the packet available to $E$. It is disjoint from $K$, already has old-paid heads, strictly improves $E$, and the residual pile contains $X_Q$. The construction in the linked proof uses only these properties of $Y$. Row $S$ already accepts $Y$ against $K$ since $Y$ is its old packet. Thus failure here requires **both** $S,D$ to value $K$ strictly below their respective $H_i(Y)$.

<a name="lemma-common-favorite-low-funding"></a>

### Both two-singleton shapes with a common favorite

**Theorem.** Suppose four nonnegative additive agents share a physical favorite $h$ among nine goods. At the partial optimum specified below, either two-singleton shape $1,1,2,4$ or $1,1,3,3$ gives a complete EFX allocation. This includes every case with at most two simultaneously funded receipts. Ties among favorite goods are allowed.

Write $f_i=v_i(h)$ and $H_i(B)$ for the largest value at $i$ left after physically deleting one good from $B$, with $H_i(\varnothing)=0$. If some $f_i=0$, the entire row is zero, and the one-uniform-row theorem applies. Under a strict common favorite every $f_i>0$, since the other eight prices are nonnegative and strictly smaller. Henceforth all $f_i$ are positive.

Among all partial EFX allocations, maximize the number of funded rows ($U_i\ge f_i$). Subject to this, maximize the four normalized receipts $r_i=U_i/f_i$ sorted in descending order, lexicographically. Finally maximize assigned cardinality. Strict Pareto improvements preserve funded count or increase it and improve the normalized ordering if the count is equal. Thus the Pareto source/path and reciprocal-champion reductions of the [small-bundle proof](#lemma-incomplete-shapes) apply. A state funding all four gives a complete solution by the [funded kernel](#lemma-funded-kernel).

### Two sources and two singletons

Suppose the incomplete maximum has one of the stated shapes. There is one free good $g$. Every row pays each free good individually, since otherwise taking that good alone would strictly improve that row and preserve every other comparison. Every row pays an individual atom of every nonsingleton packet, by physical deletion and nonnegativity. Since some row is unfunded, the common favorite $h$ is therefore a singleton. Call its owner $F$. The other singleton $x$ has owner $d$.

The two nonsingleton packets, denoted $X,Y$, are the two sources of whole envy. In brief, each singleton has an incoming whole-envy edge or it can take $g$. Whole-envy cycles would yield Pareto improvements, and a unique source is excluded by the source-to-champion path improvement. For either source there is a minimum-cardinality packet within its old bundle plus $g$ that some row strictly prefers to its old receipt. All its physical deletion heads are old-paid in every row. Its champion cannot be reachable from that source, and the two sources cannot reciprocally champion one another's chosen minimum packets in these two shapes. The [small-bundle proof](#lemma-incomplete-shapes) proves these facts for the actual physical packets.

Select a source $S$ that strictly envies $x$. Such a source exists because $x$ needs an incoming edge and $F$, holding a global maximum singleton, cannot envy it. Let $S$ own $X$, and let $T$ own $Y$. Since $v_S(h)\ge v_S(x)>U_S$, the row $S$ is unfunded and has edges to both singleton owners. The minimum packet $K\subseteq X\cup\{g\}$ must therefore have $T$ as champion. In particular $v_T(K)>U_T$, and every row pays $H_i(K)$ from $U_i$. Both $S$ and $d$ can pay old deletion heads from $x$, since $v_S(x)>U_S$ and $v_d(x)=U_d$.

The two repairs below use only physical disjoint subsets. The four displayed assignments are in the fixed row order $S,T,d,F$. An entry $h$ or $x$ means that singleton alone.

### When $r_T\ge r_S$

Let $L=(X\cup Y\cup\{g\})\setminus K$, which contains $Y$. Search for a nonempty $P\subseteq L$ meeting any of the four tests below.

$$
v_d(P)>U_d,\qquad v_T(P)>U_T,\qquad
v_S(P)\ge H_S(K),\qquad v_F(P)\ge H_F(K).
$$

If possible, choose $P$ of smallest cardinality across all four tests. Its physical heads cost at most $U_d,U_T,H_S(K),H_F(K)$ at the corresponding rows. This holds for empty heads as well since every threshold is nonnegative. Use any qualifying row in the table.

| Qualifying row | $S$ | $T$ | $d$ | $F$ |
|---|---|---|---|---|
| $d$ | $x$ | $K$ | $P$ | $h$ |
| $T$ | $K$ | $P$ | $x$ | $h$ |
| $S$ | $P$ | $K$ | $x$ | $h$ |
| $F$ | $h$ | $K$ | $x$ | $P$ |

The two singleton owners pay the heads of $P,K$ using the displayed bounds and their old receipts, or their global floor at $h$. The owner of $P$ pays $H_i(K)$ by its test or by improving on an old receipt that already paid that head. The owner of $K$ pays $H_i(P)$ because it improves at $T$, or because $H_S(P)\le H_S(K)\le v_S(K)$ when $S$ receives $K$. These checks establish EFX in all four assignments.

In each row of the table $T$ strictly improves and $d$ retains or improves its receipt. The old $S$ is unfunded. No funding is lost, since $F$ keeps its favorite except in the last row, where $S$ gets it. To compare sorted receipts in the last row, match the old normalized score 1 at $F$ with the new 1 at $S$. In the other rows $F$ stays at 1. The only remaining old score that could be lost is $r_S\le r_T$, while the new $T$-score strictly exceeds $r_T$. Thus, if the funded count did not rise, the sorted normalized vector strictly improves. Each partial assignment contradicts maximality.

If there is no qualifying $P$, use the complete allocation

$$
(K,L,x,h).
$$

The row $T$ retains at least $U_T$ because $Y\subseteq L$, and hence pays $H_T(K)$. At $d$, the whole of $L$ is worth at most $U_d=v_d(x)$. At $S,F$, it is worth less than $H_i(K)$, which the receipt $K$ or $h$ pays. The frozen singleton owners already paid all heads of $K$.

### When $r_S>r_T$

Now $r_T<r_S<1$, so $T$ is unfunded and strictly envies $h$. A minimum packet $Q\subseteq Y\cup\{g\}$ can be championed only by $d$. The owner $T$ and the reachable $F$ are excluded by the source path improvement, and $S$ is excluded by the reciprocal source-champion reduction since $T$ champions $K$. Thus $v_d(Q)>U_d$ and all heads of $Q$ are old-paid.

Let $L'=(X\cup Y\cup\{g\})\setminus Q$, which contains $X$. Search for a nonempty subset $P\subseteq L'$ of minimum cardinality across the four tests below.

$$
v_S(P)>U_S,\qquad v_d(P)>U_d,\qquad
v_T(P)\ge H_T(Q),\qquad v_F(P)\ge H_F(Q).
$$

Its heads cost at most $U_S,U_d,H_T(Q),H_F(Q)$ respectively. If such $P$ exists, use a passing row.

| Qualifying row | $S$ | $T$ | $d$ | $F$ |
|---|---|---|---|---|
| $S$ | $P$ | $Q$ | $x$ | $h$ |
| $d$ | $x$ | $Q$ | $P$ | $h$ |
| $T$ | $x$ | $P$ | $Q$ | $h$ |
| $F$ | $x$ | $h$ | $Q$ | $P$ |

The owner of $P$ pays $H_i(Q)$ from its trigger or a strict improvement over its old receipt. The owner of $Q$ either strictly improves at $d$ or pays $H_T(P)\le H_T(Q)$ at $T$. The singleton owners pay both nonsingleton heads by the old-payment inequalities and the choice of $P$. In particular the first assignment leaves $d$ on its original $x$, so it requires neither $T$ nor $F$ to accept an $x$-singleton. Every assignment is EFX.

The row $S$ strictly improves and $d$ keeps or increases its receipt. The row $T$ started unfunded. The $h$-singleton either stays at $F$ or supplies its former normalized score 1 at $T$. No funded receipt is lost in the count. After retaining or matching that 1, the only other potentially lost old score is $r_T<r_S$. The strict gain at $S$ therefore improves the sorted vector if funded count stays equal. This again contradicts maximality.

If no $P$ qualifies, the complete allocation is

$$
(L',Q,x,h).
$$

Since $X\subseteq L'$, $S$ pays $H_S(Q)$ from at least its old receipt. The row $d$ pays $L'$ whole from $x$, and both $T,F$ value $L'$ below their $H_i(Q)$. Their own $Q,h$ receipts cover that amount. The singleton owners pay the old-paid heads of $Q$. All nine goods are assigned.

<a name="lemma-last-unfinished-shape"></a>

### The low-funded shape with one private favorite

Write $f_i=\max_g v_i(g)$. For the positive profiles in this stage put $r_i=U_i/f_i$ for the receipt $U_i$ of each agent in a partial EFX allocation. Maximize the number of funded agents, then the four normalized receipts sorted in descending order lexicographically, then the number of assigned goods. The set of allocations is finite. Every strict Pareto improvement advances this objective. A [four-funded seed](#lemma-funded-kernel) settles the instance even if its completion changes some receipts.

The [arity and source argument](#lemma-incomplete-shapes) now leaves $1,2,2,3$, $1,1,2,4$, and $1,1,3,3$. Its only use of a receipt sacrifice was for four funded pairs, already settled. If three agents are simultaneously funded, the [three-funded reduction](#lemma-three-funded-general) eliminates the last two shapes. Its exchanges either produce four funded agents, improve the largest two normalized receipts lexicographically, strictly Pareto improve the receipts, or append a good at equal receipts. All such comparisons remain valid for the objective here.

### Favorite patterns when at most two agents can be funded

Select a physical favorite for each agent. Three or four different selected goods give a three-funded partial EFX allocation immediately, by assigning three distinct favorites as singletons and leaving the fourth bundle empty. Two goods selected twice each give a complete allocation or a three-funded start by the [two-group theorem](#lemma-two-favorite-groups). One good selected by all four gives the [common-favorite elimination of both two-singleton shapes](#lemma-common-favorite-low-funding).

It remains to consider three agents selecting $h$ and a private agent $p$ selecting $y\ne h$. If $p$ also favors $h$, use the common-favorite proof. If any of the three $h$-agents also favors $y$, group that agent with $p$ at $y$ and use the two-group theorem. Thus we may assume $v_p(y)>v_p(h)$ and every $h$-agent strictly prefers $h$ to $y$. Other ties are unrestricted.

Suppose the maximum now has two singletons. With three $h$-agents and at most two funded rows, some $h$-agent is unpaid. Each free good and each atom of a nonsingleton is individually affordable at every row of an incomplete maximum, so $h$ is bare. Its owner $F$ must be an $h$-agent. If $p$ owned $h$, then $p$ would be unfunded and its more valuable favorite $y$ would have to be the other bare good. Its $h$-agent owner would strictly envy $h$ and $p$ would strictly envy $y$. Swapping the two bare packets would strictly Pareto improve.

Denote the other singleton by $x$, its owner by $d$. The nonsingleton owners are the two sources of whole-bundle envy. We use the two transfer tables in the [common-favorite proof](#lemma-common-favorite-low-funding), with row order $S,T,d,F$. In those tables $K$ is a minimum champion packet from the old bundle of $S$ plus the free good; its heads are old-paid in every row. The first table applies when $r_T\ge r_S$. The second uses a second champion packet $Q$ from the old bundle of $T$ when $r_S>r_T$. The following cases check exactly which agent must value which singleton.

- If $p=d$, both nonsingleton sources and $F$ favor $h$. A source $S$ strictly envies $x$ and hence also $h$, so $T$ champions $K$. When $r_S>r_T$, $T$ is unfunded and strictly envies $h$, as required for the second table. Both tables apply as written. The row $d$ keeps $x$ or strictly improves on its value, so its own favorite need not be $h$.
- If $p$ is a funded source, it cannot strictly envy $x$. Thus the other source $S$ must envy $x$, since $F$ holds its favorite and $x$ has an incoming whole-envy edge. This $S$ also favors $h$ and is unfunded. Put $T=p$. Then $r_T\ge1>r_S$ and the first table applies without changing an assignment.
- If $p$ is an unfunded source, put $S=p$. Its chosen $y$ cannot be free or in a nonsingleton, so $y=x$. It strictly envies $x$ at $d$, and $d$ strictly envies $h$ at $F$. The path $S\to d\to F$ excludes every possible champion of $K$ except the other source $T$. Row $S$ can pay every old head from $x$, now its own favorite.

In the last case, the first table has just one changed assignment. If $F$ qualifies with a minimum packet $P$ in the residual stock, give $(x,K,h,P)$ to $(S,T,d,F)$. Agent $F$ values $P$ at least as highly as its deletion head of $K$ by the qualifying test. Agent $T$ strictly improves on its old receipt, which covers $H_T(P)$ by minimality. The two remaining agents receive their own favorites; at $S$ the heads of $P,K$ were old-paid, and at $d$ the inequality $H_d(P)\le U_d$ and old payment of $H_d(K)$ suffice. Both $S,d$ were unfunded and now meet their floors. Only $F$ could lose funding, so the first objective strictly increases. All other rows of the first table retain their original comparisons and ordered-receipt improvements. Its no-qualifying-subset allocation puts $K,L,x,h$ at $S,T,d,F$ and uses only old head payments and the displayed thresholds in that table.

If $r_S>r_T$ in this last case, $T$ is an unfunded $h$-agent and reaches $F$. Only $d$ can champion $Q$: $T,F$ are reachable from $T$, and a reciprocal championship by $S$ is excluded by the two-source exchange. The second table applies verbatim. Every time $S$ takes a singleton it receives $x$, and the possible transfer of bare $h$ is to $T$, an $h$-agent. The sorted-receipt and funding comparisons are exactly those proved there. This finishes both two-singleton shapes in the three-to-one favorite pattern.

### The remaining obligation

In shape $1,2,2,3$ every atom apart from the bare good is individually affordable at every row. The owner of the singleton can therefore pay every atom from its receipt, so it favors that good. An unfunded row has some unaffordable favorite. The singleton is its only possible location and is therefore its unique physical favorite, also in the presence of ties elsewhere. With one funded row all four agents favor the bare good. This count gives a complete allocation by the [exact residual funding-count identity](#lemma-common-favorite-seed): give the bare good to any of its four fans and use any folder 02 division on the other eight goods. Thus only two or three funded rows can remain. With two funded rows at least three agents favor the bare good. With three funded rows at least the singleton owner and the sole unpaid agent favor it.

Removing the bare good leaves a funded partial EFX allocation for the three residual agents on eight goods, with sizes $2,2,3$. Their floors here are their greatest residual atom prices. The [arity refinement of folder 02](#lemma-singleton-from-residual-seed) can complete these three packets with no residual bundle larger than four. Consequently any profile still at issue satisfies $v_d(h)<\operatorname{Top}_3^d(G\setminus\{h\})$ at the actual singleton owner $d$. The three-price budget is sharp over arbitrary profiles of the residual agents with such a seed.

<a name="part-3"></a>

## Part 3. The two-funded private-favorite entrance

<a name="lemma-singleton-from-residual-seed"></a>

### Keeping every residual bundle at size at least two

### An arity refinement of the three-agent completion lemma

**Lemma.** A three-agent, eight-good funded partial EFX allocation with every packet of size at least two has a funded complete EFX allocation with every packet still of size at least two.

Here a funded receipt covers that row's greatest atom in the eight-good inventory. We verify the size refinement in the [funded-seed completion proof in folder 02](#lemma-02-funded-seed-completion). That proof already proves every numerical comparison used below.

First use positive prices for which distinct subsets have distinct values in each row. Choose the lexicographically greatest receipt vector among funded partial EFX allocations **with all three sizes at least two**. An incomplete maximum has sizes $2,2,2$ or $3,2,2$. Whenever appending a free good to a packet is possible it preserves the size lower bound.

- At $2,2,2$ the whole-pair and witnessed-atom cycles send pairs to all participants. They stay in the restricted family.
- At $3,2,2$ a whole-envy cycle or a rotation along a path moves whole old packets, except that a terminal champion can receive a minimum improving subset. A singleton cannot strictly improve a funded receipt, so every such subset has at least two goods. On a cycle of source champions the proof combines a nonempty requested part with a nonempty retained part. Its optional repair replaces the retained part by the actual free good. All these outputs also have size at least two. The same check applies to any later unique-source path improvement.
- In the last two-source case, use the notation of the source proof. Its proposed $D,W,Q$ are an old packet, a union of two nonempty parts, and a strict champion packet. Any nontrivial hard repair has $|D|=|Q|=2$ and $|W|=3$. In the priority-row-2 branch that assigns $D$ and the packets $B,C$, each of $B,C$ has size at least two. The alternative assigns $D,C$ and a single favorite $z$. Here $D$ is a pair, and $C$ is a proper subset of a source of size at most three augmented by one good, so $|C|\le3$. At least two of the eight goods remain free before padding.
- In the priority-row-1-or-3 branch, a minimum packet $Z$ worth strictly more than a threshold at least the row's greatest atom again has size at least two. Its assignment with $D,Q$ stays in the family. The alternative where $Z$ is a single favorite gives $D,Z,Q$, with $D,Q$ both pairs. The further reassignment of $Z$ when row 1 wants it cannot occur for a singleton, since row 1's old funded receipt is below its price of $D$.

In either branch producing a singleton, immediately append one free good to that singleton. The new pair exposes only atomic heads, every observer already pays its own atomic floor, and the singleton owner weakly gains. This keeps the strict improvement at the priority under consideration. Thus every contradiction used by the source proof still yields an admissible allocation, proving the lemma at positive generic prices.

For arbitrary nonnegative prices use the seed-preserving perturbation from the zeros-and-ties paragraph of the same source proof, retaining the given three bundles. For example, to an atom with index $j\in\{0,\ldots,7\}$ add $(1+8\,\mathbf 1_{j\in X_i})\varepsilon+2^j\varepsilon^2$ in row $i$. The seed remains funded and EFX for sufficiently small positive $\varepsilon$: its own at-least-two-item receipt gains more to first order than any foreign head or singleton. Choose prices away from the finitely many subset-sum ties. From the complete perturbed allocations select a constant physical allocation along a sequence tending to zero. Its sizes are unchanged and all original floor and physical-deletion inequalities pass to the limit.

<a name="lemma-guarded-residual-cut"></a>

### One contested packet in every failed two-funded residual cut

### Preserving a chosen receipt in the arity refinement

The [three-agent arity refinement](#lemma-singleton-from-residual-seed) gives a slightly stronger conclusion for a chosen residual agent. Its complete allocation can preserve that agent's entire original receipt, even if this exceeds the residual singleton floor.

Indeed the positive generic proof maximizes the lexicographic receipt vector among internally EFX residual allocations with each agent funded at its residual floor and each size at least two. Put the chosen agent first. The given seed is a competitor and the selected maximum is complete by the arity proof, including its two singleton-padding steps. For ties and physical zeros apply the same seed-preserving perturbation as there. At every sufficiently small generic perturbation the complete allocation pays at least the given seed receipt in that first row. Passing to a constant physical allocation on a convergent subsequence preserves this inequality as well as the floors, EFX and the minimum sizes. Other agents retain their residual floors.

Drop $F$ and give $T$ this priority. The remaining old $2,2,3$ packets form the required residual seed because every good outside $h$ is individually affordable by all old owners. Obtain a complete EFX division of $R=G\setminus\{h\}$ with $J$ at $T$, $P$ at $A$ and $Q$ at $B$, all sizes at least two. Agent $T$ retains its old receipt and therefore its **global** floor. By the [global residual count identity](#lemma-common-favorite-seed), no partial EFX triple on $R$ can fund two global floors when the four-agent maximum is two. Hence $A,B$ are strictly below their global floors in this division. Their old residual receipts cover all three deletion heads in their own rows. Each can therefore take bare $h$ and still cover every head.

### Exact matching failure for this cut

Try all assignments of the four packets $\{h\},J,P,Q$. If none gives EFX, then
$$
H_i(J)>\max\{v_i(h),v_i(P),v_i(Q)\}
\qquad\text{for both }i=F,T.
$$
Conversely those strict inequalities rule out any EFX assignment of these four fixed packets, since two agents accept only $J$.

For the forward direction, $F$ owes a deletion from bare $h$ or the original assignment already works. Choose an actual head of largest $F$-value over the three residual packets. If it were a head of $P$ or $Q$, replace that packet and its owner by this head at $F$ in the residual triple. The new triple is EFX: $F$ pays all other heads and the continuing rows face a subset of an old packet. Both $F$ and $T$ are now globally funded, contradicting the residual count identity. Thus every such maximizing head belongs to $J$ and $H_F(J)>v_F(h)$. If $F$ could pay it from $P$ or $Q$, give that packet to $F$ and bare $h$ to its former owner. This would give a complete assignment. It follows that the stated strict inequalities hold at $F$.

Agent $F$ can take the whole $J$, paying all heads in its row. If $T$ can pay every head from $h$, interchange the old roles of $F,T$. If $T$ can pay every head from $P$ or $Q$, give $T$ that packet, give its former owner $h$, and put $J$ at $F$. Each gives complete EFX. On failure $v_T(h),v_T(P),v_T(Q)$ are all below the largest $T$-head. A whole packet dominates its own head, so that maximum must be $H_T(J)$. This proves the claim.

In particular $J$ cannot be a pair, since $F$ can afford every atom from $h$. The only possible residual sizes are therefore
$$
(|J|;|P|,|Q|)=(3;2,3)\quad\text{or}\quad(4;2,2)
$$
up to interchanging $P,Q$. Both contested rows prefer their most valuable physical deletion of $J$ even to either other **whole** packet. Agent $T$ can also retain its global floor after a suitable deletion from $J$. If one of its global favorites lies in $J$, keep that good when deleting another one. Otherwise one of $h,P,Q$ contains such a favorite and the strict inequality above gives $H_T(J)>f_T$.

The proof applies to any residual division of this type paying $T$ globally, including the prioritized completion just proved. It reduces steering those particular packets to splitting or replacing one specified triple or quartet. For the private-favorite entrance needed here, the quartet-to-triple and jointly funded pair arguments below finish the recut. The minimum-set and receipt-priority arguments originate in [folder 02](#lemma-02-funded-seed-completion); the global count identity and the two competing rows are four-agent steps.

### A contested triple contains every residual global favorite of its owner

Suppose $J$ is the contested triple. Label the other packets so that $P$ is a pair and $Q$ is a triple. If $y\in R$ is a global favorite of $T$, then **every** two-good subset of $J$ that costs more than $f_F$ at $F$ contains $y$. In particular $y$ must lie in $J$, and $J\setminus\{y\}$ is affordable at $F$ from $h$. This applies to every residual global favorite of $T$, with no uniqueness assumption. At least one such $y$ exists in the private-favorite case.

Take a two-good head $W\subset J$ attaining $H_F(J)>f_F$. Every pair contained in $Q$ is strictly below $f_T$ at $T$. Otherwise give such a pair to $T$, give $W$ to $F$, and keep $P$ at its old owner. These three pairs are mutually EFX: both funded rows pay all atoms and the old pair owner pays every residual atom from its residual floor. This would fund two rows on $R$, which the global count identity excludes.

If $y$ lies in $Q$ or $J\setminus W$, leave $P$ at its old owner and give bare $y$ to $T$ and $W$ to $F$. The same atomic comparisons give the same contradiction. If $y$ lies in $P$, leave $Q$ at its old owner instead. Agent $T$ pays $H_T(Q)$ from $y$ by the preceding pair bound. Agent $F$ on $W$ pays $H_F(Q)$ because $W$ was its largest head in the entire old cut. The old owner of $Q$ pays $H(W)$ by containment in $J$. The two globally funded rows again contradict the identity.

Hence $y\in J$. For any other $F$-expensive pair $W'\subset J$ missing $y$, the disjoint packets $W',\{y\},P$ give the same two-funded residual triple. This proves the assertion for all such pairs. Also $H_F(Q)\le f_F$ whenever such a $y$ exists: an $F$-expensive pair in $Q$, bare $y$ at $T$, and old $P$ would give the same contradiction. Thus when the two contested owners take their respective bare favorites $h,y$, both can pay every head of $P,Q$. The [six-good cut and three-pair exchange](#lemma-joint-pair-completion) place the remaining goods, using an $F$-expensive pair containing $y$. The [quartet reductions](#lemma-quartet-to-triple) and alternative-deletion cut handle the four-good contested packet. Consequently the only remaining two-funded cut is a triple without a jointly funded pair, with $h$ a favorite of all four agents.

<a name="lemma-quartet-to-triple"></a>

### Reducing a contested quartet to a triple

If $T$ has any full-inventory favorite among the eight residual goods, such a common funded triple exists or the assumed maximum of two funded agents is already contradicted. Moreover, if an $F$-expensive proper subset of $J$ omits a residual global favorite of $T$, the recut or the funding-count argument gives **complete four-agent EFX under the two-funded hypothesis**. Thus a quartet with an outside private favorite can block every receipt-maximizing residual cut and still admit a different cut that solves the four-agent problem.

### The five goods left by a triple

Use the [global count identity](#lemma-common-favorite-seed): no partial EFX allocation to any three agents on $R=G\setminus\{h\}$ funds two global floors. Write $J=W\cup\{t\}$. The owners of $P,Q$ have a two-agent EFX division into pairs, each covering every individual good of $P\cup Q\cup\{t\}$ from its old receipt. They can split those five goods into sizes two and three at EFX while preserving **both** old receipts.

Here is the two-agent argument. If adding $t$ to either original pair preserves EFX, this suffices. Otherwise each row strictly prefers some deletion from the other pair augmented by $t$ to its own receipt, so each old receipt is below half the five-good total in its row. For one agent choose a cut of sizes two and three maximizing the smaller value and then maximizing the least size of a side attaining that value. Its minimum pays the cutter's old receipt, since its old pair against the other pair with $t$ is an eligible cut. The cutter accepts both orientations. A violating donor cannot be a pair, since every atom is covered by the minimum. Moving the deleted good of a violating triple onto the smaller pair preserves the allowed sizes. The donor stays strictly above the old minimum. A positive transfer raises the minimum and a zero transfer increases the unique minimum side's size. Both contradict the choice. Let the second agent take its preferred side, which pays at least half its total. This proves the assertion with physical zero-price deletions.

Call the new pair $P'$ and the new triple $Z$. Tentatively give $W$ to $T$. The two other residual owners still pay all heads of $W$, since they have retained their old receipts and $W\subset J$. Agent $T$ pays all atoms exposed by $P'$ from its global floor. Suppose it fails a head $E$ of $Z$. This is a pair with $v_T(E)>v_T(W)\ge f_T$. In a three-agent partial allocation on $R$, give $E$ to $T$, $W$ to $F$, and keep $P'$ at its new owner. Both $T,F$ are globally funded. Row $T$ can pay $H_T(W)$ from $E$ and $F$ can pay both pairs' atomic heads. The owner of $P'$ pays $H(W)$ from its retained old receipt and all heads of $E$ from its residual atom floor. This is the forbidden two-funded residual triple.

Therefore $T$ accepts $W$ against both other packets. We have a complete, internally EFX residual division $W,P',Z$ of sizes $3,2,3$, with $T$ globally funded. Apply the matching and [favorite-location result for a contested triple](#lemma-guarded-residual-cut). Either the fixed packets already give complete four-agent EFX, or $W$ itself is the contested triple and contains every residual global favorite of $T$ in each of its pairs that is expensive at $F$.

### Consequences for the possible price patterns

Choose a proper $F$-expensive subset $U$ of $J$, meaning $v_F(U)>f_F$; one exists by the failed-cut inequalities. Suppose $T$ has a global favorite $y\in R\setminus U$. Give $U$ to $F$ and bare $y$ to $T$. At least one old pair $P,Q$ is disjoint from $y$, and it is disjoint from $U$. Leave it with its old owner. If $v_T(y)\ge H_T(U)$, these three residual packets are EFX and fund $F,T$. The old pair owner pays the heads of $U$ by containment in $J$, and $F$ pays its atomic heads. Hence $H_T(U)>f_T$. This forces $U$ to be a triple and to fund both $F,T$. The five-good recut now works with $W=U$. Its new $T$ packet omits $y$, so the new cut cannot be a failed contested triple. It gives a complete four-agent assignment.

If $T$ has some residual global favorite and none is omitted by any $F$-expensive proper subset of $J$, choose an $F$-expensive triple. It contains such a favorite, so it funds both rows and the quartet reduces to a triple. This covers every instance with a private global favorite for $T$, including residual ties.

<a name="lemma-six-good-recut"></a>

### Two-agent recuts after extracting a funded pair

There is a two-agent EFX cut of these six goods at $A,B$ that keeps their old receipts and gives both at least two goods. In fact the following argument applies to **any** EFX assignment of the six goods with both sizes at least two and both recipients paying their largest residual atom. In each row of $A,B$ this receipt suffices to pay every atom of $W$.

To see existence with the old receipts, let $U_A,U_B$ be their old values at $P,Q$. If one original receipt exceeds half its row's six-good total, leave that row's packet intact and give the complement to the other. The first pays the whole complement and the second weakly improves while facing the same packet. Otherwise let one agent maximize the smaller value over cuts with both sizes at least two, then maximize the least size of a side attaining that value. Its original packet against its complement attains at least its old receipt. A violating donor cannot be a pair, since the cutter's old receipt pays every atom. Transferring the deleted good of a violating larger packet preserves the size bound. It raises the minimum or, at a zero price, increases the size of the unique minimum side. Thus the cutter accepts both sides and the other agent's choice gives it at least half its own total as well. This is the two-agent receipt-preserving cut with the physical-size tie-break of [folder 02](#lemma-02-bare-favorite-peeling).

### A two-plus-four cut settles the instance

Write $D$ for the four-set and $V$ for the pair. No pair inside $D$ can fund $F$ or $T$. Otherwise give that pair to its sponsor, $W$ to the other of $F,T$, and keep $V$ at its new owner. All three packets are pairs. Both funded agents and the old owner of $V$ can pay every atom exposed. This contradicts the [residual count identity](#lemma-common-favorite-seed), which forbids two globally funded rows in an EFX triple on the eight goods outside $h$.

Suppose $T$ on $W$ owes a deletion from $D$. Its offending head $E$ is a triple worth more than $v_T(W)\ge f_T$. Give $E$ to $T$, $W$ to $F$, and keep $V$ at its new owner. Each head of $E$ is a pair in $D$ and hence is affordable at $F$ from its floor. The owner of $V$ already paid $H(D)$ in the two-agent cut and pays all atoms of $W$. The funded $T$ sees only pairs. This is again a forbidden two-funded residual triple, so $T$ can stay on $W$ and pay every head.

The residual cut with $T$ on $W$ is now EFX. Its funded packet is a pair. Agent $F$ automatically pays its heads from $h$. If $F$ owed any other head, a largest offending head would belong to one of the other packets. Give that head to $F$ and retain $T$ and the third residual owner. This would give two globally funded residual rows. Thus $F$ on $h$ completes the allocation.

### What every three-plus-three cut must exhibit

Write $D,V$ for the two triples. If $T$ on $W$ pays both heads, the same largest-head argument gives complete EFX. Otherwise mark every triple whose head in row $T$ exceeds $v_T(W)$. Mark a triple in row $F$ if its head exceeds $v_F(W)$. If $F$ has no mark, give a largest offending $T$-head to $T$, $W$ to $F$, and leave the opposite triple at its new owner. The owner pays both new pairs from its local floor, $F$ pays the retained triple by absence of a mark, and $T$ pays the opposite triple by choosing a largest head. This contradicts the residual count. If the only marks at the two rows belong to the same physical triple, the same assignment works: the retained opposite triple is affordable at $F$ and $T$.

Hence there must be distinct marked triples, one per row. Choose the marked heads. They are disjoint physical pairs $E_F,E_T$, worth strictly more than $v_F(W)$ and $v_T(W)$ in their respective rows. This applies to **each** admissible two-agent cut. In particular, if there are no two such disjoint pairs in the six goods, the instance is settled.

There are four goods of $R$ outside these two pairs: the two goods of $W$ and the two goods deleted to form the heads. At either $i\in\{A,B\}$, the sum of the two highest prices among these four must be strictly below $\max_{g\in E_F\cup E_T}v_i(g)$. Otherwise give $E_F,E_T$ to their funded owners and the qualifying pair to $i$. All foreign heads are atoms and this gives two globally funded residual owners, a contradiction.

<a name="lemma-joint-pair-completion"></a>

### A funded pair inside the contested triple completes the instance

### Three disjoint pairs

Let $R=G\setminus\{h\}$. Suppose three disjoint pairs $W,E_F,E_T$ in $R$ meet the following receipt bounds. Both $F,T$ meet their global floors at $W$, agent $F$ meets its floor at $E_F$, and agent $T$ meets its floor at $E_T$. Choose any third row $A$ and one of its highest-priced physical goods $a$ in $R$.

| Location of $a$ | Pair given to $F$ | Pair given to $T$ |
|---|---|---|
| $a\in E_F$ | $W$ | $E_T$ |
| $a\in E_T$ | $E_F$ | $W$ |
| $a\notin E_F\cup E_T$ | $E_F$ | $E_T$ |

In each line $a$ is available. Give it bare to $A$. Every deletion from a pair exposes an atom. Its value is covered at $A$ by its highest residual price, and at $F,T$ by their funded receipts. A deletion from the singleton is empty. This is a partial EFX division of $R$ funding two global floors, which the [residual count identity](#lemma-common-favorite-seed) forbids at a maximum of two on all nine goods.

### Application to the six remaining goods

The [six-good recut](#lemma-six-good-recut) gives a two-agent EFX division outside $h,W$ that pays the two other owners their residual atom floors. A division of sizes two and four completes the instance by that result. A division of sizes three and three also completes unless two different triples have deletion pairs $E_F,E_T$ costing strictly more than $W$ at $F,T$, respectively. Those pairs and $W$ are disjoint and meet the bounds in the table, a contradiction. All inequalities needed to pay a deletion are weak, so ties and physical zero-price deletions are included.

If $T$ has a global favorite in $R$, an expensive pair in a contested triple contains that favorite by the [favorite-location lemma](#lemma-guarded-residual-cut). This supplies the joint pair $W$. A contested quartet with a residual favorite [already reduces to a triple or completes](#lemma-quartet-to-triple). Thus the two-funded obstruction can persist only if all four agents share $h$ and $T$ has it as its unique favorite. The quartet without a joint triple also completes. The remaining cut to analyze is a contested triple in which no pair funds both $F,T$.

The same table yields a restriction in this remaining case. Choose any $F$-funded pair $W_F\subset J$ and any $T$-funded pair $W_T\subset J$. Disjoint pairs $E_F,E_T$ outside $J$ cannot fund $F,T$ respectively. In the first line of the table use $W_F$ for $F$ and in the second use $W_T$ for $T$. The third line uses neither. The proof requires no relation between $W_F,W_T$.

<a name="part-4"></a>

## Part 4. Source promotions with a triple or an old champion pair

<a name="lemma-three-funded-common-rejection"></a>

### Reducing both common rejections to one direction

Use the [three-funded $1,2,2,3$ reduction](#lemma-three-funded-general). The two fans $S,D$ share a favorite $h$ held bare by $D$. The funded nonsingleton rows are $T,E$, with old receipts $U_T,U_E$. Write $K$ for the old-paid champion packet strictly improving $T$, $Y$ for the old-paid companion worth at least $U_E$ to $E$, and $L=G\setminus(\{h\}\cup K\cup Y)$. This stock contains the old funded $X_T$. Each fan can cover the deletion heads of both $K$ and $Y$ from $h$. For a packet $V$, $H_i(V)$ denotes the largest physical deletion in row $i$.

The common rejection in which both fans price $K$ below $H_i(Y)$ falls directly under the affordability-packing descent. Suppose now both fans reject the other direction, so

$$v_i(Y)<H_i(K)\qquad (i=S,D).$$

This implies $Y=X_E$, the original packet of $E$. Indeed the alternative from the whole-envy reduction has $Y=X_S$, in which case $v_S(Y)=U_S\ge H_S(K)$.

Write $b_i=H_i(K)$ for each fan. Consider nonempty subsets $P\subseteq L$ satisfying at least one of the following.

- $v_i(P)\ge b_i$ for a fan $i$.
- $v_T(P)>U_T$.
- $v_E(P)>U_E$.

If there is no such subset, give $K$ to either fan, $h$ to the other, $Y$ to $E$, and $L$ to $T$. Both fans and $E$ pay $L$ whole. The recipient of $K$ pays $Y$ because $v_i(K)\ge H_i(K)>v_i(Y)$. Agent $E$ covers $H_E(K)$ from its original packet and $T$ retains $X_T$, so all foreign heads are paid.

Otherwise choose a minimum-cardinality qualifying $P$ across all three tests. Its heads cost each fan at most $b_i$ and cost $T,E$ at most their old receipts. If a fan qualifies, give it $P$, its peer $h$, $T$ the packet $K$, and $E$ the packet $Y$. If $T$ qualifies, give it $P$, either fan $K$, its peer $h$ and $E$ the packet $Y$. All heads are affordable, since $b_i=H_i(K)>v_i(Y)$ and the fan receiving $K$ covers $H_i(P)$. In both cases $T$ strictly improves and $E$ keeps its funded receipt. This contradicts the three-funded maximum with the two largest normalized receipts as its next objective, or supplies a four-funded seed.

Thus in a surviving case only $E$ qualifies. The two disjoint proposals $P$ for $E$ and $K$ for $T$ now **both** strictly improve their funded recipients. The recipients pay each other's heads because those heads were old-paid. Both fans accept $K$ against $P$, by $H_i(P)\le H_i(K)\le v_i(K)$. The stock outside $h,K,P$ contains all of $Y=X_E$, so $E$ can pay the heads of both proposals from this remaining stock.

If a fan also accepts $P$ against $K$, the [two-target theorem](#lemma-three-funded-two-groups) applies to these proposals. Its two fan directions hold, both target ratios improve, and $Y$ provides the required support. Otherwise

$$v_i(P)<H_i(K)\quad\hbox{and}\quad v_i(Y)<H_i(K)\qquad (i=S,D).$$

<a name="lemma-three-funded-reoriented-triple"></a>

### The reoriented triple forces a second whole-envy edge

In the three-funded $1,2,2,3$ reduction suppose the original source is the unpaid fan $S$, its champion $T$ strictly prefers a triple $K$ formed from two old source goods and the free good, and the funded row $E$ formerly holds a pair $Y$. The other fan $D$ holds their common favorite $h$. The original remaining source good is $s$, so the five goods outside $h,K$ are

$$\Omega=X_T\ \dot\cup\ Y\ \dot\cup\{s\},$$

where $X_T$ is the old funded pair of $T$. Use $U_i$ for old receipts and $H_i(B)$ for the greatest physical deletion in row $i$. Assume that the opposite common rejection has reached its [opposite-rejection construction](#lemma-three-funded-common-rejection). That reduction produces $V\subseteq X_T\cup\{s\}$ strictly improving $E$, disjoint from $K,Y,h$, with old-paid heads and

$$v_i(V)<b_i:=H_i(K),\qquad v_i(Y)<b_i,\qquad H_i(V)\le b_i\quad(i=S,D).$$

At a surviving maximum $b_i$ covers every single atom of $\Omega$ at both fans. Indeed each atom of $V$ is cheaper than $b_i$. If some outside atom $r\in\Omega\setminus V$ reached $b_i$ for one fan, give that fan $r$, its peer $h$, $E$ its strictly improving $V$ and $T$ its strictly improving $K$. All heads are old-paid at the funded recipients and the $h$-holder, and $r$ pays both heads at the remaining fan. Thus either fan can take $K$ and pay the heads of any pair in $\Omega$.

**Proposition.** Set $W=Y\cup\{s\}$. The configuration gives a complete EFX allocation, a four-funded seed, or an improvement in the three-funded maximum unless

$$v_E(X_T)>\operatorname{Top}_2^E(W)\ge U_E,\qquad v_T(W)<U_T.$$

Also, if $a$ is a highest-priced atom of $X_T$ at $E$ and $x$ a cheapest atom of $W$ at $E$, a remaining instance requires $v_E(a)+v_E(x)\le\operatorname{Top}_2^E(W)$. In particular $E$ strictly envies $T$ in the original whole-envy graph. The source $S$ cannot reach $T$, the champion of its own minimum augmentation, so $E$ is a second source. The only whole-envy arrows are then $S\to D$ and $E\to T$. Both funded rows pay a singleton from their old receipts and cannot envy $D$ whole.

**A five-good cut.** Let $A\subset\Omega$ be a pair and $C=\Omega\setminus A$ the other triple. Suppose

$$v_E(A)\ge\max\{U_E,H_E(C)\},\qquad v_T(C)\ge U_T.$$

Give $A$ to $E$, $C$ to $T$, $K$ to one fan, and $h$ to the other. Both funded rows cover the old-paid heads of $K$ and satisfy EFX between themselves. The fans each cover the atomic heads of $A$, and the $h$-holder covers $K$. Hence only a fan can object, and it must object to some actual pair $J\subset C$. Give $J$ to that fan, give $h$ to its peer, let $T$ take $K$, and retain $A$ at $E$. The objector strictly improves on its proposed $K$ or $h$, either of which covers $b_i$, so it pays the head of $K$ and every exposed atom. All other comparisons follow from the funded receipts and old affordability of $K$. This makes $T$ strictly better and $E$ weakly better, or produces a four-funded seed. Without an objection the proposed cut is complete.

For the first use of this cut take $A=W\setminus\{x\}$, so $v_E(A)=\operatorname{Top}_2^E(W)\ge v_E(Y)=U_E$, and $C=X_T\cup\{x\}$ retains $U_T$. If the cut test fails at $E$, at least one of $v_E(X_T)$ and $v_E(a)+v_E(x)$ must strictly exceed $v_E(A)$.

If $v_E(a)+v_E(x)>v_E(A)$, then $v_E(\{a,u\})>U_E$ for every $u\in W$. Give $W$ to $E$, retain $X_T$ at $T$, and give the fans $K$ and $h$. The funded rows cover $K$ and $E$ covers the atomic heads of $X_T$. The only possible unpaid deletion is a pair $J\subset W$ at $T$ or a fan. Put $u=W\setminus J$, regarded as its sole atom. If a fan objects, give it $J$, its peer $h$, $T$ the triple $K$, and $E$ the pair $\{a,u\}$. The objector can cover $K$ and every atomic head as above, and both funded rows strictly improve. If $T$ objects, give $T$ the pair $J$, $E$ the pair $\{a,u\}$ and the fans $K,h$. Now the new pair owners strictly improve and cover the old heads of $K$, while the owner of $K$ covers every exposed atom. The initial allocation is complete if nobody objects.

The remaining alternative is $v_E(X_T)>v_E(A)$. Use the five-good cut once more with the pair $X_T$ at $E$ and $W$ at $T$. The pair pays $H_E(W)=v_E(A)$, so failure of the test requires $v_T(W)<U_T$. This proves the proposition.

### The other source has only one possible champion

In this residual case, $E$ strictly prefers the old pair $X_T$ to its own receipt. If a fan $i$ values any pair $J\subset W$ at least at $b_i$, give $J$ to that fan, $h$ to its peer, $K$ to $T$ and $X_T$ to $E$. The pair holder pays both $H_i(K)$ and the atomic heads, while both funded nonsingleton recipients strictly improve. Thus for each fan $H_i(W)<b_i$. If a fan values all of $W$ at least at its $b_i$, the same allocations with $W$ in place of $J$ now use all nine goods and remain EFX. The $h$-holder covers $H_i(W)$, agent $T$ pays $W$ whole since $v_T(W)<U_T$, and $E$ covers $H_E(W)$ from its new $X_T$. Hence any surviving configuration must satisfy

$$v_i(Y\cup\{s\})<H_i(K)\quad(i=S,D).$$

Return to the second original source $E$. The other source $S$ values its discarded $s$ at least as much as $g$, since otherwise $S$ would strictly prefer its own augmentation $K$ to its old source packet. Thus for either atom $y\in Y$,

$$v_S(\{y,g\})\le v_S(Y\cup\{s\})<H_S(K)\le U_S.$$

The minimum augmentation of $E$'s pair $Y$ must have the form $\{y,g\}$ for one of its two old atoms. It cannot be championed by $E$ or $T$, since both are reachable from $E$, and the last inequality rules out $S$. Thus $D$ champions it, with $v_D(\{y,g\})>v_D(h)$. Write $z$ for the other atom of $Y$.

Both $T,E$ can be funded from $X_T$. Hence a four-funded seed exists if either row $i\in\{T,E\}$ values $X_S$ at least at $f_i$, or if any pair of $X_S\cup\{z\}$ funds that row. Give $S$ bare $h$, $D$ the pair $\{y,g\}$, one of $T,E$ the pair $X_T$, and the other its indicated funded packet. If the latter gets $X_S$, every old observer paid the source whole and each of the three new outside receipts is at least its old value. If it gets a pair, all foreign heads are atomic or zero and every recipient is funded. Consequently every remaining candidate has

$$v_i(X_S)<f_i,\qquad \operatorname{Top}_2^i(X_S\cup\{z\})<f_i\qquad(i=T,E).$$

<a name="lemma-three-funded-two-arrow-completion"></a>

### Completing the two-arrow reoriented triple

$$S:X_S=B\cup\{s\},\qquad D:\{h\},\qquad T:X_T=\{p,q\},\qquad E:Y=\{y,z\},$$

where $B$ consists of two goods and $g$ is free. The sole unpaid row $S$ and the singleton owner $D$ share the favorite $h$. The other two rows are funded, with old receipts $U_T,U_E$. The whole-envy arrows are exactly $S\to D$ and $E\to T$, so $E$ strictly prefers $X_T$ to $U_E$. Agent $T$ strictly prefers the old-paid source augmentation $K=B\cup\{g\}$ to $U_T$. The second-source argument gives

$$v_D(\{y,g\})>v_D(h),\qquad v_D(Y\cup\{s\})<H_D(K)\le v_D(h).$$

Here $H_i(A)$ is the greatest actual one-good deletion and $f_i$ the global favorite-atom price. Write $R=X_S\cup\{z\}$. As established in the two-arrow reduction, absent a four-funded seed both active rows satisfy

$$v_i(X_S)<f_i,\qquad \operatorname{Top}_2^i(R)<f_i\qquad(i=T,E).$$

Indeed a funded pair from $R$ or the funded old source $X_S$ can be given to the qualifying active row, with $X_T$ to the other active row, $h$ to $S$ and $\{y,g\}$ to $D$. The source was old-paid and all other nonzero heads are atomic.

**Theorem.** This two-arrow configuration always gives complete EFX, a four-funded EFX seed, or a strict improvement at the three-funded maximum. This closes the reoriented case where the original source promotion was a triple and both fans rejected its original companion against its heads.

**The champion's favorite is $h$ or $y$.** A pair owner in the maximal original allocation values its free good $g$ at most as highly as either old atom. Otherwise replacing a cheaper own atom by $g$ strictly increases that row's funded receipt, while the new heads are old-paid single atoms. Thus $v_T(g)\le\min(v_T(p),v_T(q))$. Strict championship yields

$$v_T(B)>U_T-v_T(g)\ge\max(v_T(p),v_T(q)).$$

Since $v_T(X_S)<f_T$, neither $p,q$ nor $g$ can be a favorite of $T$, and no atom of $X_S$ is a favorite. The two-good bound on $R$ excludes $z$ as well. Every physical favorite of $T$ is therefore among $h,y$.

If $y$ is a favorite of $T$, then $v_T(y)=f_T>v_T(X_S)\ge v_T(B)$ and

$$v_T(\{y,g\})>v_T(K)>U_T.$$

Give $T$ the pair $\{y,g\}$, $E$ the old pair $X_T$, and keep $S,D$ at $X_S,\{h\}$, leaving $z$ free. Both funded nonsingletons strictly improve. The old $X_S$ heads remain affordable, and all new pair heads are single atoms affordable at the old receipts. This gives the required strict improvement.

**The other favorite permits a complete allocation.** Suppose $h$ is a favorite of $T$. The next argument works whenever at least one of $T,E$ favors $h$. Call such a row $I$, and call the other active row $I'$. Both active rows are funded on $X_T$.

First $D$ can pay every head of $R$ from bare $h$. The source $S$ reaches $D$ by whole envy, so $D$ cannot strictly prefer the minimum source augmentation $K$ to its own receipt. Indeed otherwise $S$ could take $h$ and $D$ could take $K$, with both strictly improving and all heads old-paid. Thus $v_D(K)\le v_D(h)$. The displayed inequalities with $Y\cup\{s\}$ imply $v_D(g)>v_D(z)+v_D(s)$. The four possible heads of $R$ are $X_S$, the pair $B$ with $z$, and $z,s$ with one of the two $B$ atoms. The first is an old source paid whole by $D$. Replacing $z$ by the more valuable $g$ bounds the second by $v_D(K)$. For the last two, replacing $z,s$ by $g$ again bounds the price by $v_D(K)$.

If any pair from $R$ funds $S$, give it to $S$, give $I$ bare $h$, $D$ the pair $\{y,g\}$ and $I'$ the pair $X_T$. All four rows are funded and every head is atomic or zero. We may therefore suppose every pair of $R$ is paid from $h$ by $S$.

If any triple from $R$ funds one active row, give it to that row, the pair $X_T$ to the other active row, $h$ to $S$ and the pair $\{y,g\}$ to $D$. The other active row pays the triple's pair heads from its funded receipt by the two-good bound on $R$. Both fans pay those heads from the preceding bounds. This again gives a four-funded EFX seed. In the remaining case every active row $i$ pays $H_i(R)$ from $f_i$.

Now give **all of $R$ to $S$**, the pair $\{y,g\}$ to $D$, bare $h$ to $I$, and $X_T$ to $I'$. These four packets use all nine goods. The two active rows pay $R$'s heads from their funded receipts, and $D$ pays them even from the smaller $v_D(h)$. The row $S$ retains its old $X_S$ inside $R$ and pays the atomic heads of both pairs. All remaining foreign heads are atomic and the other recipients are funded. This is complete EFX. The argument uses only strict failures, finite physical heads and weak inequalities, so all price ties and zeros are allowed.

<a name="lemma-three-funded-triple-companion"></a>

### The three-funded case with a rejected source promotion and a triple companion

Consider an incomplete $1,2,2,3$ partial EFX maximum with exactly three funded agents. A funded receipt is at least the row's global favorite-atom price. After funded count, take the two leading normalized receipts in descending order, followed by the ordered receipts and assigned cardinality. The sole unpaid agent $S$ and the funded singleton owner $D$ share a favorite $h$ held bare by $D$. Call these two agents fans. The other funded agents are $T,E$. Denote an old receipt by $U_i$ and the largest actual one-good deletion from a packet $B$ by $H_i(B)$. At this maximum every observer can afford every atom outside $h$: goods in nonsingletons are exposed by an actual different deletion, own goods are affordable by additivity, and an unaffordable free good could replace that observer's packet as a strictly improving bare receipt.

Use the [original three-funded source reduction](#lemma-three-funded-general). Take its source-augmentation packet $K$ strictly improving $T$. The protected companion $Y$ is the old packet of $E$ if the source is $S$. In the other graph case $E$ is the source, $Y=X_S$, and $E$ strictly envies $Y$ whole. In both cases $v_E(Y)\ge U_E$. The old receipts pay the heads of $K,Y$, and the fans can pay those heads from $h$. Suppose both fans reject $K$ against $Y$:

$$v_i(K)<b_i:=H_i(Y)\qquad (i=S,D).$$

**Theorem.** If $Y$ is a triple, the configuration gives a complete EFX allocation, a four-funded EFX seed, or a three-funded partial EFX allocation improving the maximum. No comparison between the two funded owners' normalized promotion sizes is needed.

**The five remaining goods.** Both the source $Q\in\{S,E\}$ and the champion $T$ originally own pairs. Write the source packet as $\{a,s\}$, its proper minimum augmentation as $K=\{a,g\}$ with $g$ the free good, and the old $T$ packet as $\{p,q\}$. The five goods outside $h,Y$ are $\Omega=\{a,s,p,q,g\}$. Since $Q$ is a source, $T$ can pay its whole packet. Its strict promotion gives

$$v_T(a)+v_T(s)\le U_T=v_T(p)+v_T(q)<v_T(a)+v_T(g).$$

In particular $v_T(s)<v_T(g)$.

At a surviving maximum each fan's $b_i$ pays every atom of $\Omega$. Its atoms in $K$ are cheaper than $b_i$ by rejection. If a pair $V\subseteq\Omega\setminus K=\{s,p,q\}$ were worth at least $b_i$ to a fan, give that fan $V$, its peer $h$, $K$ to $T$, and $Y$ to $E$. The fan with $V$ pays $Y$ and the heads of $K$ because $b_i>v_i(K)$. The other three funded agents pay every atomic head, and $T$ and the $h$-holder pay the old heads of $Y$. This improves $T$, keeps $E$ at least at $U_E$, and funds at least three agents. Thus every pair of $\{s,p,q\}$ is cheaper than $b_i$, which covers its individual atoms as well. It follows that either fan can take $Y$ and pay the heads of any pairs in $\Omega$.

**A cut that keeps the source's two old goods together.** Let $W=\{p,q,g\}$, let $x$ be a cheapest member of $W$ in row $T$, set $P=W\setminus\{x\}$ and set $C=\{a,s,x\}$. Then $v_T(P)\ge U_T$. Among the three possible pair heads of $C$, the head $\{a,s\}$ is old-paid and $\{s,x\}$ costs at most the pair $P$. For the latter inequality, $v_T(s)<v_T(g)$ and the two greatest prices of $W$ have sum at least $v_T(g)+v_T(x)$. This last bound holds also when $x=g$, since both members of $P$ are worth at least $g$.

First suppose $v_T(a)+v_T(x)\le v_T(P)$. The agent $T$ can then pay every head of $C$. Give $P$ to $T$, $C$ to its old source $Q$, and keep $Y$ at its original owner and $h$ at $D$. The receipt at $Q$ retains its old pair, so it pays $Y$ and the atomic heads of $P$. The agent $T$ covers $Y$ from $U_T$, and the owners of $Y,h$ still cover every old comparison and the atomic heads of $P$. Any failure must be an objection to a pair $J\subset C$ at one of the latter two owners.

- If $D$ objects, give $D$ that $J$, give $S$ bare $h$, give $T$ the pair $P$, and give $E$ the old triple $Y$. All four receipts are funded. The new receipt at $D$ exceeds its favorite price and pays $H_D(Y)$, while $S$ with $h$ and $T$ with $P$ also pay $Y$. All other nonzero heads are atomic. This is a four-funded EFX seed.
- If the old $Y$-owner is $E$ and objects, give $E$ the pair $J$, $T$ the pair $P$, $S$ the triple $Y$ and $D$ bare $h$. The receipt at $E$ strictly exceeds its old $Y$ value, and $T$ weakly improves. The new owner of $Y$ pays all exposed atoms as proved above. Both pair owners and $D$ cover $Y$'s heads. This improves the three-funded maximum or yields a four-funded seed.
- If the old $Y$-owner is $S$ and objects, give $S$ the pair $J$, $T$ the pair $P$, $E$ the triple $Y$ and $D$ bare $h$. The new receipt at $S$ exceeds its old $Y$, and therefore pays both $Y$'s heads and all exposed atoms of $P$. In precisely this case $E$ strictly envied $Y$ from its old source, so $E$ strictly improves while $T$ weakly improves. The other comparisons follow from the old-paid $Y$ and atomic pair heads.

In the absence of an objection the proposed cut already uses all nine goods and is EFX.

**When the source atom is indispensable to a pair at the champion.** It remains that

$$v_T(a)+v_T(x)>v_T(P)=\operatorname{Top}_2^T(W).$$

For every $u\in W$ it follows that $v_T(\{a,u\})>v_T(P)\ge U_T$. This inequality explains the exceptional ranking. It also gives $v_T(a)>\max_{u\in W}v_T(u)$, since $P$ contains the two largest atoms of $W$, and $v_T(s)<v_T(x)$, since $v_T(a)+v_T(s)\le U_T$. Any candidate pair omitting $a$ has value at most $v_T(P)$, while its complementary triple contains $a$ and some member of $W$. No such pair can pay all deletions from the complementary triple.

Append $g$ to the original pair $\{p,q\}$ at $T$, leaving all others at their original packets. If the append is EFX, it completes the allocation. Otherwise some outsider strictly prefers a pair $J\subset W$ to its old receipt. Let $u$ be the remaining member of $W$. The two pairs $J$ and $\{a,u\}$ are disjoint, and the latter strictly improves $T$.

- If the objector is a fan, give it $J$, its peer $h$, $T$ the pair $\{a,u\}$, and $E$ the triple $Y$. The objector strictly improves on its old receipt, so pays $Y$'s old heads and each atom of the other pair. The other fan pays $Y$ from $h$, and $T$ pays $Y$ from its increased receipt. Agent $E$ is funded at $Y$, and the only other nonzero foreign heads are atomic. This increases $T$ while preserving or increasing $E$.
- If the objector is $E$, give it $J$, give $T$ the pair $\{a,u\}$, give one fan $Y$ and give its peer $h$. Both pair owners strictly improve, and their new receipts cover the old heads of $Y$. The fan holding $Y$ covers all exposed atoms as proved above. This again contradicts the three-funded maximum or gives a four-funded seed.

This argument uses the fact that $K$ comes from a proper augmentation of an old two-good source. A later reorientation that produced an improving packet by a different construction needs a separate check before this theorem can be applied.

<a name="lemma-three-funded-rejected-triple-promotion"></a>

### A rejected three-good source promotion against a pair

The old source $Q$ is either $S$ or $E$ and has packet $B\cup\{s\}$ with $|B|=2$. The free good is $g$, $K=B\cup\{g\}$, and the old $T$ packet is a pair $\{p,q\}$. Agent $D$ holds the shared favorite $h$ bare. The old holder of $Y$ is the other one of $S,E$. In both source configurations $v_E(Y)\ge U_E$. Put $L=\{s,p,q\}$ and $\Omega=K\sqcup L$. Write $b_i=H_i(Y)$ for each of $S,D,E$. Observer $E$ and champion $T$ are funded at the original maximum. Every row already pays all heads of $K,Y$ and every non-$h$ atom from its old receipt.

### Two triples with inexpensive heads

In row $T$, the source costs no more than $U_T$, and $v_T(B+g)>U_T$. Therefore $v_T(s)<v_T(g)$. Each atom of its own pair costs at least $v_T(g)$, since a strict one-atom replacement by $g$ would improve the maximum and expose only affordable atoms. It follows that
$$
v_T(K)>U_T=v_T(p+q)=H_T(L),\qquad v_T(L)\ge U_T\ge H_T(K),\qquad v_T(B)>\max\{v_T(p),v_T(q)\}.
$$
Here and below, sums of physical good labels denote their union.

If a pair in $L$ reaches $b_i$ at a fan, give it to that fan, its peer $h$, $T$ its strict promotion $K$, and $E$ the pair $Y$. The fan pays the heads of $K,Y$ and all other rows have funded receipts preserving the old head payments. Thus assume every fan pair in $L$ costs strictly less than $b_i$. The fans now pay every atom of $\Omega$ from $b_i$. If $E$ strictly prefers a pair in $L$ to $U_E$, give it that pair, the fans $Y,h$, and $T$ the triple $K$. Both funded nonsingletons strictly improve. The fans cover the heads of $K$ and all the new atoms. Consequently both fans pay $H_i(L)$ from $b_i$, and $E$ pays $H_E(L)$ from $U_E$.

If a fan values the whole $L$ at least at its $b_i$, give $L$ to that fan, $h$ to its peer, $K$ to $T$ and $Y$ to $E$. The two new triples are affordable to all outsiders by the preceding inequalities, and the $L$ owner can pay $Y$. This is complete.

If $\max\{v_E(K),v_E(L)\}\ge b_E$, give $E$ its preferred whole triple, $T$ the other, and the fans $Y,h$. Agent $E$ pays the opposite triple whole and pays the two atoms exposed by $Y$. Agent $T$ accepts both triple orientations and pays $Y$ from at least its old receipt. The two fans pay the heads of both triples. Thus **every surviving case** satisfies
$$
\max\{v_i(K),v_i(L)\}<b_i \qquad(i=S,D,E).
$$
In particular every global favorite of $E$ lies in $Y\cup\{h\}$.

### Appending the free good to the old champion

Try adding $g$ to the old $T$ pair, leaving all other receipts unchanged. The source $Q$ pays the new heads. It has $v_Q(g)\le v_Q(s)$, since otherwise it could strictly improve by taking its own old-paid augmentation $K$. Hence each new head costs at most $v_Q(L)< b_Q\le U_Q$. The old $Y$ owner also pays the heads. It prices $g$ at most at its cheaper $Y$ atom by the same one-atom replacement argument for a pair owner. It prices $p,q$ each below its dearer $Y$ atom by the bound on $L$, and $p+q$ itself is cheaper than that atom. Thus there is a complete allocation unless $D$ objects. Rename $p,q$ so that
$$v_D(g+p)>v_D(h)=f_D.$$

If any pair in $B\cup\{s,q\}$ funds $T$, give it to $T$, give $g+p$ to $D$, $h$ to $S$, and $Y$ to $E$. This is a four-funded seed with only atomic or empty heads. This exit applies whenever $T$ has a global favorite in $\Omega$. A favorite belonging to $B\cup\{s,q\}$ can be paired with any other good there. If a favorite is $p$ or $g$, the pair $B$ already exceeds its price by the first display. Consequently every remaining global favorite of $T$ lies in $Y\cup\{h\}$.

Now give $B+q$ to $T$, $g+p$ to $D$, $Y$ to $E$ and $h$ to $S$. All four are funded since $v_T(q)\ge v_T(g)$. Agent $D$ pays the entire $T$ packet. Indeed $v_D(K)+v_D(L)<2b_D$, and the disjoint $g+p$ already costs above $v_D(h)\ge b_D$. Both $S,E$ pay $B$, an old-paid proper head of $K$, from their new receipts. The only possible objections to this four-funded seed are therefore to $q+u$ at $S$ or $E$, where $u$ is one of the two goods of $B$.

- If $S$ objects and $T$ favors $h$, give $S$ its funded $q+u$, $D$ its funded $g+p$, $E$ its funded $Y$, and $T$ bare $h$. If $T$ favors a good of $Y$ and $E$ favors $h$, interchange those last two packets.
- If $E$ objects and $T$ favors a good of $Y$, give $E$ its funded $q+u$, $D$ the pair $g+p$, $S$ its favorite $h$ and $T$ the pair $Y$.

These are four-funded EFX seeds. They use each objector's own witness, which can differ between the two rows. Thus both rows cannot object in a surviving case.

If only $S$ objects, $T,E$ must both favor goods of $Y$, and neither can favor $h$. If they can select different physical favorites, give those goods bare to them and give the funded disjoint pairs to $S,D$. Hence the only surviving $S$ objection requires $T,E$ to have the same **unique** global favorite in $Y$.

If only $E$ objects, $h$ must be $T$'s unique global favorite. There is at least a three-funded exchange assigning $E$ its improving $q+u$, $D$ its improving $g+p$, $T$ bare $h$ and $S$ the pair $Y$. Agent $S$ covers every exposed atom from $b_S$. The exchange can lower $T$'s original surplus, so it need not improve the original sorted-receipt objective. For a strict three-to-one favorite pattern, $E$ is then the private-favorite row, and the [private-row priority objective](#lemma-three-funded-five-good-objections) makes this exchange strict when that objective is chosen from the beginning. In that pattern the $S$-only alternative is impossible as well. With strict favorites, a [choice of which favorite group to protect](#lemma-three-funded-reversed-groups) also settles the two-to-two orientation. Consequently the sole surviving strict-favorite case of this particular rejection has all four agents sharing $h$ and only $E$ objecting. After reserving the funded pair $g+p$, the only possible funded pairs left for either $S$ or $T$ are the same two physical pairs. [Proof and remaining pair restrictions](#lemma-three-funded-one-objector-pairs)

<a name="lemma-three-funded-five-good-objections"></a>

### Why a private agent may be prioritized from the beginning

### Three agents sharing one strict favorite

Here $S,D$ are the two fans, $T$ the champion and $E$ the other funded nonsingleton in the preceding source construction. Suppose three agents have the same unique favorite and the fourth agent has a different unique favorite. Assume a three-funded partial EFX allocation exists, and there is no four-funded seed. Choose a maximum by funded count, then by the four individual truncated normalized surpluses in a fixed order with the agent having the private favorite first, then by the ordered receipts and assigned cardinality. Here a truncated surplus is $\max\{U_i/f_i-1,0\}$, with value zero for an identically zero row.

The earlier three-funded reductions apply with this order. Pareto moves preserve it. At either two-singleton shape only the funded nonsingleton can have positive old surplus, and every two-singleton star exchange strictly improves that row, so the star contradiction also holds. In the one-singleton exchanges preceding the exceptional objections above, a weak improvement at $T,E$ with one strict increases the surplus order: both old fan surpluses are zero and cannot decrease. Thus one may select this priority before entering the analysis.

The common favorite must be $h$, since the two fans $S,D$ share a favorite. In the $S$-only case $T$ would be the agent with the private favorite in $Y$, forcing $E$ to favor $h$, already resolved. In the $E$-only case $S,D,T$ favor $h$, so $E$ is the priority agent. Give $E$ its pair $\{a,q\}$ and $D$ its pair $\{g,p\}$, give $T$ its favorite $h$, and give $S$ the pair $Y$. Agent $S$ pays all exposed atoms from $b_S$, and the other three rows are funded. Agent $E$ strictly improves over $U_E$ as the first surplus in the chosen order. This contradicts the maximum or gives a four-funded seed. Accordingly the original two-pair strict ranking sector is closed in this favorite pattern. This conclusion concerns the indicated sector of a three-funded maximum.

<a name="lemma-three-funded-reversed-groups"></a>

### Choosing which favorite group stays funded

Consider a strict $2+2$ profile. The two members of one group have $h$ as their unique favorite and the two members of the other group have $y$ as their unique favorite, with $h\ne y$. All other prices may tie or vanish. Put $R=G\setminus\{h,y\}$. For a favorite group $G_0$, define $\mathcal A_{G_0}$ to be the family of physical two-good subsets of $R$ worth at least the sponsor's global favorite at some agent in $G_0$. Say that $G_0$ has *two disjoint sponsored pairs* if its two different members can sponsor disjoint pairs in $\mathcal A_{G_0}$. Both the family and this property depend only on the original profile.

**A choice of starting state.** If a group has two disjoint sponsored pairs $A,B$, both its members can be kept funded in a partial EFX allocation that funds at least three agents. Give one agent of the other group its own bare favorite. Its group peer chooses a favorite among the three whole packets $A,B$ and the bare favorite of the first group. If the chooser takes that favorite, give the two pairs to their sponsors. If it takes a pair, give the vacating sponsor its own favorite and the other sponsor its pair. Every holder other than the chooser is funded and all packets have only atomic or zero foreign heads. The chooser pays the other two offered packets whole and the already reserved favorite has zero head.

Suppose a three-funded partial EFX allocation exists. A [four-funded seed](#lemma-funded-kernel) already gives complete EFX. In the absence of a four-funded seed, choose a group to keep fully funded before maximizing.

- If exactly one group has two disjoint sponsored pairs, protect that group.
- If both do, protect a group with the smaller number $|\mathcal A_{G_0}|$ of different physical funded pairs. Resolve equality arbitrarily.
- If neither does, protect any group funded at both members in the given three-funded start. Such a group exists because there are just two groups.

The choice construction proves that the selected family of three-funded partial EFX allocations is nonempty. Within it, maximize the protected members' receipts in either fixed order, then the other receipts and assigned cardinality. This is the [fixed-group maximum](#lemma-three-funded-two-groups) used in the two-group reduction. Ordinary strict Pareto moves preserve both protected floors. The two-singleton star exchanges for this maximum preserve both protected members' funding. In the original three-funded one-singleton transfer the lone unpaid fan is in the unprotected group, its funded singleton peer belongs to the same group, and the two funded nonsingletons are the protected group.

**Theorem.** At this choice of protected-group maximum, the original rejection of a three-good source promotion $K$ against its two-good companion $Y$ cannot survive the established complete exits and improving exchanges. This removes the indicated orientation for every strict $2+2$ profile with a three-funded start.

**Proof.** Use the [reduction for an original rejected three-good promotion](#lemma-three-funded-rejected-triple-promotion). Denote the unpaid fan by $S$, its singleton peer by $D$, and the protected nonsingletons by $T,E$. Write $H$ for the unprotected group and $Z$ for the protected group. In the remainder of this proof, call their corresponding physical favorite goods $h,y$, respectively. These labels are chosen after group selection.

The original source owned $B\cup\{s\}$, with $|B|=2$, the strict promotion was $K=B\cup\{g\}$, and $T$'s original funded pair was $\{p,q\}$. Write $L=\{s,p,q\}$. The earlier reduction proves that both fans and $E$ value all of $K$ and all of $L$ strictly below their most valuable atom of $Y$. Its $E$-only survivor would require $T$ to have the unprotected group's $h$ as its unique favorite, impossible for the protected group. Thus only the $S$-only survivor needs consideration. It requires that $Y$ contain the common favorite $y$ of $T,E$. For some $u\in B$, its two strict witnesses are

$$A=\{u,q\}\quad\text{at }S,\qquad B'=\{g,p\}\quad\text{at }D.$$

Both pairs are strictly above their sponsors' favorite prices. All four atoms belong to $R$, because $Y$ contains $y$ and $h$ is held bare. They are distinct and the pairs are disjoint, so the unprotected group $H$ has two disjoint sponsored pairs. The preceding reduction's improving partial constructions retain both $T,E$ at or above their old funded receipts. Its four-funded constructions and complete allocations also remain valid with the chosen maximum.

If $Z$ lacks two disjoint sponsored pairs, this contradicts the selection, because $H$ would be the only group with that property. Suppose therefore that both groups have it. A pair in $\mathcal A_H$ and a disjoint pair in $\mathcal A_Z$ would yield a four-funded EFX seed. Give the pairs to their respective sponsors and the two bare favorites to the other member of each group. Thus every pair in either family intersects every pair in the other.

Choose disjoint pairs in $\mathcal A_Z$ with different sponsors. Both must meet $A$ and $B'$, so they form one of the two crossed matchings on these four goods. One possibility is $\{u,g\},\{p,q\}$. Neither of these pairs can fund $E$, since the first is contained in $K$, the second in $L$, and these whole packets cost $E$ strictly less than its favorite $y$. Both pairs cannot have different sponsors in $Z$ in this possibility. The other possibility gives

$$\{u,p\},\quad \{g,q\}\quad\text{both belong to }\mathcal A_Z.$$

In addition $\{p,q\}$ belongs to $\mathcal A_Z$, as it was $T$'s original funded pair. These are three different physical pairs. Any pair in $\mathcal A_H$ must meet all three. Meeting the two disjoint pairs $\{u,p\},\{g,q\}$ uses one atom from each, and meeting $\{p,q\}$ leaves only the possibilities $\{u,q\},\{g,p\},\{p,q\}$. The last is contained in $L$ and both fans price $L$ strictly below their own favorite floors. Consequently

$$|\mathcal A_H|=2<3\le |\mathcal A_Z|.$$

This contradicts protecting a group of smaller cardinality when both groups have disjoint sponsored pairs. The theorem follows.

The same counting also explains why maxima taken in the two opposite group families cannot both yield this $S$-only residual. The order would reverse the strict cardinality inequality for the same two families in the same valuation profile. The preselection above removes the need to reach two such maxima successively. The theorem concerns an original triple promotion rejected against its pair companion. Other three-funded configurations require their respective reductions.

<a name="lemma-three-funded-one-objector-pairs"></a>

### The favorite patterns in a forward triple rejection

Indeed, a sole objection by the unpaid agent $S$ forces the other funded agents $T,E$ to share a unique favorite different from the common favorite $h$ of $S,D$. The [choice of protected group](#lemma-three-funded-reversed-groups) eliminates that strict two-to-two orientation. A sole objection by $E$ forces $S,D,T$ to favor $h$. If the fourth agent's unique favorite differs, the [private-agent priority](#lemma-three-funded-five-good-objections) eliminates the orientation as shown in the original reduction. Thus in a surviving strict-favorite profile $E$ favors $h$ as well. The pair restrictions below need only the conclusions of the sole-$E$ objection, so also apply with other price ties.

<a name="lemma-three-funded-pair-owner-append"></a>

### An original pair promotion when the champion already holds a pair

**Theorem (proved).** In the [three-funded original source reduction](#lemma-three-funded-general), let the original improving packet $K=\{a,g\}$ and the protected companion $Y$ both be pairs. Here $g$ is the free good, $T$ strictly prefers $K$ to its old packet, the other funded row $E$ values $Y$ at least at its old receipt $U_E$, and $S,D$ are the two fans of the bare favorite $h$. Suppose both fans value the whole of $K$ strictly below their respective $b_i=H_i(Y)$, where $H_i$ is the most valuable actual one-good deletion. If $X_T$ was a pair, this orientation always completes or gives an improving allocation at the three-funded maximum. There is no condition on the rank order of the six goods outside $h,Y$.

Write $X_T=\{p,q\}$. A pair owner at the maximum values each of its two goods at least as highly as $g$. Otherwise replacing the cheaper atom by $g$ would strictly improve the owner, with only old-affordable atomic heads. Hence for every $w\in W=\{p,q,g\}$ one has
$$
v_T(\{a,w\})\ge v_T(K)>U_T.
$$
All three improving pairs can be used in the same append trial.

At a surviving maximum each fan pays every single atom outside $h,Y$ from $b_i$. To check this directly, the two atoms of $K$ cost less than $b_i$ by hypothesis. If a pair $P$ in the four goods outside $h,Y,K$ reaches $b_i$, give it to that fan, $h$ to its peer, $Y$ to $E$, and $K$ to $T$. All nonempty foreign heads are atomic. For the fan receiving $P$, the atoms of $Y$ cost at most $b_i$ and the atoms of $K$ cost less. This strictly improves $T$ while keeping $E$ at least at $U_E$ and at least three rows funded, or gives a [four-funded EFX seed](#lemma-funded-kernel). Thus every pair in those four goods falls below $b_i$, so every atom there does as well. Each old receipt also pays $b_i$, by old EFX toward $Y$ or by ownership.

Append $g$ to $T$'s old pair, leaving the other bundles in place. If this is EFX, it is complete. Otherwise an outsider values an actual two-good head $J\subset W$ strictly above its old receipt. Let $w$ be the unique member of $W\setminus J$ and give $\{a,w\}$ to $T$.

- If a fan objects, give it $J$, the other fan $h$, and $E$ the pair $Y$. The objector has strictly improved its old receipt, which paid all the exposed non-$h$ atoms. The other three rows are funded.
- If $E$ objects, give $J$ to $E$ and distribute $Y,h$ between the fans. The fan receiving $Y$ pays every exposed atom by the $b_i$ bound. Both $E$ and $T$ strictly improve.

All these packets are disjoint and every physical deletion leaves an atom or the empty set. In either exchange the two funded nonsingleton rows $T,E$ weakly improve, with a strict improvement at $T$. At least one fan is funded on $h$. This contradicts the three-funded maximum or yields a four-funded seed. Consequently an unresolved original pair promotion rejected against a pair must have started with a **triple** at $T$ and a pair $\{a,s\}$ at the original source. The proof also works with the protected-group and private-agent priority choices, which accept these same improvements.

<a name="lemma-three-funded-reverse-pair-owner"></a>

### The reverse pair rejection when the champion owns a pair

**Theorem (proved).** Use the [original three-funded source reduction](#lemma-three-funded-general). The original promotion is a pair $K=\{a,g\}$ strictly improving the funded row $T$, where $g$ is free. The protected companion $Y$ may be a pair or a triple. Suppose that both fans $S,D$ value all of $Y$ strictly below their own largest deletion head of $K$. If $T$'s old packet is a pair, this configuration gives complete EFX or an improving exchange. Together with the [opposite-direction append proof](#lemma-three-funded-pair-owner-append) and the [triple companion theorem](#lemma-three-funded-triple-companion), an original pair promotion with an old pair at its champion is settled in either direction, for both possible companion sizes.

In this direction $Y=X_E$ was held by the other funded agent $E$. The alternative $Y=X_S$ is impossible since $S$ paid every head of $K$ from its old receipt. Thus the unpaid source $S$ held $\{a\}\cup L_S$, where $L_S$ has two goods when $Y$ is a pair and one when $Y$ is a triple. Agent $D$ held bare $h$ and $T$ held the pair $\{p,q\}$. Both fans favor $h$. Write $U_i$ for each old receipt and $b_i=\max(v_i(a),v_i(g))$ at the two fans. The rejection says $v_i(Y)<b_i$ in both rows. Every agent pays every non-$h$ atom from its old receipt.

### A residual singleton for either fan

Every atom $r$ in $L_S\cup\{p,q\}$ costs less than $b_i$ at each fan in a surviving instance. If one reached that price, give $r$ bare to that fan, $h$ to its peer, $K$ to $T$ and $Y$ to $E$. The first fan pays the atomic heads of $K$ and even the whole of $Y$. The other fan also pays $Y$ from $h$, and $T$ strictly improves an old receipt that already paid every old head of $Y$. This improves the maximum at $T$ while keeping $E$ at $U_E$, or gives a [four-funded seed](#lemma-funded-kernel).

Each old atom $p,q$ costs at least $v_T(g)$ at $T$ by the one-atom replacement test. Set $W=\{p,q,g\}$. Thus $a+w$ strictly improves $T$ for each $w\in W$, where sums of good labels denote their union. If either fan values $g$ at least at $a$ in its own row, give it bare $g$, give $T$ the pair $a+p$, keep $Y$ at $E$ and give $h$ to the other fan. The fan on $g$ pays every exposed atom and even the whole of $Y$, since it receives $b_i$. The fan on $h$ and the improving $T$ pay the heads of $Y$ as in the preceding exchange. This also improves the maximum. Hence $a$ is the unique favorite outside $h$ of **both** fans, with all other ties allowed.

Try appending $g$ to $T$'s old pair. On failure some outsider strictly prefers an actual two-good deletion $J\subset W$ to its old receipt. Put $w=W\setminus J$ for the single remaining atom. If a fan objects, give it $J$, give $T$ the improving pair $a+w$, $E$ its old $Y$, and the other fan $h$. The objector strictly improves an old receipt already paying every non-$h$ atom and every head of $Y$. This is an admissible improving exchange. We are left with an actual pair $J$ that strictly improves $E$.

### Exchanging a subpacket or allocating the source mates

Let $C=Y\cup L_S$. It has four goods in either companion size. Look for a nonempty subset $P\subseteq C$ meeting any of three tests. It reaches $v_i(a)$ for a fan, it strictly exceeds $U_T$ at $T$, or it strictly exceeds $U_E$ at $E$. Choose such a subset of smallest cardinality across all tests if it exists. All its physical deletion heads are paid from $a$ at both fans and from their old receipts at $T,E$. An empty head always costs zero.

| A row qualifying on $P$ | The four assignments |
|---|---|
| A fan | $P$ to that fan, $h$ to its peer, $a+w$ to $T$, $J$ to $E$ |
| $T$ | $P$ to $T$, $J$ to $E$, and $a,h$ to the two fans |
| $E$ | $P$ to $E$, the old $p+q$ to $T$, and $a,h$ to the two fans |

The packets are disjoint in every row. A fan receiving $a$ or a qualifying $P$ covers every non-$h$ atom, as $a$ is its greatest residual atom. All other foreign heads are empty, atomic, or heads of $P$ covered by minimality. The active agents $T,E$ both weakly improve and at least one improves strictly. One fan is funded from $h$. This contradicts the chosen maximum or supplies four funded rows.

If no subset qualifies, both fans can pay the **whole** of $C$ from $a$, and $T$ pays the whole of $C$ from its old receipt. Give $C$ to $E$, keep $p+q$ at $T$, give $K=a+g$ to $S$ and $h$ to $D$. This allocates all nine goods. Agent $E$ retains its old $Y$ inside $C$ and pays every exposed atom. Both fans and $T$ pay all heads of $C$. Agent $S$ pays both heads of the $T$-pair from $a$, and the other observers are funded. This is complete EFX. The argument includes the case in which every source mate is worth zero to $E$.

<a name="part-5"></a>

## Part 5. The two-pair promotions and the nonunanimous theorem

<a name="lemma-three-funded-four-good-complement"></a>

### A strict champion pair that pays its four-good complement

In the [three-funded common rejection](#lemma-three-funded-common-rejection), suppose the protected companion $Y$ is a pair, with $v_E(Y)\ge U_E$ for the funded row $E$. The fans $S,D$ share the bare favorite $h$. Each fan's $b_i=H_i(Y)$ pays every atom in the six goods $\Omega=G\setminus(\{h\}\cup Y)$. For the original source and pair promotion this follows because $K$ is cheaper than $b_i$ at both fans and any pair outside $K$ reaching $b_i$ advances the three-funded maximum. Each old funded receipt at $T,E$ pays every atomic price. Use $H_i$ for the largest actual one-good deletion.

Choose any pair $P\subset\Omega$ with

$$v_T(P)>U_T,\qquad v_T(P)\ge H_T(C),\qquad C=\Omega\setminus P.$$

For the original two-pair case, write $t_1\ge\cdots\ge t_6$ for prices on $\Omega$ at $T$. In the ranking sector $t_1+t_2\ge t_3+t_4+t_5$, the two highest goods are always such a choice of $P$.

**Proposition.** The configuration gives complete EFX, a four-funded seed, or an improvement of the three-funded maximum if either a fan $i$ values $C$ at least at $b_i$, or

$$v_E(C)\ge\max\{H_E(P),H_E(Y)\}.$$

To prove this, ask whether a proper subpacket of $C$ has value strictly above $b_i$ in either fan row or strictly above $U_E$ at $E$. If so, choose a nonempty qualifying subpacket $J$ of smallest cardinality across all three tests. Every head of $J$ costs at most the corresponding threshold at the three outsiders, including an empty head. Agent $T$ can pay $H_T(J)$ from $P$ because $J\subseteq C$.

- If a fan qualifies, give it $J$, its peer $h$, $E$ the pair $Y$ and $T$ the pair $P$. The receipt at $J$ covers all atomic heads of $P,Y$ from $b_i$. The other two observers pay $J$ from their respective thresholds, and $T$ strictly improves while $E$ keeps at least its old receipt.
- If $E$ qualifies, give it $J$, the fans $Y,h$, and $T$ the pair $P$. The fan with $Y$ covers both the heads of $J$ and the atomic heads of $P$ from $b_i$. The new receipt at $E$ strictly improves on a funded receipt and covers the atomic heads.

If no proper subpacket qualifies, $C$'s heads are paid from $b_i$ at either fan and $U_E$ at $E$. If a fan pays $b_i$ from $C$, give that fan $C$, its peer $h$, $T$ the pair $P$ and $E$ the pair $Y$. If instead $E$ can meet the displayed inequality, give $E$ the four-set $C$, one fan $Y$, its peer $h$ and $T$ the pair $P$. In both assignments every outsider pays $C$'s heads and its owner pays both external pairs' atomic heads. These are complete allocations.

In particular a surviving profile requires both fans to value the entire four-set $C$ below their own $b_i$, and requires some actual atom of $P\cup Y$ to exceed the whole $C$ in row $E$. If $P$ is disjoint from the entire old source packet, the owner of that source can already meet the required inequality from $C$. A fan source retains its old $U_S\ge b_S$ and the alternative source $E$ retains its old funded receipt.

### Reassigning both original pairs

Write $m_i=\max_{z\in P\cup Y}v_i(z)$ and consider the remaining strict inequalities $v_i(C)<b_i$ for both fans and $v_E(C)<m_E$. Suppose $v_T(C)\ge m_T$ and, for some fan $A$, row $E$ and row $A$ can choose distinct maximizers of $m_E,m_A$ among the four atoms of $P\cup Y$. Give $C$ to $T$ and $h$ to $A$'s peer. Give $A,E$ their respective maximizing atoms and one of the other two atoms each. Both new pair owners cover each other's atomic heads from their respective $m_i$. They also cover $C$ whole, because $m_A=b_A$ and $m_E>v_E(C)$. The $h$-holder covers $C$ and every atomic head. The new owner of $C$ pays the heads of both pairs because $v_T(C)\ge m_T$. Thus all nine goods are allocated at EFX after both original pairs have been recut. A maximizing atom of $E$ in $P$ guarantees the distinct representatives, since a fan can use its most valuable atom of $Y$.

<a name="lemma-three-funded-pair-promotion-ranks"></a>

### Appending to the old champion in the two-pair rejection

Consider the [original three-funded $1,2,2,3$ maximum](#lemma-three-funded-general). The two fans $S,D$ share a favorite $h$, initially bare at $D$. Write $U_i$ for an old receipt. The funded row $T$ champions the pair $K=\{a,g\}$, where $g$ is free and $a$ belongs to an old source $Q\in\{S,E\}$. The old pair $Y$ at the other member of $\{S,E\}$ is worth at least $U_E$ to the funded row $E$. The old $T$ and $Q$ packets and $g$ form $\Omega=G\setminus(\{h\}\cup Y)$. Both fans price $K$ strictly below their respective $b_i=H_i(Y)$, where $H_i$ is the greatest physical deletion head. No ranking assumption is initially imposed on the six goods in $\Omega$.

At a surviving maximum every atom of $\Omega$ costs each fan at most $b_i$. Indeed an atom in $K$ is cheaper than $b_i$. A pair disjoint from $K$ reaching a fan's $b_i$ could go to that fan, with its peer getting $h$, $E$ getting $Y$, and $T$ getting the strict improvement $K$. Each outside atom belongs to some such pair. Likewise no pair disjoint from $K$ costs $E$ more than $U_E$. Give it to $E$, $K$ to $T$, and $Y,h$ to the fans. These exchanges preserve both funded nonsingleton receipts with a strict improvement, or furnish a four-funded EFX seed. Here and below the standard three-funded objective compares the two largest normalized receipts immediately after funded count. Its old two leading receipts are attained at $T,E$. In the strict two-group version the same exchanges work when both $T,E$ form the protected group.

Call a pair in $\Omega$ qualifying if its value strictly exceeds $b_i$ at either fan or strictly exceeds $U_E$ at $E$. A qualifying pair $J$ and a disjoint pair strictly improving $T$ already give an exit. Give $J$ to its qualifying row, the improving pair to $T$, and distribute $h,Y$ as above. A fan with $J$ or $Y$ pays every ordinary exposed atom from $b_i$ and the other funded rows pay all atoms. This argument also works with equality at a fan whose $J$ reaches $b_i$.

The [old-pair append theorem](#lemma-three-funded-pair-owner-append) completes this orientation when the champion held a pair. The [opposite rejection](#lemma-three-funded-reverse-pair-owner) also closes for an old pair.

### A common obstruction when the champion held a triple

Write $X_Q=\{a,s\}$ and $X_T=\{p,q,r\}$ with $v_T(p)\ge v_T(q)\ge v_T(r)$. In the rest of the note prices in comparisons without a row subscript are at $T$. Source affordability and strict championship give $a+s\le U_T=p+q+r<a+g$, hence $s<g$. Set $W=\{p,q,r,g\}$, take a cheapest $x\in W$ at $T$, and put $M=W\setminus\{x\}$ and $C=\{a,s,x\}$. Then $v_T(M)\ge U_T$.

First suppose $a+x>v_T(M)$. Every $\{a,w\}$ with $w\in W$ strictly improves $T$ and pays every pair in $W$, since $v_T(M)$ is the sum of its three highest prices. A qualifying pair in $W$ would leave a disjoint such strict pair, so we can assume all $W$-pairs cost at most $b_i$ at either fan and at most $U_E$ at $E$. Append $g$ to $X_T$. If this fails EFX, assign the objecting outsider its offending three-good head $J\subset W$, and assign $T$ the pair $\{a\}\cup(W\setminus J)$. As before, a fan objector gets $J$ alongside the peer's $h$ and $E$'s $Y$. If $E$ objects, the fans get $h,Y$. Every pair exposed from $J$ is paid by the other two outsiders from the indicated thresholds and by $T$ by the inequality just proved. The owner of $J$ improves on its old receipt and can pay all atomic heads it faces; in particular a fan objector already paid $b_i$. This gives the required progress, or the original append completed the allocation.

It remains that $a+x\le v_T(M)$. Agent $T$ then pays every head of $C$ from $M$. Indeed $a+s\le U_T$, and $s+x$ costs less than $g+x$ when $x\ne g$, which is bounded by the top-three sum. If $x=g$ then $s+x<2g\le v_T(M)$ because $g$ is cheapest. In fact $g$ cannot be a cheapest good of $W$ in this case. Choosing $x=g$ would give $M=X_T$ and $a+g>U_T$. Thus $g>r$ and we use $x=r$, with ties among cheapest old atoms settled by their physical labels. Now $M=\{g,p,q\}$ strictly improves $T$.

If all heads of $M$ cost at most $b_i$ at both fans and at most $U_E$ at $E$, give $M$ to $T$, $C$ to $Q$, and keep $h,Y$ with their old owners. The source keeps its old goods. Both original recipients of $h,Y$ keep their receipts, and $T$ pays $C$ as just proved. Thus only those two old recipients could object to a pair $J\subset C$. If a fan objects, give it $J$, its peer $h$, $E$ the pair $Y$ and $T$ the triple $M$. If $E$ objects, give it $J$ and the fans $h,Y$, leaving $M$ at $T$. The objector improves on its old receipt, and the two remaining outsiders pay every $M$-head since their assigned $h,Y$ pay the applicable thresholds. Agent $T$ pays all atomic heads from its funded new receipt. Either objection yields progress; without one, the cut is complete.

In particular, a surviving maximum has a qualifying head $J$ of $M$. The pair $\{p,q\}$ is disjoint from $K$ and cannot qualify. Therefore $J=\{g,w\}$ with $w=p$ or $w=q$. Every pair in $\Omega\setminus J$ must cost $T$ at most $U_T$, or the first exchange applies. With $m=\max(a,s)$, the precise necessary inequalities are

$$
\begin{array}{ll}
J=\{g,p\}: & m+q\le U_T,\\
J=\{g,q\}: & m+p\le U_T.
\end{array}
$$

Here the old source pair and every old $T$ pair are already paid at $T$; the displayed sum is the largest remaining mixed pair in each case. In either orientation $m+q\le U_T$, and $a+g>U_T$ gives $g>q$. These conclusions hold in both ranking sectors, including physical ties or zeros.

### The top pair in the dominant ranking

Suppose the top two of $\Omega$ at $T$ pay the top three of their complement. Any chosen top pair $P$ strictly improves $T$ and pays all heads of its four-good complement $V$. The [four-good complement proposition](#lemma-three-funded-four-good-complement) requires a surviving $P$ to meet $X_Q$. Otherwise $V$ contains $X_Q$, which meets $b_S$ if $Q=S$ or is the old funded receipt at $E$ if $Q=E$. Since $g>q$ and $p\ge q$, it follows that

$$\min(g,p)<m\le p+r.$$

Indeed if $m\le\min(g,p)$, one may choose $P=\{g,p\}$, disjoint from the source. If a top pair contains $g$, it therefore contains a source item, and $V$ contains all of $X_T$. Thus $V$ pays at $T$ for every atom in $P\cup Y$. The disjoint-maximizer exchange of the four-good-complement proposition now succeeds unless all three outside rows have the same unique maximizing atom $y$ in $P\cup Y$. This $y$ belongs to $Y$, since a fan has a maximizer there. In that exceptional case $y$ is also the unique most valuable atom outside $h$ in **each** of the three outside rows: both fans and $E$ price $V$ below the appropriate maximum on $P\cup Y$ by the same proposition. If no top pair contains $g$, its two goods have prices strictly greater than $g$; as $s<g$ and $q<g$, those goods are necessarily $a,p$.

### A disjoint strictly improving triple in either ranking

For every physical $w\in X_T$ put $J_w=\{g,w\}$ and $V_w=\Omega\setminus J_w$. At a surviving maximum,

$$H_T(V_w)>\max\{U_T,v_T(J_w)\}.$$

If $v_T(J_w)\le U_T$, the strict improvement $a+g>U_T$ implies $a>w$. Replacing $w$ by $a$ in $X_T$ gives a triple in $V_w$ worth more than $U_T$. If $v_T(J_w)>U_T$ and $J_w$ pays $H_T(V_w)$, use the four-good-complement proposition with $J_w$ as the strict pair. Its complement contains the original source $\{a,s\}$, hence meets the fan threshold when $Q=S$ or the original funded receipt when $Q=E$. This disposes of the second case.

In particular $H_T(V_p)=\max(a+s+q,m+q+r)>U_T$, so $a+s>p+r$ or $m>p$. Also $g<2q+r$. Otherwise $g+p$ pays both terms. Indeed $a+s\le U_T=p+q+r$, and $m\le p+r$ with $r\le q$. Moreover $g+p>U_T$, since $q>0$ or else $q=r=0$ and $g>q$. This contradicts the displayed inequality. Together these results force $q<g<2q+r$.

Now choose any qualifying $J=J_w$ supplied by the preceding reduction and write $V=V_w$. If $s>w$ at $T$, give $T$ the disjoint triple $\{s\}\cup(X_T\setminus\{w\})$. It strictly improves $T$ and every head is a pair outside $K$, hence costs at most $b_i$ in either fan row and at most $U_E$ at $E$. Give $J$ to its qualifying owner and distribute $h,Y$ as before. All comparisons hold. Thus $s\le w\le p$ is necessary. In the dominant sector, this also means the only possible top pair containing $g$ is the original $K=\{a,g\}$. The pair $\{s,g\}$ would force $s\ge p$, so that equality lets one choose the source-disjoint top pair $\{p,g\}$ instead.

Finally the qualifying owner $i$ pays every pair in $V$ even from its old threshold. For a fan, $v_i(J)>b_i>v_i(K)$ gives $v_i(w)>v_i(a)$. For each $z\in\{s,p,q,r\}\setminus\{w\}$, the pair $\{w,z\}$ misses $K$ and costs less than $b_i$, so $\{a,z\}$ also costs less than $b_i$. All other pairs in $V$ already miss $K$.

If $E$ initially owns $Y$, it cannot qualify on $J$. Pair-owner optimality gives $v_E(g)\le\min_{y\in Y}v_E(y)$. Also $v_E(w)<H_E(Y)$. Otherwise offer a fan its highest atom among the two atoms of $Y$ and $w$, with the other two going to $E$, $K$ to $T$, and $h$ to the other fan. The chooser gets at least $b_i$ and pays both foreign pairs, $E$ receives at least its old $Y$ value, and $T$ strictly improves. Consequently $v_E(J)\le U_E$. If $E$ qualifies then $Q=E$; pair-owner optimality now gives $v_E(g)\le v_E(s)$, hence $v_E(K)\le U_E<v_E(J)$. This gives $v_E(w)>v_E(a)$. Each $\{w,z\}$ as above costs at most $U_E$ by disjointness from $K$, and thus so does every pair in $V$.

Accordingly the strict triple obtained from $V$ is automatically affordable at the new owner of $J$. At the two remaining observers receiving $h,Y$, the only heads of the triple that may still cost too much contain the source good $a$, since every other pair misses $K$. This last comparison is the same in both ranking sectors. The transfer assigning $Y$ to a fan uses the initial direction $v_i(K)<H_i(Y)$; the opposite original rejection does not supply this payment.

### Swapping the qualifying pair back to the champion

In fact every surviving qualifying $J=\{g,w\}$ with $w\in X_T$ has $v_T(J)<U_T$. Suppose instead that $T$ could keep its old receipt on $J$. Give its qualifying row $J$, give $T$ a strict triple $B\subset V_w$ from the preceding lemma, and assign $h,Y$ as above. This gives progress if neither remaining observer objects. The new owner of $J$ pays every pair of $B$. For an objection by a remaining observer, take its offending pair $H\subset B$.

- If a fan at $h$ objects, give that fan $H$, give $T$ the funded $J$, give $E$ its funded $Y$, and give the other fan $h$. This funds four agents on pairs and a singleton.
- If $E$ at $Y$ objects, give it $H$, give $T$ the pair $J$ and give the fans $h,Y$. Now $E$ strictly improves and $T$ weakly improves. The fan at $Y$ covers all ordinary atoms, so this is partial EFX.
- If a fan at $Y$ objects, the original qualifier was $E$. As shown above this forces $Q=E$, precisely the case where $Y=X_S$ was strictly envied by $E$. Give the fan $H$, its peer $h$, $T$ the pair $J$ and $E$ the pair $Y$. The objecting fan strictly prefers $H$ to its whole $Y$ and hence pays all ordinary atoms from $b_i$. Again $E$ strictly improves and $T$ weakly improves.

These cases also cover equality $v_T(J)=U_T$. Write $u$ and $t$ for the other two old atoms, ordered as $u\ge t$ at $T$. The surviving strict bound on $v_T(J)$, the absence of a disjoint strictly improving pair, and $K$'s strict gain give

$$w<a\le w+t,\qquad u<g<u+t,\qquad (a-w)+(g-u)>t,\qquad s\le w.$$

Indeed $g+w<U_T=w+u+t<a+g$ gives $w<a$ and $g<u+t$. Also $a+u\le U_T$ gives $a\le w+t$ and then $g>u$. In particular $t>0$. For $w=p$ or $q$ supplied by the original qualifying-head argument, $t=r$. The strict triple at $T$ can now be fixed as $B=\{a,u,t\}$ because $a>w$. A direct assignment of $B,J,h,Y$ can fail only if one of the last two receivers cannot pay $\{a,u\}$ or $\{a,t\}$. If $H=\{a,x\}$ is such an offending pair, write $k$ for the other atom in $\{u,t\}$. Then padding **either** $H$ or $J$ with the same physical $k$ strictly improves $T$. Their values exceed $U_T$ respectively by $a-w>0$ and $g-x>0$. This identifies the two competing pairs and the common additional good without a ranking assumption.

<a name="lemma-three-funded-two-pair-all-ranks"></a>

### The two-pair favorite obstruction in both champion rankings

Consider an [original three-funded source exchange](#lemma-three-funded-general) at a $1,2,2,3$ partial EFX maximum with both fans $S,D$ rejecting a source promotion $K$ against the companion pair $Y$. Agent $D$ initially holds their shared favorite $h$ bare, and $S$ is the sole unfunded row. Both $K$ and $Y$ are pairs, $K=\{a,g\}$ strictly improves its funded champion $T$, and $Y$ is worth at least the funded row $E$'s old receipt $U_E$. For each fan put $b_i=H_i(Y)$, where $H_i$ is the largest value of an actual one-good deletion. Thus $v_i(K)<b_i$. The old-source construction gives $Y=X_E$ if the source is $Q=S$, and $Y=X_S$ strictly envied by $E$ if the source is $Q=E$. Put $\Omega=G\setminus(\{h\}\cup Y)$.

The [old-pair append lemma](#lemma-three-funded-pair-owner-append) eliminates an old pair at $T$. In any surviving case let $X_Q=\{a,s\}$, $X_T=\{p,q,r\}$ with $p\ge q\ge r$ in row $T$. Prices without subscripts in scalar inequalities are at $T$. Every pair in $L=\{s,p,q,r\}$ misses $K$, hence costs strictly less than $b_i$ at either fan and at most $U_E$ at $E$. The two fans can buy every ordinary atom from $b_i$. The source-retaining arrangement gives $T$ the strict triple $M=\{g,p,q\}$, gives $Q$ the triple $C=\{a,s,r\}$, and keeps $h,Y$ at their original owners. The [rank and payment inequalities](#lemma-three-funded-pair-promotion-ranks) prove $T$ pays all heads of $C$ and that one of $J=\{g,w\}$, $w\in\{p,q\}$, qualifies, meaning it costs more than $b_i$ at a fan or more than $U_E$ at $E$.

For **every** such qualifying $J$, let $u$ be the other of $p,q$. The common-rank reduction proves

$$w<a\le w+r,\qquad u<g<u+r,\qquad (a-w)+(g-u)>r,\qquad s\le w,\qquad s<g.$$

It also proves that the qualifying row pays every pair of $\Omega\setminus J$ from its old threshold. These are hand consequences of the original pair promotion and apply to both rankings.

### Every three goods outside the champion pair are affordable

Every pair of $L$ costs at most $U_T$ at $T$. It suffices to check $s+p$, since old $T$ pairs are already paid. If the qualifying pair uses $w=p$, then $s<g<q+r$. If it uses $w=q$ then $s\le q$. Either gives $s+p\le U_T=p+q+r$.

We claim every triple of $L$ costs strictly less than $b_i$ at both fans and at most $U_E$ at $E$. If a fan reaches $b_i$ on a triple, give it that triple, its peer $h$, $T$ the strict $K$, and $E$ the funded $Y$. If $E$ strictly exceeds $U_E$ on a triple, give it that triple, $T$ the strict $K$ and the fans $h,Y$. Every head of the new triple is a pair in $L$. The two outside observers among $S,D,E$ pay it from their thresholds, and $T$ pays it by the preceding paragraph. The triple owner can pay every exposed atom from the other packets. Thus each proposed transfer increases the two funded nonsingletons' receipts weakly with a strict increase at $T$, or yields a four-funded EFX seed.

### The singleton owner must object to the first triple

In particular $W=\{s,p,q\}$ is paid whole at the three outside thresholds. In the row of the old two-good source $Q$, pair-owner optimality gives $v_Q(g)\le v_Q(s)$. Both mixed heads $\{g,p\},\{g,q\}$ of $M$ cost no more than $v_Q(W)$ there. The remaining head $\{p,q\}$ is also contained in $W$.

At the old owner of $Y$, the free $g$ costs at most its lesser $Y$ atom by pair-owner optimality. Each of $p,q$ costs it at most its higher $Y$ atom. For a fan this follows from the ordinary atom bound. For $E$ it follows from a separate-atom swap. A good $p$ or $q$ weakly above its higher $Y$ atom lets a fan take its favorite among that atom and the two goods in $Y$, with $E$ receiving the other two, $T$ its strict $K$ and the other fan $h$. The chooser pays the remaining two whole atoms and can pay $K$ from $b_i$, while $E$ gets at least its old $Y$ value. Therefore the old $Y$ owner pays $\{g,p\},\{g,q\}$ from $Y$. The head $\{p,q\}$ was already paid from the corresponding threshold.

Consequently $E$ can always pay $M$ from $Y$. Agent $S$ can always pay $M$ from either $Y$ or $h$. In the source case it pays from $b_S$. In the old-$Y$-owner case, $Y$ is its old unfunded receipt valued strictly below $h$. The source itself can pay $M$ from $C$, since $C$ retains its old packet.

If $D$ also pays $M$ from $h$, use the source-retaining arrangement. Only the old owners of $h,Y$ can object, on a pair of $C$. If a fan objects, give it that pair, its peer $h$, $E$ the pair $Y$ and $T$ the triple $M$. If $E$ objects, give it that pair and assign the fans $h,Y$, again leaving $M$ at $T$. The objector increases its old receipt, which paid $M$ in the original proposed arrangement, and the other outsiders pay $M$ from their named packets by the bounds just proved. All other nonzero foreign heads are atomic. These transfers give progress, and the original arrangement was complete if nobody objected.

Thus $D$ strictly objects from $h$ to $M$. The old pair $\{p,q\}$ costs it less than $b_D$, so take an actual offending $J=\{g,w\}$, $w\in\{p,q\}$, with $v_D(J)>f_D=v_D(h)$. This is a qualifying pair, so the sharp inequalities above hold for its own choice of $w,u$.

### Only one of two rows can object to the second triple

The disjoint pair $\{a,u\}$ pays every individual good of $\Omega$ at $T$. Indeed $a>w\ge r$, $s\le w$ and $g<u+r<a+u$. Thus if $T$ favors any ordinary good in $\Omega$, give it $\{a,u\}$, give $D$ its funded $J$, give $E$ the funded $Y$, and give $S$ bare $h$. This is a four-funded EFX seed, with only atomic nonzero heads. All favorites of $T$ in a surviving instance are in $\{h\}\cup Y$.

Now give $T$ the strict triple $B=\{a,u,r\}$, $D$ its funded $J$, $E$ the pair $Y$ and $S$ its favorite $h$. The triple strictly improves on $X_T$ because $a>w$. Every receipt is funded. The qualifier $D$ pays all pairs of $B$. The other two observers pay its old pair head $\{u,r\}$, so any failure is at $S$ or $E$ on a pair $H=\{a,x\}$ with $x=u$ or $x=r$.

- If $S$ objects, its pair $H$ exceeds its global favorite price. If $T$ favors $h$, give $T$ bare $h$, $E$ its funded $Y$, $D$ its funded $J$ and $S$ this funded $H$. If $T$ favors a good of $Y$ and $E$ favors $h$, give $T$ the pair $Y$ and give $E$ bare $h$. Again all four are funded on a singleton and three pairs.
- If $E$ objects, its pair $H$ strictly exceeds $v_E(Y)\ge U_E$. If $T$ favors a good of $Y$, give it that pair $Y$, give $S$ bare $h$, and give $J,H$ to $D,E$. This is another all-four-funded EFX seed.

Both rows cannot object at once. A favorite of $T$ at $h$ uses the $S$ objection, and a favorite in $Y$ uses the $E$ objection. The remaining alternatives are therefore exactly an $S$-only objection with every favorite of $T$ in $Y$ and $h$ not a favorite of $E$, or an $E$-only objection with $h$ the unique favorite of $T$. The two rows may have had different offending physical heads. The argument includes ties and physical zero-price goods.

The $S$-only alternative also forces $Q=S$. If $Q=E$, its old source pair $\{a,s\}$ is funded and disjoint from $J$. Give that source pair to $E$, give $T$ its funded $Y$, give $J$ to $D$ and give $h$ to $S$. All four packets are funded and their only nonzero heads are atomic.

In fact the $S$-only alternative forces $T,E$ to have the **same unique favorite** in $Y$. Write a favorite of $T$ as $y\in Y$. A favorite of $E$ outside $\{h,y,g,w\}$ would yield a four-funded seed by giving that favorite bare to $E$, bare $y$ to $T$, the pair $g+w$ to $D$, and $h$ to $S$. The $S$-only alternative excludes $h$ at $E$. Since $Q=S$, agent $E$ owned $Y$. The separate-atom swap above gives $v_E(w)<H_E(Y)$, and the old pair-owner comparison gives $v_E(g)\le\min_{t\in Y}v_E(t)$. Thus $w$ cannot be a favorite of $E$. If $g$ is a favorite, both atoms of $Y$ are also favorites, so one differs from $y$ and supplies the same four-funded seed. All other surviving favorites of $E$ and $T$ must therefore equal $y$. This eliminates the $S$-only alternative whenever the four unique favorites form a two-one-one pattern.

### Three agents with the same strict favorite

Suppose three agents share one unique favorite and the fourth has a distinct unique favorite. Use the maximum that, after funded count, prioritizes the private row's truncated normalized surplus, then all other truncated surpluses in a fixed order, receipts and assigned cardinality. The three-funded two-singleton star reduction remains valid, since the sole old row that could have positive surplus strictly increases at every non-Pareto star exchange. All transfers before the last two alternatives above preserve the receipts of the two previously funded nonsingletons with at least one strict increase, or provide a four-funded seed or a complete allocation. The other two agents started with zero truncated surplus. Thus these transfers are valid for this preselected maximum as well.

The shared favorite must be $h$, since $S,D$ both favor it. The $S$-only alternative would make $T$ the private row, forcing $E$ to favor $h$, an already resolved assignment. In the $E$-only alternative, $S,D,T$ favor $h$ and $E$ is the priority row. Assign $H$ to $E$, $J$ to $D$, bare $h$ to $T$ and $Y$ to $S$. The first three are funded and $S$ pays both new pairs' atoms from $b_S$. The priority row strictly improves over $U_E$ and was already funded, so its truncated surplus strictly increases. This contradicts the maximum or funds all four.

Thus the **original** two-pair rejection $v_i(K)<H_i(Y)$ cannot remain in either champion ranking for strict $3+1$ favorites. In particular the proof covers the sector in which the champion's two largest ordinary goods can pay every deletion from their four-good complement. The reverse original rejection $v_i(Y)<H_i(K)$ requires separate reasoning because assigning $Y$ to a fan need not pay the new atomic heads.

<a name="lemma-three-funded-two-pair-two-groups"></a>

### The original two-pair rejection with two strict favorite groups

Suppose two agents share strict favorite $h$ and the other two share a distinct strict favorite $y$. Ties and zero prices on other goods are permitted. Assume a three-funded partial EFX allocation exists. The [four-funded completion theorem](#lemma-funded-kernel) applies whenever a partial EFX allocation pays all four global favorite prices. In its absence use the protected-group selection from the [protected-group theorem](#lemma-three-funded-reversed-groups), summarized here so the choice precedes all source and champion labels.

On the seven regular goods $R$ outside the two physical favorites, let $\mathcal A_G$ be the family of pairs funding at least one member of group $G$. A group has the required matching when its two different members sponsor disjoint regular pairs. If precisely one group has such a matching, protect that group. If both do, protect a group with smaller $|\mathcal A_G|$, breaking ties arbitrarily. If neither does, protect any group paid at both members by the given three-funded allocation. A matchable group can always be protected. Reserve the other group's favorite for one member of that group, and offer its peer the choice of the two sponsored pairs and the matching group's bare favorite. The two protected members receive either their sponsored pairs or one sponsored pair and their own favorite. The chooser pays the other whole options and faces a singleton of zero head. This gives the requisite partial EFX starting allocation. Maximize the two protected receipts first in a fixed order, then the other receipts and assigned cardinality, among three-funded states paying the protected group. The two-singleton elimination has already been proved for this choice.

**Theorem.** At this maximum, the original rejection of a strict champion pair $K$ against the deletion head of a companion pair $Y$ by both fans is resolved, in both ordinary-good ranking sectors.

Use the [two-pair theorem for both rankings](#lemma-three-funded-two-pair-all-ranks). Write $S,D$ for the unprotected group $A$, $T,E$ for the protected group $Z$, and relabel the favorites $h,y$ according to these roles. The $E$-only final objection would require $T$ to favor $h$, impossible. The $S$-only alternative gives $Y=\{y,z\}$ as the original packet of $E$. Its two fan witnesses are disjoint regular pairs

$$J=\{g,w\}\quad\text{at }D,\qquad H=\{a,x\}\quad\text{at }S,$$

each strictly above its sponsor's global favorite price. The original promotion $K=\{a,g\}$ strictly improves $T$. The old $T$ triple has three distinct goods $w,u,r$, with $u\ge r$ at $T$ and $x\in\{u,r\}$. The all-rank theorem also gives $a>w$ at $T$ and proves that $\{a,u\}$ cannot fund $T$, since $J,Y,\{h\}$ would fund the other three. In the two fan rows $b_i=H_i(Y)$ pays every ordinary atom, $v_i(K)<b_i$, and every pair in $L=\{s,w,u,r\}$ costs strictly less than $b_i$, where $s$ is the other source item.

Since $A$ has a matching by $J,H$, the protected choice requires $Z$ to have one too. A disjoint pair from $\mathcal A_A$ and $\mathcal A_Z$ would already fund four agents on two pairs and two bare favorites. Thus every pair in either family must meet every pair in the other. In particular any two disjoint sponsored pairs of $Z$ form one of the two crossed matchings of $J,H$.

If the matching is $\{g,x\}$ and $\{w,a\}$, then $K=\{a,g\}$ gives a third distinct member of $\mathcal A_Z$. A pair meeting the first two disjoint pairs takes one good from each. If it also meets $K$, its only possibilities are $\{g,w\},\{a,x\},\{a,g\}$. Neither fan can fund $\{a,g\}$ because its value is below $b_i\le f_i$. Hence $|\mathcal A_A|=2<3\le |\mathcal A_Z|$, contrary to the selection of the protected group.

It remains that the matching is $K$ and $P=\{w,x\}$. At $T$ the latter pair is strictly below $\{a,u\}$, because $a>w$ and $x\le u$. It cannot fund $T$, so $E$ funds $P$ and $v_E(P)\ge v_E(y)$. Each of $\{z,w\},\{z,x\}$ misses one of the fan witnesses $H,J$. Neither can fund $E$ or $T$, by the cross-family intersection rule. In particular

$$v_E(w)>v_E(z),\qquad v_E(x)>v_E(z),$$

since $w+x$ funds $E$ but neither $z+x$ nor $z+w$ does. The same two pairs $\{z,w\},\{z,x\}$ cannot fund either fan, since each misses the protected funded $K$.

If a fan weakly prefers $z$ to $y$, give that fan $\{z,w\}$, give $E$ the pair $\{y,x\}$, give $T$ the strict $K$ and the other fan $h$. The recipient of $\{z,w\}$ gets at least its $b_i=v_i(z)$ and can afford all exposed atoms, including $y$. At $E$, replacing $z$ by $x$ strictly improves its old receipt on $Y$. All other nonzero heads are atomic. Thus a surviving case has both fans strictly preferring $y$ to $z$, so $b_i=v_i(y)$ for both.

Give one fan bare $y$, its peer bare $h$, $T$ the pair $K$, and $E$ the triple $\{z,w,x\}$. The triple weakly improves $E$ over its original $Y$ because $P$ funds $E$. Agent $T$ pays $P$ from its funded receipt and pays the other two triple heads $\{z,w\},\{z,x\}$, which cannot fund $T$. The fan at $h$ pays $P$ since $P\subset L$, and pays the other two heads since neither can fund a fan. The fan at $y$ pays both atoms of $K$ and the head $P$ from $b_i$. If it pays the other two heads, the resulting partial EFX state strictly improves $T$ while keeping $E$ funded and at least at its old receipt.

Otherwise that fan strictly prefers to its bare $y$ one of the heads $\{z,w\}$ and $\{z,x\}$. Give it that pair and give $E$ the pair consisting of $y$ and the other member of $P$. Keep $T$ on $K$ and the other fan on $h$. The fan now strictly exceeds its $b_i$ and pays every external atom, including $y$. Agent $E$ strictly improves because either available member of $P$ exceeds $z$ in its row. Both protected agents therefore stay funded and improve, with every nonzero head atomic.

This resolves the second matching and proves the theorem. The result uses the protected group selected from the original two regular-pair families. It concerns the original direction $v_i(K)<H_i(Y)$ and does not identify a reoriented promotion with an original one.

<a name="lemma-three-funded-reverse-triple-owner"></a>

### A second improving triple in the reverse two-pair rejection

**Proved reduction.** Use the [three-funded partial maximum](#lemma-three-funded-general). The unpaid source $S$ owns $\{a,s\}$, $D$ holds their shared favorite $h$, the funded row $T$ owns a triple $X$, the funded row $E$ owns a pair $Y$, and $g$ is free. The pair $K=\{a,g\}$ strictly improves $T$. Each fan $i=S,D$ values $Y$ strictly below $b_i=\max(v_i(a),v_i(g))$. These are the original source quantities. The [reverse old-pair theorem](#lemma-three-funded-reverse-pair-owner) handles a champion owning a pair.

Write $L=X\cup\{s\}$, $U_i=v_i(X_i)$ and $f_i=\max_{j\in G}v_i(j)$. Good labels joined by $+$ denote their disjoint union. All old rows can pay every atom except possibly $h$. Throughout, a partial EFX assignment that funds both $T,E$, preserves their old receipts with at least one strict increase, and funds at least one of $S,D$, advances the chosen objective or supplies four funded agents. The same comparisons work with the fixed surplus priorities used for strict favorite patterns.

### Every observer pays pairs of the four remaining source and champion goods

If a pair in $L$ reaches $b_i$ for a fan, give that pair to that fan, $h$ to its peer, $K$ to $T$ and $Y$ to $E$. The first fan pays the exposed atoms of $K$ from $b_i$ and those of $Y$ even from its whole price bound. All other nonempty heads are singletons and their observers are funded. Thus every pair in $L$ costs strictly less than $b_i$ in both fan rows. Every atom in $L$ does also, by nonnegativity. The good $g$ costs $S$ at most $s$, since otherwise $S$ could replace $s$ by $g$ in its old pair, expose only affordable atoms and strictly improve. It follows that $a$ is the unique favorite outside $h$ at $S$.

If any pair in $L\cup\{g\}$ strictly improved $T$, give it to $T$, give bare $a$ to $S$, $h$ to $D$, and $Y$ to $E$. All heads are atomic or empty. Thus every such pair costs at most $U_T$. Combined with $v_T(K)>U_T$ this yields $v_T(a)>\max_{\ell\in L}v_T(\ell)$. Since the old $S$-packet was an unenvied source, $v_T(a+s)\le U_T$, so $v_T(g)>v_T(s)$.

If a pair contained in $Y\cup\{s,g\}$ strictly improved $E$, give the pair to $E$, leave $X$ with $T$, and give bare $a,h$ to $S,D$ respectively. Both fans can now pay every head of $X$ by the pair bound on $L$, and $E$ retains its old payment of those heads. This exchange shows
$$
v_E(s),v_E(g)\le\min_{y\in Y}v_E(y).
$$

Suppose a pair $B\subset L$ reaches $U_E$ at $E$. Try the complete assignment $S:K,\ D:h,\ T:X,\ E:Y+s$. All rows pay the old $X$ heads and the exposed atoms. A failure must be at a fan or at $T$ on some two-good head $J$ of $Y+s$. Give $J$ to that objector. We can still keep $E$ at $U_E$ on a disjoint pair. Use $B$ if $B\cap J=\varnothing$. Otherwise $B=s+x$ and $J=s+y$ for $x\in X,\ y\in Y$. Since $B$ reaches $U_E$ and $s$ is at most the cheaper atom of $Y$ at $E$, $x$ costs at least its dearer atom. Give $E$ the pair made from $x$ and the other atom of $Y$.

For a fan objection, keep $K$ at $T$ and $h$ at the other fan. The objector gets more than $b_i$, a price that pays every non-$h$ atom in its row. For a $T$ objection, give the fans $a,h$ respectively. All nonempty heads are atomic, $T$ strictly improves and $E$ retains its funded price. Hence in a surviving case **every pair in $L$ costs strictly less than $U_E$ at $E$**.

### A strict gap at the funded pair owner

Every pair of $L$ is now covered from $b_i$ at the fans and from $U_T,U_E$ at the funded nonsingletons. A triple $P\subset L$ reaching $b_i$ at a fan can go to that fan, with its peer on $h$, $T$ on $K$ and $E$ on $Y$. If such a triple strictly improves $T$, give it to $T$, give either fan $K$, its peer $h$ and $E$ its old $Y$. All heads of $P$ are covered by the pair bounds, and a fan on $K$ pays every non-$h$ atom. In both cases $T$ strictly improves and $E$ keeps its receipt. Thus every such triple costs strictly less than $b_i$ at both fans and at most $U_T$ at $T$. In particular $v_T(s)\le\min_{x\in X}v_T(x)$ by replacing one atom of $X$ at a time.

If all these triples also cost at most $U_E$ at $E$, give $L$ to $T$, $Y$ to $E$, $K$ to $S$ and $h$ to $D$. This allocates all nine goods and every physical deletion of the quartet is one of the bounded triples. So any unresolved case satisfies
$$
\max_{\substack{B\subset L\\ |B|=2}} v_E(B)
\ <\ U_E\ <\
\max_{\substack{P\subset L\\ |P|=3}} v_E(P).
$$
Every improving triple $P$ in this display is disjoint from $K,Y,h$. Its heads are affordable at the two fan thresholds and the two original funded receipts.

### The singleton owner must strictly prefer a specified kind of pair

Append $g$ to the old pair $Y$, leaving $S$ on $a+s$, $T$ on $X$ and $D$ on $h$. Row $S$ pays $Y$ whole from $a$ and pays each mixed head $y+g$ from $a+s$, because $v_S(g)\le v_S(s)$. The old $X$ heads remain affordable to everyone. If $T$ objects to a pair $J\subset Y+g$, give $J$ to $T$, any improving triple $P\subset L$ to $E$, bare $a$ to $S$ and $h$ to $D$. The two packets are disjoint. The fan thresholds and the improving $T$ receipt pay all heads of $P$, while $E$ is funded and pays every exposed atom. Both $E,T$ strictly improve.

If neither $T$ nor $D$ objects, the append itself completes. If $D$ objects, the original $v_D(Y)<b_D\le f_D$ excludes $Y$ as the offending head. Thus in every surviving case, for some physical $y\in Y$,
$$
v_D(g+y)>f_D=v_D(h).
$$

These inequalities leave an explicit exchange problem. Agent $T$ strictly prefers $a+g$, agent $D$ strictly prefers $y+g$, and agent $E$ strictly prefers a triple of $L$. The first two requests share $g$. The deductions above hold for weak atom rankings, and every head in the proof ranges over physical deletions, including zero-price ones.

<a name="lemma-reverse-pair-six-good-cut"></a>

### A six-good cut when the champion can choose a favorite outside the singleton

**Proved.** In the [reverse rejection with an old triple at the champion](#lemma-three-funded-reverse-triple-owner), the case closes if $T$ has any global favorite other than $h$. All other comparisons may be tied. The proof also establishes that $h,a,g$ are the only possible favorites of $T$ in a surviving configuration.

Use the original names from that reduction. Write $X=\{p,q,r\}$ in weakly decreasing order at $T$, $L=X\cup\{s\}$, and $Y=\{y,z\}$ with $y$ at least as valuable as $z$ at $D$. The reduction supplies an $E$-improving triple $P\subset L$ whose heads are affordable from both old funded receipts and both fan thresholds. It also gives $v_D(g+y)>v_D(h)=f_D$. Agent $S$ has unique residual favorite $a$, with $v_S(g)\le v_S(s)$. Agent $E$ has $v_E(g)\le\min(v_E(y),v_E(z))$. As before, $U_i$ denotes the old receipt and $f_i$ the maximum singleton price in each row.

### Two different residual favorites for the fans

The original source $S$ strictly envies the bare $h$. Hence $v_D(a+g)\le f_D$. Otherwise give $h$ to $S$ and $a+g$ to $D$, keeping $X,Y$ at their old owners. Both movers strictly improve and the only new foreign heads are affordable atoms. Comparing this bound with $v_D(g+y)>f_D$ gives $v_D(y)>v_D(a)$. The reverse rejection $v_D(Y)<\max(v_D(a),v_D(g))$ therefore forces
$$
v_D(g)>v_D(Y).
$$
Every atom of $L$ costs less than this same threshold by the earlier reduction, so $g$ is the unique residual favorite at $D$.

With $D$ receiving bare $g$, $S$ on $h$ and $E$ on $Y$, a pair $a+x$ with $x\in L$ strictly improving $T$ would advance the maximum. All exposed atoms would be affordable from $g$ at $D$. Thus $v_T(a+x)\le U_T$ for all $x\in L$. The preceding reduction already proved $v_T(g+x)\le U_T$. Since $v_T(a+g)>U_T=v_T(p+q+r)$, these two bounds imply
$$
v_T(p)<\min(v_T(a),v_T(g))
\ \le\ \max(v_T(a),v_T(g))\ \le\ v_T(q+r).
$$
We also have $v_T(s)\le v_T(r)$.

Every pair $J\subset Y\cup\{g\}$ costs **strictly less** than $U_T$ at $T$. If it reached $U_T$, give $J$ to $T$, $P$ to $E$, bare $a$ to $S$ and $h$ to $D$. Both fans and $T$ pay every head of $P$, $T$ stays funded and $E$ strictly improves. In particular $v_T(y),v_T(z)<v_T(a)$ by comparison with $v_T(a+g)>U_T$. The order bounds now give the stated restriction on the favorites of $T$.

### Four goods any two of which fund the champion

Suppose $T$ favors a good other than $h$. Its floor is then $\max(v_T(a),v_T(g))$. Every pair of the four goods $C=\{a,p,q,r\}$ funds $T$, since its cheapest pair costs $v_T(q+r)$.

Put $R=\{a,z\}\cup L$. If any pair of $R$ funds $E$, give it to $E$, give two remaining goods of $C$ to $T$, give $g+y$ to $D$ and $h$ to $S$. The packets are disjoint and all four rows are funded. Every foreign head is atomic or empty, so [funded completion](#lemma-funded-kernel) applies. The same seed uses a bare favorite of $E$ anywhere in $R$. Consequently all pairs of $R$ cost strictly less than $f_E$ at $E$, and $E$ must favor $h$ or $y$. Indeed any favorite outside $R,h,y$ could only be $g$, in which case $y$ is also a favorite by the bound on $v_E(g)$.

Every pair $J\subset\{a\}\cup L$ costs strictly less than $f_S$ at $S$. If $J$ funded $S$, give $J$ to $S$ and any two unused goods of $C$ to $T$. When $E$ favors $h$, give $h$ to $E$ and $g+y$ to $D$. When $E$ favors $y$, give $y$ to $E$ and $h$ to $D$. These are four-funded seeds in both cases.

### The complete cut

Keep $h$ at $S$ and give $Y$ to $E$. Set $\Omega=\{a,g\}\cup L$. Row $S$ pays all pairs of $\Omega$ from $h$. Pairs avoiding $g$ were just bounded. A pair $g+x$ for $x\in X$ costs at most $s+x$, already bounded, and $g+a,g+s$ both cost at most $a+s$ since $a$ is the residual favorite and $v_S(g)\le v_S(s)$. At $E$, pairs of $\Omega$ avoiding $g$ belong to $R$. Replacing $g$ in any other pair by $z$ gives a pair of $R$ of at least the same value in that row. Thus $E$ pays all pairs of $\Omega$ from $Y$, which has value $U_E\ge f_E$.

Write the six goods of $\Omega$ in decreasing order at $T$ as $t_1,\ldots,t_6$, with $\{t_1,t_2\}=\{a,g\}$ and $(t_3,t_4,t_5,t_6)=(p,q,r,s)$. Ties can be resolved in this order. Cut
$$
\{t_1,t_3,t_6\}\quad\big|\quad\{t_2,t_4,t_5\}.
$$
The first triple pays $t_2+t_4$ at $T$. The second pays $t_1+t_3$ because $v_T(t_4+t_5)\ge v_T(t_1)$ and $v_T(t_2)\ge v_T(t_3)$. These are the respective largest physical heads on the opposite side. Each triple also pays both atoms of $Y$ at $T$: the first contains $t_1$ and the second pays $t_1$ from $t_4+t_5$.

Let $D$ take its preferred triple and give the other to $T$. One side contained its residual favorite $g$, so the chooser receives at least $v_D(g)>v_D(Y)$. Both active owners pay the other triple's heads and the atoms of $Y$. Both spectators pay every new pair head. This gives complete EFX on all nine goods, including all zero-price deletions.

<a name="lemma-three-funded-reverse-private-companion"></a>

### The private companion in the reverse two-pair case

**Proved.** Consider the [original reverse exchange](#lemma-three-funded-reverse-triple-owner), two-pair rejection in a strict $3+1$ favorite pattern. Suppose the three agents $S,D,T$ have unique favorite $h$, while $E$ has a distinct unique favorite $e$. At the original allocation $S$ owns $\{a,s\}$, $D$ owns bare $h$, $T$ owns the triple $X$, and $E$ owns $Y=\{y,z\}$. The free good is $g$, the original strict $T$ promotion is $\{a,g\}$, and $L=X\cup\{s\}$. Use the three-funded maximum that, after funded count, prioritizes the private row's truncated normalized surplus, followed by the other surpluses, receipts and assigned cardinality. The private row $E$ is already funded, so a strict gain at $E$ suffices when at least three rows remain funded.

The [two fan thresholds and champion rankings](#lemma-reverse-pair-six-good-cut) and the preceding reduction give a physical triple $P\subset L$ with $v_E(P)>v_E(Y)$. Both fans pay every pair of $P$ from their respective highest regular atoms. These highest regular atoms are $a$ at $S$ and $g$ at $D$. Choose $y$ as a $D$-highest atom of $Y$, so that $J=\{g,y\}$ strictly exceeds the global favorite price $f_D=v_D(h)$. Also $v_E(g)\le\min(v_E(y),v_E(z))$ by old pair-owner optimality. At $T$ the atom $a$ is strictly more valuable than any member of $L$. Indeed the pair of $g$ with any atom of $X$ costs $T$ at most $U_T$, while $a+g>U_T$; $s$ costs $T$ no more than the cheapest atom of $X$.

Give $T$ bare $h$, give $E$ the strict $P$, give $D$ its funded $J$ and give $S$ bare $a$. All comparisons outside $T$ hold. Agent $S$ pays $J$'s atoms from its residual favorite and pays $P$'s heads from the stated bound. Agent $D$ covers the $P$ heads as well, and $E$'s funded gain pays all atoms. If $T$ pays $H_T(P)$ from $h$, this allocation funds at least three and increases the priority receipt. Hence in any surviving configuration $P$ contains a pair $B$ with $v_T(B)>f_T$.

First $e$ must be the particular atom $y$ in $D$'s funded pair. The strict $E$ favorite cannot be $g$ by the old pair-owner bound, and differs from $h$ by hypothesis. If $e$ is outside $B\cup\{g,y,h\}$, give bare $e$ to $E$, $B$ to $T$, $J$ to $D$ and bare $h$ to $S$. If $e\in B$, replace $e$ in $T$'s pair by $a$ and use the same assignments. This replacement increases the funded $T$ receipt since $B\subset L$; the new pair is physically disjoint from $e,J,\{h\}$. Both constructions fund all four on atomic or zero heads.

Now work with $e=y$. Suppose some $\ell\in L$ satisfies $v_E(\ell)>v_E(z)$. Give $E$ the pair $\{y,\ell\}$, $S$ bare $h$, and $D$ bare $g$. Give $T$ its funded $B$ if $\ell\notin B$. Otherwise replace $\ell$ in $B$ by $a$ again. At least $E,T,S$ are funded. The only other observer, $D$, gets its highest regular atom and faces only regular atoms after a deletion. Thus EFX holds. The new $E$ pair strictly improves over its old $Y$, contradicting the selected maximum unless all four are funded.

It follows that every member of $P$ costs $E$ at most $v_E(z)$. But $v_E(P)>v_E(y)+v_E(z)$, so removing **any** member leaves $E$ a pair worth strictly more than $v_E(y)=f_E$. Write $B=\{b_1,b_2\}$ and $P=\{b_1,b_2,c\}$. Assign $\{b_1,c\}$ to $E$, $\{a,b_2\}$ to $T$, $\{g,y\}$ to $D$ and bare $h$ to $S$. The $E$ pair funds its owner by the deletion bound, and the $T$ pair is worth more than the funded $B$. The four funded packets have only atomic or zero foreign heads. The [funded completion theorem](#lemma-funded-kernel) applies.

This closes the reverse original pair-pair branch when $T$ shares $h$ and the protected companion $E$ has the unique private favorite. The argument does not require the old $T$ triple $X$ to fund $E$.

<a name="lemma-four-agents-without-three-unique-fans"></a>

### Complete EFX unless three agents have the same unique favorite

**Theorem (proved).** Let four agents have arbitrary nonnegative additive valuations on nine goods. Suppose there is no good which is the **unique** most valuable good of at least three agents. Then a complete EFX allocation exists, with every physical one-good deletion tested. Equivalently, it suffices to select one favorite per agent so that no good is selected more than twice. The theorem imposes no bound on any other price.

### When the favorites are unique

With four distinct favorites, assign each agent its own bare favorite and apply [funded completion](#lemma-funded-kernel). Otherwise the hypotheses allow precisely two agents sharing a favorite and two different private favorites, or two groups of two agents with different favorites.

In the first pattern, three distinct bare favorites immediately give a three-funded partial EFX allocation. In the second, the [two-group entrance](#lemma-two-favorite-groups) gives a complete allocation or a three-funded start. Select the maximum in the first pattern by the [general three-funded rule](#lemma-three-funded-general), and in the second by the [protected-group rule](#lemma-three-funded-reversed-groups). The latter choice is made before any source is identified. Both rules eliminate incomplete shapes other than $1,2,2,3$ with one free good. A four-funded seed gives complete EFX immediately.

In that last shape the only unfunded agent $S$ and the singleton owner $D$ share the favorite $h$. Write $T$ for the funded champion and $E$ for the other funded agent in the [original source construction](#lemma-three-funded-general). It either completes, improves the chosen maximum, or exhibits two disjoint packets $K,Y$. The proper promotion $K$ comes from a source bundle and the free good. $Y$ is the protected old packet. Both fans then reject the same direction of comparison between one whole packet and the other's largest deletion head. The promotion has size two or three, since an improving singleton would be an individually unaffordable atom. The two packets cannot both be triples, because an original proper triple promotion requires an old triple at the source, which leaves only pairs among the other nonsingletons.

| Original packet sizes and rejection | Reason this case closes |
|---|---|
| $Y$ is a triple | If both fans reject $K$, use the [triple-companion proof](#lemma-three-funded-triple-companion). If both reject $Y$, the champion originally owned a pair, so the [reverse old-pair exchange](#lemma-three-funded-reverse-pair-owner) applies. |
| $K$ is a triple and $Y$ a pair | Rejection of $Y$ closes by the [two-arrow exchange](#lemma-three-funded-two-arrow-completion). Rejection of $K$ can survive at these specified maxima only when all four unique favorites coincide. [Opposite rejection and its favorite patterns](#lemma-three-funded-one-objector-pairs) |
| $K,Y$ are pairs and both fans reject $K$ | An old pair at $T$ closes by the [pair-owner append](#lemma-three-funded-pair-owner-append). For an old triple, the [two-rank reduction](#lemma-three-funded-two-pair-all-ranks) excludes two different private favorites. The [protected-group exchange](#lemma-three-funded-two-pair-two-groups) excludes two groups of two. |
| $K,Y$ are pairs and both fans reject $Y$ | The [reverse old-pair exchange](#lemma-three-funded-reverse-pair-owner) covers an old pair at $T$. For an old triple, the [six-good cut](#lemma-reverse-pair-six-good-cut) applies: $S,D$ already share $h$, so $T$ has its unique favorite outside $h$ in both patterns. |

The exchanges before the final cuts either produce complete EFX, fund all four agents, or preserve the two original funded nonsingletons' receipts with a strict increase at an active row, as specified in the linked proofs. In the two-group selection the two funded nonsingletons form the protected group. This accounts for every original direction and arity at its required maximum.

### Favorite ties and zero prices

To see the equivalence in the statement, make two copies of each physical good just for selecting favorite representatives. Match an agent to a copy of any of its favorite goods. Any one or two agents have at least two neighboring copies. Any three or four agents have at least four neighboring copies unless all their favorite sets are the same singleton. The hypothesis excludes that exception. Hall's theorem gives the selection, and the converse is immediate for three agents whose only possible choice is the same good. These copies are never part of an allocation.

For each positive integer $n$, increase each agent's price for its selected physical favorite by $1/n$, leaving all other prices in that row fixed. The selected favorites are now unique and still have multiplicity at most two, so the first part gives a complete EFX allocation. There are only finitely many assignments of nine labeled goods. Some fixed allocation works along an infinite subsequence. Every individual EFX comparison for that allocation is a weak inequality between finite sums of singleton prices and passes to the original valuations in the limit. This includes a deletion of a good worth zero in the original row.

The unrestricted question now requires only profiles with at least three agents sharing one **unique** favorite. In particular, every profile with two pairs of shared favorites, or with one shared pair and two distinct private favorites, is covered even if the selected goods are tied within their rows.

<a name="lemma-nonunanimous-favorites"></a>

### Complete EFX whenever the four agents do not have the same unique favorite

**Proved theorem.** Four agents with nine physical goods and arbitrary nonnegative additive prices have a complete EFX allocation if their four sets of favorite goods are not all the same singleton. In particular, a single agent with two tied favorites suffices, even if one of those goods is the other three agents' unique favorite. No assumption is imposed on prices below the favorites.

### The last strict favorite pattern

The theorem for [at most two copies of any selected favorite](#lemma-four-agents-without-three-unique-fans) settles all strict favorite profiles except three against one and unanimity. Consider three agents whose unique favorite is $h$ and a private agent whose unique favorite differs from $h$.

If the maximum number funded in a possibly partial EFX allocation is at most two, the [unrestricted shape reduction](#lemma-last-unfinished-shape) eliminates every shape except a two-funded $1,2,2,3$ with one free good. The [contested-triple reduction](#lemma-joint-pair-completion) and its private-favorite quartet and triple arguments show that a failure in that shape requires all four agents to have the same unique favorite. These earlier arguments use the audited three-agent theorem and the original funded-count identity. In particular they apply directly to the private-favorite profile. Four funded agents give [complete EFX](#lemma-funded-kernel).

It remains to take the three-funded maximum. After the funded count, prioritize the private agent's surplus above its own favorite price, truncated below at zero and normalized by its favorite price. Then use the other truncated surpluses in fixed order, the receipts, and assigned cardinality. A strict Pareto increase improves this objective. The [private-priority source argument](#lemma-three-funded-five-good-objections) eliminates the two-singleton shapes with this priority. In the remaining $1,2,2,3$ shape the unpaid agent $S$ and singleton owner $D$ share $h$. Write $T,E$ for the two funded nonsingleton owners. The usual transfers preserving both $T,E$ with at least one strict gain advance the surplus vector.

The [original source reduction](#lemma-three-funded-general) leaves the same promotion and companion arities as in the preceding theorem. A [triple companion](#lemma-three-funded-triple-companion) and a [reverse comparison with an old pair at the champion](#lemma-three-funded-reverse-pair-owner) already close. For a triple promotion, rejection of the companion is handled by the [two-arrow exchange](#lemma-three-funded-two-arrow-completion), and rejection of the promotion is handled for this favorite pattern by the [private-priority argument for the sole objector](#lemma-three-funded-one-objector-pairs). If both packets are pairs and the promotion is rejected, the [two-pair argument in both rankings](#lemma-three-funded-two-pair-all-ranks) closes at this same priority.

The last direction has both fans rejecting the companion pair against a head of the improving pair, and $T$ originally holding a triple. If $T$ is the private agent, the [six-good cut](#lemma-reverse-pair-six-good-cut) completes. Otherwise $E$ is the private agent. Its priority then yields an improving triple whose deletions all fund $E$, after ruling out a strict improvement by a pair containing its private favorite. One of those deletions coexists with a funded pair for $T$, the funded pair for $D$, and bare $h$ for $S$. [Private-companion exchange](#lemma-three-funded-reverse-private-companion)

This proves the three-against-one case and finishes every strict profile with at least two distinct favorite goods.

### Passing to all the claimed ties

Unless all four favorite sets are the same singleton, one may select a favorite in each row so that at least two distinct goods are selected. Increase the selected prices by $1/n$ at their respective rows. Each resulting profile satisfies the strict theorem above. Some complete allocation occurs for infinitely many $n$ by finiteness. Every EFX inequality for that fixed allocation passes to the limit, for each particular physical deletion. The limiting prices may be zero.

The remaining domain consists exactly of profiles with a single physical good strictly preferred to every other good by every agent. The theorem above is also available on the boundary where one of these four strict comparisons becomes a tie.

<a name="part-6"></a>

## Part 6. The common-favorite domain and the two final cuts

<a name="lemma-lowering-the-common-favorite"></a>

### Lowering one favorite price settles the entire two-funded case

**Theorem (proved).** Suppose all four agents strictly favor the same good $h$. If the maximum number of agents simultaneously receiving at least their own global favorite price in a partial EFX allocation is at most two, then all nine goods have a complete EFX allocation. Combined with [nonunanimous and top-tied profiles](#lemma-nonunanimous-favorites) and [funded completion](#lemma-funded-kernel), any remaining profile must have a common strict favorite and maximum funded count **exactly three**.

Write $R=G\setminus\{h\}$, $f_i=v_i(h)$ and $m_i=\max_{r\in R}v_i(r)$. Choose any agent $i$. Change just its price of $h$ to $m_i$ and keep every residual price and every other row unchanged. The new profile has a tied favorite in row $i$, so the preceding nonunanimous theorem supplies a complete EFX allocation.

If $i$ owns $h$, restoring its higher original price preserves all comparisons. If $h$ is bare, deletions from its packet expose nothing, and restoring its original price again preserves all comparisons. In the other case $h$ has a distinct owner $d$ and at least one mate. Deleting any mate exposes $h$. Each of the two rows different from $i,d$ must therefore already receive at least its own **original** price of $h$.

Drop $d$ and its packet. The other three rows remain internally EFX on their residual packets, in their original valuations, because only the price of $h$ was altered. Both of the unchanged residual rows meet their original floors. The [exact count identity](#lemma-common-favorite-seed) gives a partial four-agent EFX allocation with at least three funded agents. This contradicts the assumed maximum.

There is no circular use of the two-funded theorem here. For the altered profile, the nonunanimous proof deals with its own low-count case directly by the [contested-triple theorem](#lemma-joint-pair-completion) and the external pair argument. Those proofs precede this lowering argument.

<a name="lemma-three-funded-reverse-unanimous"></a>

### The full unanimous reverse rejection with an old champion triple

**Proved for all price rankings in this orientation.** Let all four rows favor the same good $h$. Consider the original reverse pair-pair rejection with $S:\{a,s\}$, $D:\{h\}$, $T:X$, $E:Y=\{y,z\}$, and one free good $g$. The old $T$ packet $X$ is a triple; put $L=X\cup\{s\}$. The [second improving triple](#lemma-three-funded-reverse-triple-owner) and the [two fan thresholds](#lemma-reverse-pair-six-good-cut) give the following facts.

- The EFX source promotion $\{a,g\}$ strictly improves $T$, and $v_T(a)$ strictly exceeds every individual price on $L$.
- The highest regular atom at $S$ is $a$; it pays every pair of $L$ from $a$. Agent $D$ has regular favorite $g$. Choose $y$ as a highest $Y$ atom at $D$, so $J=\{g,y\}$ strictly exceeds its global favorite price. In row $D$, $a<y$, $z\le y$, $y+z<g$, and every pair of $L$ costs less than $g$. In particular $J$ pays every pair in $\{a,z\}\cup L$.
- Some triple of $L$ strictly exceeds $U_E=v_E(Y)$ at $E$. The old source $\{a,s\}$ is paid whole from $U_E$, and $s$ costs $E$ at most its cheaper $Y$ atom. Every pair in $L$ costs $E$ less than $U_E$.

Choose $x$ cheapest at $E$ in $L$. Set $P=L\setminus\{x\}$, so $v_E(P)>U_E$, and set $A=\{a,z,x\}$. The four packets $A,P,J,\{h\}$ partition all nine goods. Neither $v_E(X)\ge U_E$ nor any relation between $v_T(P)$ and $U_T$ is required.

### Retiring an active observer

First $E$ on $P$ pays all heads of $A$ unless there is already a four-funded EFX seed. In row $E$ the heads $a+x$ and $z+x$ cost at most $U_E$, since $x\le s$, $a+s\le U_E$, and $s\le\min(y,z)$. If the remaining $a+z$ exceeds $v_E(P)$, give the funded pair $\{a,z\}$ to $E$, the old funded $X$ to $T$, the funded $J$ to $D$ and $h$ to $S$. The pair owner pays every $X$ head from $U_E$, since these are pairs of $L$, and both fans also pay them. All other heads are atomic or zero.

If $f_T=v_T(h)\ge H_T(P)$, give $A$ to $S$, $J$ to $D$, $P$ to $E$ and $h$ to $T$. Agent $S$ receives its residual favorite $a$ and pays all $L$-pairs. Agent $D$ pays all pairs in $A,P$, and $E$ pays $A$ by the previous paragraph. Thus only $T$ could object, on a pair of $A$. Such a pair would fund $T$ strictly. Give it to $T$, $P$ to $E$, $J$ to $D$ and $h$ to $S$. Agent $T$ pays the heads of $P$ from $f_T$ by hypothesis. This is a four-funded EFX seed. If no one objects, the displayed allocation is complete.

We may therefore suppose $H_T(P)>f_T$, so $P$ funds both active rows $T,E$. If $f_E\ge H_E(P)$, interchange the two active recipients in the complete proposal, placing $E$ on $h$ and $T$ on $P$. A pair of $A$ unaffordable by $E$ at its favorite can be given to $E$, with $T$ on the funded $P$, $S$ on $h$ and $D$ on $J$; the receiving $E$ pays $P$ by the current hypothesis. A pair of $A$ unaffordable by $T$ on $P$ can be given to $T$ with $E$ on $P$, since $T$ values that pair above its entire $P$. Both exchanges give four-funded seeds. In their absence the complete proposal is EFX.

### A common funded pair on three goods

In the only remaining case both active rows have an actual two-good head of $P$ strictly above their global favorite. Let $B$ consist of the two $T$-highest atoms of $P$, settling any tie by physical labels. This pair funds $T$ strictly. If an $E$-funded pair of $P$ omits some $b\in B$, give that pair to $E$, give $\{a,b\}$ to $T$, $J$ to $D$ and $h$ to $S$. The new $T$ pair strictly exceeds $v_T(B)$, since $a$ is worth more at $T$ than any member of $L$. These four funded packets have only atomic foreign heads. Thus a surviving instance has the same pair $B$ funded at both $T$ and $E$.

Write $L\setminus B=\{c,k\}$. In row $D$, choose a highest-priced $d$ of $\{y,z,c,k\}$, preferring $y$ to $z$ in a tie. Put $J'=\{g,d\}$ and $W=\{a,y,z,c,k\}\setminus\{d\}$. The pair $J'$ is still strictly funded. It pays every triple of $W$ in row $D$.

- If $d\in Y$ then $d=y$ and $W=\{a,z,c,k\}$. Every triple contains one of the pairs $\{a,z\},\{c,k\}$. Both cost less than $g$ in this row: $a+z<y+z<g$, and $\{c,k\}\subset L$. The remaining atom costs at most $d$.
- If $d\in\{c,k\}$ then write $u$ for the other of these two. Now $W=\{a,y,z,u\}$. The head $a+y+z$ is paid because $y+z<g$ and $a<y\le d$. In any triple containing $u$, either accompanying atom costs at most $d$, and $u+d=c+k<g$. The entire triple therefore costs at most $g+d$.

In the absence of a four-funded seed, every pair of $W$ costs strictly less than the global favorite price in each of the rows $S,T,E$. If $S$ funds such a pair, give it the pair, give $D$ its $J'$, and give $B,h$ to the two active rows. If either active row funds such a pair, give it the pair, give the other active row $B$, $D$ its $J'$ and $S$ bare $h$. These are disjoint funded packets exposing only single atoms.

Give all of $W$ to $S$, $J'$ to $D$, $B$ to one active row and bare $h$ to the other. The $S$ receipt contains $a$, so it pays all regular atoms. Agent $D$ pays the triple heads of $W$ by construction. If an active row cannot pay an actual head $C\subset W$, then $C$ strictly exceeds its global favorite because its assigned receipt was funded. Give that row $C$, give the other active row $B$, give $D$ its $J'$ and give $S$ bare $h$. The other active row and $S$ pay the pair heads of $C$ from the preceding bound; $D$ can pay the triple $C$ itself. This yields a four-funded EFX seed. If no such objection exists, the preceding assignment gives complete EFX.

The shared old-triple proof gives an independent shorter construction under its additional support hypothesis.

Thus the original reverse pair-pair rejection with an old champion triple cannot obstruct the three-funded proof for a unanimous favorite profile. The argument covers the case where $E$ strictly prefers a triple containing $s$ to its own pair but values the old champion triple $X$ below that pair.

<a name="lemma-flexible-funded-pairs"></a>

### Reserving a funded pair and dividing the other six residual goods

Assume four agents have nonnegative additive values for nine physical goods and share a favorite $h$. Write $R=G\setminus\{h\}$ and $f_i=v_i(h)$. A residual packet funds row $i$ if its value is at least $f_i$. A sponsor of a pair is any row it funds. For a nonempty packet let $H_i(X)=\max_{g\in X}v_i(X\setminus\{g\})$. All deletions are physical, including deletion of a zero-priced good.

Assume there is no partial three-agent EFX allocation on $R$ funding all three of its owners. The results apply in particular to the case $M_3(R)=2$ of the [common-favorite residual count](#lemma-common-favorite-seed). Each time the proof produces three disjoint funded residual packets, it checks the heads as well.

### A fixed four-good complement

Let $P,Q$ be disjoint residual pairs. Suppose that after excluding any one row, the pairs can be assigned to two distinct sponsors. Then their complement $L=R\setminus(P\cup Q)$ costs strictly less than $f_i$ whole in every row $i$.

Indeed, if any subset of $L$ funded a row, take a smallest-cardinality such subset $D$ and a row $i$ it funds. If $D$ is nonempty, every deletion from $D$ costs at most the floor of every other row by minimality. If $D$ is empty it has no heads. Assign $D$ to $i$ and assign $P,Q$ to two different sponsors outside $i$. The three receipts cover all atomic heads and the heads of $D$. This contradicts the residual count assumption.

Consequently, if some row $r$ values $L$ at least as much as every atom of $P\cup Q$, assign $L$ to $r$, the two pairs to distinct sponsors outside $r$, and $h$ to the fourth row. All three other owners can pay even the whole of $L$. This gives a complete EFX allocation of shape $1,2,2,4$. The test at $r$ holds in particular if $L$ contains one of its residual favorites.

### Keeping one pair and recutting six goods

**Theorem.** Let $P_0,Q$ be disjoint residual pairs, with $P_0$ funded at $s$ and $Q$ funded at two distinct rows different from $s$. Suppose some row $r\ne s$ has a residual favorite $y\in R\setminus(P_0\cup Q)$. The full allocation can keep $h$ bare and $Q$ intact, with residual sizes $2,2,4$ or $2,3,3$.

The favorite hypothesis admits a direct weakening. Put $N=R\setminus Q$. Replace $P_0$ by the two highest-priced goods $P$ of $N\setminus\{y\}$ at $s$, resolving ties arbitrarily. For a good $y\in R\setminus(P_0\cup Q)$ the proof only needs

$$
v_r(y)\ \ge\ \max_{g\in P\cup Q} v_r(g).
$$

The value $p=v_s(P)$ is at least $v_s(P_0)\ge f_s$. Label the remaining four goods $L=N\setminus P=\{u,v,w,z\}$ in nonincreasing order of price at $s$. Good $y$ belongs to $L$. At most one good of $L$ can cost more than the cheaper atom of $P$ at $s$. In particular $w$ and $z$ each cost no more than either atom of $P$.

Two consequences of the residual count will be used.

1. Suppose $D$ is a funded packet at $s$, avoids $Q$, and all its deletion heads cost at most $f_i$ in each row $i\ne s$. Then any pair $E\subseteq N$ disjoint from $D$ is strictly below $f_i$ for every $i\ne s$. Otherwise give $E$ to such a row $i$, give $D$ to $s$, and give $Q$ to a sponsor outside $i,s$. All three owners pay every head. The hypothesis on the heads of $D$ always holds when $D$ is a pair.
2. Suppose a pair $D\subseteq N$ funds $s$, let $C=N\setminus D$, and assume $H_s(C)\le v_s(D)$. Then every deletion head of $C$ is strictly below its observer's floor in every row other than $s$. Otherwise take a smallest-cardinality subset $E$ of a violating physical head that funds any row outside $s$, and let $i\ne s$ be one it funds. Give $E$ to $i$, the funded pair $D$ to $s$, and $Q$ to a sponsor $j$ outside $i,s$. Row $s$ can pay the whole of $E$. Row $j$ can pay each physical deletion of $E$ by minimality, including the case of no deletions from an empty $E$. All remaining foreign heads are atomic. This is the forbidden partial allocation.

If $v_s(u)+v_s(v)+v_s(w)\le p$, use $P$ at $s$ and $L$ at $r$. Row $r$ pays the atoms of both pairs from $y$. Row $s$ pays $H_s(L)$, and consequence 2 gives the outside bounds for the quartet. Give $Q$ to a sponsor outside $r,s$ and $h$ to the remaining row.

Otherwise $T=\{u,v,w\}$ also funds $s$, since $v_s(T)>p$. Every pair in $T$ is strictly below each outside floor by consequence 1 with $D=P$. Thus consequence 1 also applies with $D=T$. Write $F=\{u,v\}$ and $b=v_s(F)$.

| Price at $s$ | The two sides of $N$ |
| --- | --- |
| $b\le p+v_s(z)$ | $P\cup\{z\}$ and $T$ |
| $p+v_s(z)< b\le p+v_s(w)$ | $P\cup\{w\}$ and $F\cup\{z\}$ |
| $b>p+v_s(w)$ | $P\cup\{w,z\}$ and $F$ |

In the first line, the largest heads at $s$ are $p$ and $b$. The corresponding other sides cost $v_s(T)>p$ and $p+v_s(z)\ge b$. Each pair head lies on a side disjoint from $P$ or from $T$. Consequence 1 bounds it at every outside observer.

In the second line, $F$ itself funds $s$. The largest heads at $s$ are $p$ and $b$. They are paid by $b+v_s(z)$ and $p+v_s(w)$ respectively. Each pair head is disjoint from one of the funded pairs $P,F$, so consequence 1 bounds it at every outside observer.

In the last line, $F$ funds $s$ and pays the largest head $p+v_s(w)$ of the quartet. The quartet funds $s$ and therefore pays both atoms of $F$. Consequence 2 with $D=F$ gives the outside bounds for every quartet head.

In all three lines, both sides fund $s$ and either one pays all of the other side's heads at $s$. Row $r$ chooses its preferred whole side. It gets at least $v_r(y)$ and thus pays the atoms of $Q$. Give the remaining side to $s$, give $Q$ to a sponsor outside $r,s$, and give $h$ to the last row. The two observers holding $Q,h$ meet their floors and pay the heads just bounded. This proves the theorem, including ties and zero prices.

**Nearly shared residual favorite.** Suppose $P_0,Q$ have at least three distinct sponsors in their union and each pair has a sponsor. Orient the names so that $P_0$ funds some $s$ and $Q$ has two sponsors outside $s$. Such an orientation always exists. A pair with three sponsors works as $Q$. Otherwise both sponsor sets have at most two members, one has size two, and the union condition supplies a sponsor of the other pair outside those two. If a residual favorite $y$ common to at least two rows lies outside both pairs, one of those rows differs from $s$ and can act as $r$. In particular the theorem applies when three rows share a residual favorite outside the pairs. This also covers the case where just one row sponsors $P_0$.

<a name="lemma-unanimous-favorite-and-four-pair-atoms"></a>

### Which root and light pairs the two observers can afford

### Finding the second favorite

Use the notation of the [rejected-triple proof](#lemma-three-funded-rejected-triple-promotion). The source promotion at $T$ is $K=\{u,v,g\}$ and the other triple is $L=\{s,p,q\}$. Agent $T$ initially held $p+q$ and strictly prefers $K$. The protected pair is $Y=\{y,z\}$, where $y$ is dearer in row $E$. Write addition of physical labels for union. The old receipts are $U_i$, the global floors $f_i=v_i(h)$. Both $K$ and $L$ are strictly cheaper than the dearer $Y$-atom in each of rows $S,D,E$. Agent $D$ strictly prefers $A=g+p$ to $h$. Agent $E$ strictly prefers $B=u+q$ to $Y$, which was already worth at least $U_E\ge f_E$. Choose $u$ as the more valuable of the two source atoms $u,v$ in row $E$, with either label permitted on a tie. The objection still holds.

In row $E$, both $u,q$ are strictly cheaper than $y$. Thus $u+q>y+z$ in that row implies that both $u,q$ are strictly dearer than $z$. In particular $y+u$ and $y+q$ each strictly improve $E$ over $U_E$. If either fan $S,D$ weakly prefers $z$ to $y$, give it bare $z$, its peer bare $h$, give $T$ its old funded pair $p+q$ and give $E$ the improving pair $y+u$. The fan with $z$ then holds a most valuable good outside $h$ and pays every exposed atom. This contradicts the three-funded maximum or gives a four-funded seed. Hence $y$ is the unique second favorite at all three rows, including when other ordinary goods tie. Each of those rows now values $K,L$ whole strictly below $y$.

Rows $D,E$ fund the disjoint pairs $A,B$, respectively. At $D$ either atom of $A$ can be replaced by $y$ while keeping the pair funded, since $y$ is dearer than either atom. Similarly $E$ funds either atom of $B$ together with $y$. In fact $D$ pays the whole of $B+v+s$ from $y$, and $E$ pays the whole of $A+v+s+z$ from $y$. For the first inequality subtract $v_D(A)>f_D>v_D(y)$ from $v_D(K)+v_D(L)<2v_D(y)$. For the second subtract $v_E(B)>v_E(y)+v_E(z)$ from the corresponding inequality at $E$.

### Which ordinary pairs can still fund $S$ or $T$

If $S$ or $T$ funds either $A$ or $B$, the two pairs have at least three distinct sponsors in their union. They both avoid the common residual favorite $y$ of the other three rows. The [six-good recut for two funded pairs](#lemma-flexible-funded-pairs) then gives complete EFX. Thus in a surviving instance $A$ and $B$ each have just their designated sponsor.

Suppose a pair $P$ outside $h,y$ funds $S$ or $T$. If it avoids $A$ and meets $B$ in one atom, give $P$ to its sponsor, $A$ to $D$, and $y$ plus the untouched atom of $B$ to $E$. Give $h$ to the other member of $\{S,T\}$. These four funded packets have only atomic or empty heads. If $P$ misses both pairs, give $A,B$ unchanged to their sponsors. The symmetric exchange applies if $P$ misses $B$ and meets $A$ in one atom. Taking an entire designated pair was settled by the recut. Consequently the only possibilities are one atom from $A$ and one from $B$. Every pair outside $h,y$ containing $z,v$ or $s$ is strictly below the floors of both $S,T$.

At $S$ the two crossing pairs $g+u$ and $p+q$ also lie below $y$, since they belong to $K,L$ respectively. At most one of the other two crossing pairs can fund $S$, since the sum of all four atoms at $S$ costs less than $2v_S(y)$. At $T$ the pair $p+q$ is funded, and $g+u$ cannot be funded. Replacing $g$ with $q$, weakly dearer at the original pair owner $T$, would give the pair $B$, which has only its designated sponsor. In particular all three goods $z,v,s$ are strictly cheaper than either $p$ or $q$ at $T$, by comparing their pair with each of $p,q$ against the funded $p+q$.

<a name="lemma-common-first-and-second-favorites"></a>

### A remaining profile must have the same strict first and second goods at all four agents

**Theorem (proved).** A complete four-agent EFX allocation on nine goods exists unless there are two distinct physical goods $h,y$ such that every row ranks $h$ strictly first and $y$ strictly second. All valuations are nonnegative and additive. In particular a tie at the second price in just one row suffices when the first good is common and strict.

By the [favorite theorem](#lemma-nonunanimous-favorites) and [one-row lowering](#lemma-lowering-the-common-favorite), it suffices to consider a common strict favorite $h$ and maximum funded count three. In the remaining $1,2,2,3$ maximum, $S$ is unpaid, $D$ owns bare $h$, $T$ is the champion of the original source promotion $K$, and the fourth agent is $E$. The [reverse exchange](#lemma-three-funded-reverse-unanimous) and [other original arities](#lemma-last-unfinished-shape) leave a forward rejection against a protected pair $Y$. It has $v_E(Y)\ge U_E\ge f_E$, where $U_E$ is the old receipt and $f_i=v_i(h)$. Both $S,D$ strictly prefer their dearer $Y$ atom to all of $K$ in their own rows.

### The second favorite in the pair-promotion case

Use the [two-pair reduction in both rankings](#lemma-three-funded-two-pair-all-ranks). Write $K=a+g$, with $g$ free, $X=\{p,q,r\}$ for the old triple of $T$, and $L=X\cup\{s\}$ where $s$ is the other old source atom. The nine goods are $h$, $Y$, $K$ and $L$, disjointly. Good labels joined by $+$ denote union. For either fan $i=S,D$ put $b_i=H_i(Y)$, its higher $Y$-atom price. Every triple of $L$ costs strictly less than $b_i$ at both fans, and at most $U_E$ at $E$. Thus $b_i$ pays every non-$h$ atom at both fans. A head of the quartet $L$ is always one of the stated triples.

For any $\ell\in L$, we have $v_E(\ell)<H_E(Y)$. Otherwise offer one fan its favorite atom among $Y\cup\{\ell\}$, give the remaining two to $E$, the strict promotion $K$ to $T$ and bare $h$ to the peer fan. The chooser receives at least $b_i$, and pays all exposed atoms. The pair at $E$ is at least as valuable as $Y$ because $\ell$ can replace either atom in that row. These are improving funded receipts at $T$ and weakly improving ones at $E$. This proves the strict bound.

Write $Y=y+z$ where $y$ is a highest-priced atom of $Y$ at $E$, breaking any tie. At the sole remaining objection $E$ strictly prefers some $a+x$, $x\in X$, to $Y$. Therefore $v_E(a+y)>v_E(a+x)>v_E(Y)$. Give $a+y$ to $E$, the whole $L$ to $T$, $g+z$ to one fan and $h$ to its peer. This is complete whenever the chosen fan values $g+z$ at least at $b_i$. Both fans then pay every quartet head and every exposed atom. Agent $E$ pays all quartet heads from its increased receipt, and $T$ retains its original funded $X$. Consequently each fan must price $g+z$ strictly below $b_i$. Both fans strictly prefer $y$ to $z$, and $y$ is their unique residual favorite as all atoms outside $Y$ were strictly cheaper. A tie at $E$ between $y,z$ would allow the same argument with the opposite choice, an impossibility.

If $v_E(a)\ge v_E(y)$, give $a+z$ to $E$, $g+y$ to a fan, the quartet $L$ to $T$ and $h$ to the peer. The receipt at $E$ is at least $v_E(Y)$, and the fan has its residual maximum. The same head bounds prove completeness. If $v_E(g)\ge v_E(y)$, use $g+z$ at $E$ and $a+y$ at the fan. All other residual atoms belong to $L$ or are $z$ and were already bounded. Thus $S,D,E$ all have the **same unique** second favorite $y$ in any remaining pair-promotion case.

For a triple promotion, precisely the same uniqueness at these three rows was proved independently from the two cheaply priced triples and the strict objection. [Second favorite for a triple promotion](#lemma-unanimous-favorite-and-four-pair-atoms)

### Choosing the surplus priority before choosing a source

Choose a fixed order of the four agent labels before maximizing. After the number funded, maximize the four truncated surpluses $\max(0,U_i/f_i-1)$ lexicographically in that order, then the four receipts in a fixed order, then the number of assigned goods. In the domain under consideration $f_i>0$. The [small-shape repairs](#lemma-incomplete-shapes) are strict Pareto improvements or cardinality gains, apart from the four-funded case already settled. In a three-funded incomplete maximum there cannot be two singletons: the sole unpaid row would have to strictly envy each singleton because an unenvied singleton can take the free good, so it cannot itself own one. Each funded singleton would then have to hold the same strict favorite $h$. The earlier one-singleton transfers preserve both funded nonsingletons' receipts with a strict increase at one, or give a complete allocation or four-funded seed. The old surpluses at $S,D$ are zero. These arguments therefore apply with any fixed order of the truncated surpluses.

In the sole remaining objection, in either promotion arity, there are two disjoint pairs $J,B$ outside $h,Y$. They satisfy $v_D(J)>f_D$ and $v_E(B)>v_E(Y)\ge U_E$. The four assignments
$$
S:Y,\qquad D:J,\qquad E:B,\qquad T:\{h\}
$$
are partial EFX. Both fans pay all exposed atoms, the $Y$-holder from its residual favorite $y$, and the other rows are funded. The old zero surplus at $S$ cannot fall, $D$ and $E$ both strictly increase their surpluses, and only the old champion $T$ can lose surplus. Hence the exchange advances the specified maximum if **either $D$ or $E$ precedes $T$** in the order. [Pair-promotion exchange](#lemma-three-funded-two-pair-all-ranks) · [Triple-promotion exchange](#lemma-three-funded-rejected-triple-promotion)

If there is no good that is the unique second favorite of at least three rows, the established three-row restriction already excludes both cases; use any order. Otherwise that good $y$ is unique as a majority choice. When the fourth row does not also have $y$ as its unique second favorite, put the three rows uniquely favoring $y$ outside $h$ first in the order. Only the fourth row could be the surviving $T$. Both $D$ and $E$ would then precede $T$, contradicting the exchange. This proves the theorem. It includes exact ties below first place directly. The next two final cuts handle the common strict first-and-second profile.

<a name="lemma-sole-objector-pair-padding"></a>

### Padding the two crossed pairs in the sole-objector case

Use the [three common second favorites and crossed pairs](#lemma-unanimous-favorite-and-four-pair-atoms) in the unanimous-favorite branch. Let the common favorite be $h$. In each of the rows $S,D,E$, let $y$ be a residual favorite, and assume that both triples

$$
K=\{u,v,g\},\qquad L=\{s,p,q\}
$$

cost strictly less than $y$ in that row. The remaining goods are $h,y,z$. Row $D$ values $A=\{g,p\}$ above its floor $f_D=v_D(h)$, and row $E$ values $B=\{u,q\}$ above $v_E(\{y,z\})\ge f_E$. Write $Z=\{v,s,z\}$. The same argument works if the sponsors select different disjoint pairs crossing $K,L$ and preserving these two strict receipt bounds.

**Proposition.** Let $k$ be an atom of $Z$ of greatest $S$-value. The instance has complete EFX if

$$
\max\{v_S(A),v_S(B)\}\ \le\ v_S(y)+v_S(k).
$$

Only the case without a four-funded seed needs consideration. If $S$ or $T$ sponsors either $A$ or $B$, the two pairs have at least three sponsors in their union. The [six-good recut](#lemma-flexible-funded-pairs) then gives complete EFX, since $y$ belongs to neither pair and is a residual favorite of three rows. Thus both designated pairs cost strictly less than $f_T$ at $T$.

For any $\ell\in Z$ and any $a\in A$, the pair $\{a,\ell\}$ also costs less than $f_T$. If it funded $T$, give it to $T$, give $B$ to $E$, give $D$ the pair made from $y$ and the other atom of $A$, and give $h$ to $S$. The replacement at $D$ is funded because its added good $y$ was a residual favorite. Every foreign head is atomic or empty. The same argument interchanging $A,D$ with $B,E$ bounds all pairs with one atom in $B$ and one in $Z$.

Give $h$ to $T$ and $\{y,k\}$ to $S$. Use the two remaining goods of $Z$ to enlarge each of $A$ at $D$ and $B$ at $E$ by one good. If $z$ is among these two goods, give it to $D$. All pair heads of the new triples are covered by $T$ from the bounds above. Row $S$ can pay each whole designated pair by the hypothesis. It pays every mixed head because its atom from the designated pair costs at most $v_S(y)$ and its added atom costs at most $v_S(k)$.

In row $D$,

$$
v_D(B\cup\{v,s\})=v_D(K)+v_D(L)-v_D(A)<v_D(y).
$$

Its rival triple is contained in this set. In row $E$,

$$
v_E(A\cup\{v,s,z\})=v_E(K)+v_E(L)+v_E(z)-v_E(B)<v_E(y).
$$

The other triple is contained in this set. The two funded pair owners can also pay the atoms of $S$'s pair. This proves the complete allocation of shape $1,2,3,3$.

<a name="lemma-three-funded-forward-triple-complete"></a>

### Completing the original forward rejection of a triple against a pair

**Theorem (hand proof).** In the unanimous strict-favorite case, the sole remaining objection to a three-good source promotion gives a complete EFX allocation. The proof needs a common second favorite only at the three rows $S,D,E$ supplied by the [second-favorite reduction](#lemma-unanimous-favorite-and-four-pair-atoms).

Use the original physical labels. The common favorite is $h$. The two triples $K=\{u,v,g\}$ and $L=\{s,p,q\}$ each cost strictly less than the second favorite $y$ at $S,D,E$. The remaining two goods outside $\{h\}\cup K\cup L$ are $Y=\{y,z\}$. The funded champion $T$ originally owned $p+q$ and strictly prefers $K$. Agent $D$ funds $A=g+p$ strictly above $f_D=v_D(h)$, and $E$ strictly prefers $B=u+q$ to $Y$, a packet worth at least its original funded receipt. At $E$ the good $u$ is at least as valuable as $v$. Put $Z=\{v,s,z\}$ and $f_i=v_i(h)$. Good-label sums denote disjoint union.

Use [funded completion](#lemma-funded-kernel) whenever four rows are funded at once in partial EFX. In its absence the [funded-pair and six-good arguments](#lemma-unanimous-favorite-and-four-pair-atoms) show that $S,T$ both price $A,B$ below their global favorite floors, and price each pair consisting of a root atom in $A\cup B$ and a light atom in $Z$ below those floors. Every pair of light atoms also falls below those floors by the same bound. At $T$, every pair $y+b$ for $b\in Z$ costs strictly less than $f_T$: otherwise keep that pair at $T$, $A$ at $D$, $B$ at $E$ and bare $h$ at $S$, giving four funded receipts and only atomic heads.

Two whole-bundle inequalities follow by subtracting the funded pair from $v_i(K)+v_i(L)<2v_i(y)$:
$$
v_D(B+v+s)<v_D(y),\qquad v_E(A+v+s+z)<v_E(y).
$$

### One additional pair that the funded agent pays

We also have $v_E(y+s)<v_E(B)$ in a surviving instance. Otherwise give $S$ bare $h$, $E$ the pair $y+s$, $D$ the triple $A+z$ and $T$ the triple $B+v$. All four are funded. At $T$, $q$ costs at least $g$ by the original pair's free-good comparison, so $B+v$ is at least as valuable as $K$. Both $g$ and $z$ cost at most either $p$ or $q$ at $T$, the latter by the funded-pair restriction. Thus $T$ pays all heads of $A+z$ from its old $p+q$. At $D$, $B+v$ costs less than $y$ whole. At $E$, $A+z$ costs less than $y$ whole; the largest possible heads of $B+v$ are $B$, $u+v$ and $q+v$. These are paid respectively by the hypothesis, the bound on $K$, and $v_E(v)\le v_E(u)$. Agent $S$ pays both triples' heads by the root and light pair bounds. This four-funded allocation is the claimed exit. Extended pair replacements

### The three exhaustive assignments

Put $b=\max_{\ell\in Z}v_S(\ell)$. If $S$ can pay both $A,B$ from $v_S(y)+b$, apply the [padding lemma](#lemma-sole-objector-pair-padding). Explicitly, give $T$ bare $h$ and $S$ the pair of $y$ and its highest light atom. Append a different remaining light to each of $A$ at $D$ and $B$ at $E$, assigning $z$ to $D$ if it is available. At $D$ the foreign triple lies within $B+v+s$, and at $E$ it lies within $A+v+s+z$. Row $S$ pays each full root and every mixed head, since no root atom costs more than $y$ and its own light is greatest. Row $T$ pays all new pair heads from $h$.

If that test fails, at most one of $A,B$ costs $S$ more than $v_S(y)+b$, since $v_S(A)+v_S(B)\le v_S(K)+v_S(L)<2v_S(y)$.

**If $A$ exceeds the test at $S$, allocate**
$$
T:\{h\},\qquad S:A,\qquad D:\{y,z,s\},\qquad E:B+\{v\}.
$$
At $S$, the whole opposite root and all three lights cost less than $y$, since
$$
v_S(B+v+s+z)=v_S(K)+v_S(L)+v_S(z)-v_S(A)<v_S(y).
$$
It also pays every pair of $y+z+s$ from $A$, since those heads cost at most $v_S(y)+b$. At $D$, the foreign $B+v$ costs less than $y$ whole. At $E$ both $y+z$ and $y+s$ cost less than $B$ by the two strict inequalities above, and $z+s$ costs at most $y+s$. At $T$, the heads of $B+v$ are the root $B$ or root-light pairs. The heads of $y+z+s$ are a $y$-light pair or a light-light pair. All are paid from $h$ as proved above. Every exposed atom of $A$ costs at most its observer's residual maximum and each observer receives at least that price.

**If $B$ exceeds the test at $S$,** choose $\ell\in Z$ greatest at $D$, with either physical choice on a tie. Allocate
$$
T:\{h\},\qquad S:B,\qquad D:A+\{\ell\},\qquad E:\{y\}\cup(Z\setminus\{\ell\}).
$$
At $S$, the whole $A+v+s+z$ now costs less than $y$ by the preceding subtraction with $A,B$ exchanged. Its receipt $B$ also pays every head of the $y$-triple by the failed test. At $E$ the opposing $A+\ell$ costs less than $y$ whole. At $D$, $A$ is worth more than $y$ and $\ell$ is its highest-priced light; hence $A+\ell$ pays every pair head of the $y$-triple. Every other exposed atom is paid from the respective residual maxima. At $T$ all heads are one of the bounded root, root-light, $y$-light or light-light pairs. This allocation too uses all nine goods.

The three alternatives exhaust the actual prices. Every bound pays all heads produced by deleting a physical atom, even if its price is zero.

<a name="lemma-three-funded-forward-pair-unanimous"></a>

### Completion of the original two-pair rejection with unanimous first and second favorites

**Proved for both rankings of the old champion's triple.** Let $h$ and $y$ be the common unique first and second favorites of all four agents. Use the original three-funded $1,2,2,3$ forward two-pair rejection. The funded champion $T$ initially owns a triple $X$, the paid row $D$ owns bare $h$, and the pair $Y=\{y,z\}$ belongs to the other old nonsingleton outside the source. The original source $Q\in\{S,E\}$ owns $\{a,s\}$, and $K=\{a,g\}$ strictly improves $T$, with $g$ free. The packet $Y$ pays at least $U_E$ at $E$. Let $L=X\cup\{s\}$. The [all-rank reduction](#lemma-three-funded-two-pair-all-ranks) gives the following properties. Every residual atom outside the protected pair costs $S$ less than its higher atom, by the bounds on $K$ and the triples of $L$. Thus the common physical second favorite $y$ is in this pair. See also the [common-runner-up derivation](#lemma-common-first-and-second-favorites).

- Each fan $S,D$ prices $K$ and every triple of $L$ strictly below its own $y$. At $E$ every such triple costs at most $U_E$.
- There is a funded pair $\{g,w\}$ at $D$ with $w\in X$ and $v_D(\{g,w\})>v_D(h)$. Choose $w$ of greatest $D$-price in $X$; this preserves the strict inequality. Write $J=\{g,w\}$.
- For every such qualifying pair, $T$ prices $a$ strictly above $w$ and prices $g$ strictly above either member of $X\setminus\{w\}$. Give $T$ the triple consisting of $a$ and those two goods, $D$ its $J$, $S$ bare $h$ and $E$ its $Y$. All receipts are funded. A fan objection would already yield four funds on disjoint pairs and $h$ because $T$ favors $h$. Therefore $E$ must object to a pair $H=\{a,x\}$ with $x\in X\setminus\{w\}$, with $v_E(H)>v_E(Y)\ge U_E$. Call the last good of $X$ by $k$. The separate-atom swap gives $v_E(x)<v_E(y)$.

In this notation the two triples $H\cup\{k\}$ and $J\cup\{k\}$ both strictly improve $T$ over its original $X=\{w,x,k\}$. They replace $w$ by $a$ and $x$ by $g$, respectively. We use the [four-funded completion theorem](#lemma-funded-kernel) whenever all four receipts can be funded simultaneously in partial EFX.

The replacement of the original witness by a $D$-highest $w$ is valid even if this is the cheapest old atom at $T$. Here is the rank argument without assuming its position. Because $J_D>f_D>v_D(K)$, row $D$ prices $w$ above $a$. Consequently every pair in $V=\{a,s\}\cup(X\setminus\{w\})$ is paid by $D$ even from $y$: one containing $a$ is cheaper than its replacement using $w$, a pair in $L$. No pair in $V$ can even fund $T$, since assigning it to $T$, $J$ to $D$, $Y$ to $E$ and $h$ to $S$ would fund four on atomic heads. In particular $v_T(a)+v_T(u)<f_T\le U_T$ for **each** $u\in X\setminus\{w\}$, and $v_T(a)+v_T(g)>U_T$ gives $v_T(g)>v_T(u)$ for both of them.

Also $v_T(J)<U_T$. To check this from the established [four-good-complement proposition](#lemma-three-funded-four-good-complement), suppose instead $v_T(J)\ge U_T$. There is a triple $B\subset V$ strictly above $U_T$ at $T$. For equality, the strict promotion $a+g>U_T=w+g$ gives $a>w$, so replacing $w$ by $a$ in $X$ works. For strict inequality, either some triple in $V$ costs more than $J$ or $J$ is a strictly improving pair paying the heads of its four-good complement $V$. The latter case is resolved by that proposition, since $V$ contains the whole old source $\{a,s\}$: this meets the fan quota if $Q=S$ and the funded old receipt if $Q=E$. Give $D$ the pair $J$, $T$ the strict $B$, $S$ bare $h$ and $E$ the pair $Y$. Agent $D$ pays every $B$-head by the replacement just checked. The state is a four-funded seed unless $S$ or $E$ objects to a pair of $B$. For a fan objection, give the objector its funded pair, $T$ the funded $J$, $E$ its funded $Y$, and the other fan $h$. For an $E$ objection, give $E$ its pair, strictly above $v_E(Y)\ge U_E$, give $T$ the weakly improving $J$, and the fans $h,Y$. The fan at $Y$ pays every exposed regular atom. This latter construction is an improvement at the original maximum or funds all four. Thus $g+w<U_T<a+g$ at $T$, proving $a>w$ without a rank restriction. In particular the argument uses the original two highest $T$ atoms only to **find** a first funded $J$, never to restrict the $D$-highest replacement.

### Prices of the two funded pairs

Row $S$ pays $J$ from $Y$ and from $h$. Row $E$ pays each of $\{g,v\}$ for $v\in X\cup\{s\}$ from its old receipt $U_E$. To check these comparisons, the old $Y$ owner prices $g$ at most at its cheaper $Y$ atom by the free-good replacement test for a pair owner. Every $L$ atom costs at most $y$. For the old source $Q$ one has $v_Q(g)\le\min(v_Q(a),v_Q(s))$. If $v\in X$, the mixed pair costs at most the two $L$ goods $s,v$, paid in particular by the corresponding old bound on any containing $L$ triple. For $v=s$ at the source $E$, $g+s\le a+s=U_E$. In the case $S$ owns $Y$, the comparison at $h$ also holds since $Y$ is its old underfunded packet.

At $D$ one has $v_D(w)>v_D(a)$ because $v_D(J)>f_D\ge v_D(y)>v_D(K)$. Consequently every pair from $\{a,x,s,k\}$ costs less than $v_D(y)$, by replacing $a$ by $w$ when needed and using the $L$-pair bounds. In fact $v_D(J)>v_D(Y)$. Otherwise give $D$ the pair $Y$, $S$ bare $h$, $E$ the strictly improving $H$, and $T$ its strictly improving $J\cup\{k\}$. Agent $D$ pays this triple: $g+w$ and $g+k$ are paid from $Y$ using the choice of $w$, and $w+k$ is an $L$ pair. Agent $S$ pays $g+w,g+k$ from its old bounds as above, and pays $w+k$ from its favorite. Agent $E$ pays all the heads from $U_E$. This yields progress or four funds.

If $T$ funds the pair $J$, the [six-good recut for disjoint funded pairs](#lemma-flexible-funded-pairs) already gives complete EFX. Indeed $J$ has the two sponsors $D,T$, $H$ has sponsor $E$, and $S$ has its residual favorite $y$ outside both pairs. Thus we can assume $v_T(J)<f_T$. Also $v_T(H)<f_T$, since otherwise $T$ could take $H$, $D$ its disjoint $J$, $E$ the disjoint funded $Y$, and $S$ bare $h$.

### Four small packets

For $j\in\{a,g,w,x\}$ write $C_j=\{j,s,k,z\}$. We show that **each of $S,T$ prices each of the four packets $C_j$ strictly below its own $y$** in the absence of an exit.

We use the following four-good argument. Suppose disjoint regular pairs $A,B$ are funded respectively at $i$ and at two different rows outside $i$. Let $C$ be their four-good complement in the eight regular goods, and suppose $i$ pays each head of $C$ from $A$. In the absence of a four-funded seed, each other row pays every head of $C$ from its favorite $h$. Otherwise choose a smallest-cardinality subset of the offending head that funds any row outside $i$. Give this subset to a qualifying row, $A$ to $i$, $B$ to a sponsor outside those two, and $h$ to the fourth row. Its physical deletion heads are affordable at the two other observers by minimality, including the empty heads; $i$ can pay the whole subset. All other nonzero heads are atomic. Thus if any row outside $i$ values the entire $C$ at least at $y$, give $C$ to that row, $A$ to $i$, $B$ to another sponsor, and $h$ to the remaining row. The $C$ owner pays all exposed atoms from the residual maximum $y$, and the other three pay all its heads. This is complete EFX. Hence $v_j(C)<v_j(y)$ is necessary for each $j\ne i$.

The pair $\{a,y\}$ funds both $T$ and $E$: it replaces $g$ in $T$'s strict $K$, or $x$ in $E$'s strict $H$, by a residual favorite. Keep $A=J$ at $D$ and take $B=\{a,y\}$. The complement is $C_x$. Row $D$ pays its pure $L$-triple head from $y$, and the heads containing $z$ cost less than $y+z= v_D(Y)<v_D(J)$ from the $L$-pair bounds. Hence $C_x$ costs less than $y$ at $S,T,E$.

The pair $\{g,y\}$ funds both $T$ and $D$, by replacing one atom in their respective funded pairs. Keep $A=H$ at $E$ and use this double-sponsored pair for $B$. The complement is $C_w$. Since $a+x>y+z$ and $a<y$ in row $E$, we have $x>z$ there. Every head of $C_w$ costs at most $U_E$: if it uses $z$, replace $z$ by $x$ to obtain an $L$ triple; otherwise it already is such a triple. Thus $C_w$ costs less than $y$ at $S,T,D$.

At $T$ these two strict bounds imply $y>x+k$ and $y>w+k$ in that row. Consequently $\{y,w\}$ and $\{y,x\}$ both strictly improve $T$ over its old $\{w,x,k\}$. The former also funds $D$, and the latter also funds $E$, by their respective funded $J,H$ and the common residual favorite. Keep $D$ on $J$ and use double-sponsored $\{y,x\}$. Its complement $C_a$ costs $D$ even less than $C_w$ since $a<w$ at $D$. Thus $C_a$ costs less than $y$ at all other rows, including $S,T$.

Finally keep $E$ on $H$ and use double-sponsored $\{y,w\}$. At $E$, $g<x$: if $E$ owns $Y$, then $g\le z<x$; if $E$ owns the old source, then $a+g\le a+s=U_E<a+x$. Thus the complement $C_g$ costs $E$ less than $C_x$, which already costs less than $y$. This gives the asserted bounds on $C_g$ at $S,T$. All four applications use physical goods disjoint from the two base pairs in their respective cuts.

### Completing the allocation

For any $j\in\{a,g,w,x\}$ and $b\in\{s,k,z\}$, the mixed pair $\{j,b\}$ costs each of $S,T$ less than its $y$, by containment in $C_j$. Row $T$ on bare $h$ also pays the whole pairs $J,H$ by the earlier argument. Similarly, any pair in $\{y,z,s,k\}$ costs strictly less than $f_T$: a funded such pair at $T$, together with $J$ at $D$, $H$ at $E$ and $h$ at $S$, would be a four-funded EFX seed.

If $S$ pays $H$ from $Y$, give $T$ bare $h$, $S$ the pair $Y$, $D$ the triple $J\cup\{s\}$ and $E$ the triple $H\cup\{k\}$. Agent $S$ pays both base pairs $J,H$ from $Y$ and all mixed heads from $y$. Agent $T$ pays every pair head of the two triples. Agent $D$ pays $H\cup\{k\}$'s pair heads by the bounds on $\{a,x,s,k\}$. Agent $E$ pays the heads of $J\cup\{s\}$ from $U_E$ as established above. The other comparisons expose only atoms affordable to the respective owners. This is complete.

It remains that $v_S(H)>v_S(Y)$. Among $s,k$ choose a cheaper one $f$ at $D$, and call the other $\ell$. In particular $v_D(f)\le v_D(\ell)$.

- If $v_E(H)\ge v_E(y)+v_E(f)$, use
  $$T:\{h\},\qquad D:J\cup\{\ell\},\qquad E:H,\qquad S:Y\cup\{f\}.$$
  Row $D$ pays the three heads of $Y\cup\{f\}$ because $J$ exceeds $Y$ in its row, $y\ge z$, and $f\le\ell$. Row $E$ pays the same three heads since its $H$ exceeds its $Y$ and pays $y+f$ by the case test. It pays $J\cup\{\ell\}$'s heads from $U_E$. Row $S$ pays $J$ from $Y$ and the two mixed heads from $y$. Bare $h$ at $T$ covers $J$, its mixed heads, and all pairs inside $Y\cup\{f\}$ by the disjoint-pairs argument. The only other foreign heads are single atoms.
- If $v_E(y)+v_E(f)>v_E(H)$, use
  $$T:\{h\},\qquad D:J\cup\{\ell\},\qquad E:\{y,f\},\qquad S:H\cup\{z\}.$$
  The new $E$ pair pays $H$ by hypothesis and pays $a+z,x+z$ since each costs at most $Y$ and its receipt exceeds $H>Y$. Its receipt also pays all the heads of $J\cup\{\ell\}$ from $U_E$. At $S$ the new packet exceeds its old value of $Y$, so it pays $J$, both mixed heads, and the two atoms at $E$. Row $D$ pays $H$ from its $L$ bounds after replacing $a$ by $w$, and pays both mixed heads $a+z,x+z$ since each costs at most $Y<J$ at $D$. It pays the atoms of $\{y,f\}$ from its funded receipt. Agent $T$ pays both base pairs and all mixed heads of the two triples as above.

Each allocation uses all nine goods. This proves completion in the original forward two-pair rejection when all four agents have the same unique first and second favorites. Physical ties among the seven other prices and zero-valued goods are allowed.
