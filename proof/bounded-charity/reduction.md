# Reduction to nine configurations

This is the analytical reduction of the repository's bounded-charity route, reproduced through its terminal count. Its updates are due to Bhaskar Ray Chaudhury, Tellikepalli Kavitha, Kurt Mehlhorn and Alkmini Sgouritsa. The companion three-agent proof is copied from that same route and credits Bhaskar Ray Chaudhury, Jugal Garg and Kurt Mehlhorn. Original reduction · [Three-agent proof](three-agent-lemma.md)

The target statement is that four agents with finite nonnegative additive valuations on at most nine labelled goods have a complete allocation satisfying

$$
v_i(Y_i)\ge v_i(Y_j\setminus\{h\})\qquad(i\ne j,\ h\in Y_j).
$$

The terminal count below is a reduction of that statement. All nine terminal obligations are now discharged by the hand arguments indexed in the [case ledger](README.md) and assembled in [Theorem 30](proof.md#7-the-complete-theorem).

## 1. Reductions

**Zeros and fewer goods.** Fix nine labelled goods. For a fixed complete allocation every required inequality is a closed linear inequality in the 36 singleton values. The set of profiles admitting such an allocation is a union of $4^9$ closed sets, hence closed. Adding $1/k$ to every entry approximates any nonnegative profile by strictly positive ones. It therefore suffices to treat strictly positive profiles on nine goods. After extending the result to nonnegative profiles, pad an instance of smaller size with universally zero-valued goods. Delete the dummies from a complete allocation. For each original target good, the observer's own value and the value after deleting that good are unchanged. This also covers the empty instance.

For arguments that use a unique favourite one may further restrict to profiles with all singleton values distinct within each row. The equalities between two labelled goods in one row form finitely many proper hyperplanes. Their complement is dense in the positive orthant, and the same closedness argument transfers a complete theorem on these profiles to ones with ties. It preserves the inequalities for each individual deletion, including deletion of a zero-valued good.

**A dominant good.** If $2v_i(g)\ge v_i(M)$, give agent $i$ the singleton $\{g\}$. Allocate the other eight goods among the other three agents by the complete three-agent theorem. Those agents can delete $g$ from the singleton, and $i$ values every residual deletion at most $v_i(M\setminus\{g\})\le v_i(g)$. The four-agent allocation is complete and $\mathrm{EFX}_0$. The three-agent input is proved separately so its use here can be checked in isolation. [Three-agent lemma and proof](three-agent-lemma.md)

Henceforth every entry is positive and $2v_i(g)<v_i(M)$ for every agent and good.

## 2. Improving a partial allocation

Write $B_i$ for the goods held by agent $i$ and $P$ for the unallocated pool. A partial allocation is $\mathrm{EFX}_0$ when all deletions from allocated targets satisfy the theorem's inequality. Draw an envy edge $i\to j$ if $v_i(B_j)>v_i(B_i)$. A **source** has no incoming envy edge. Reachability includes the length-zero path.

Relative to $B$, a set $Z$ has a **witness** $t$ if $v_t(Z)>v_t(B_t)$. We use an *inclusion-minimal envied set*, meaning a set with a witness whose every proper subset is worth at most $v_i(B_i)$ to every $i$. Every envied set contains one, by finiteness. For nonnegative additive values it suffices to test the one-good deletions of $Z$, since every proper subset is contained in one.

Start with all bundles empty. Rotate bundles along any directed envy cycle, giving each vertex its successor's old bundle. Every participant strictly improves. An old bundle is still a safe target after any observer weakly improves. This includes the observer's own former bundle by nonnegativity. Thus rotation preserves partial $\mathrm{EFX}_0$. Rotate until the graph is acyclic. Then use any available update below and eliminate cycles again.

1. **Add a good.** Give a pool good $p$ to any $d$ for which the resulting allocation is partial $\mathrm{EFX}_0$. The recipient strictly improves.
2. **Exchange with the pool.** If somebody envies $P$, choose an inclusion-minimal envied $Z\subseteq P$ and give it to a witness. Return that agent's old bundle to the pool. The witness strictly improves. Every deletion from $Z$ is safe by minimality.
3. **Exchange along paths.** Choose distinct sources $s_0,\ldots,s_{\ell-1}$, distinct pool goods $p_0,\ldots,p_{\ell-1}$ and distinct agents $t_0,\ldots,t_{\ell-1}$ for some $\ell\ge1$. Require that $s_k$ reaches $t_k$, and that $B_{s_k}\cup\{p_k\}$ contains an inclusion-minimal envied set $Z_k$ witnessed by $t_{k+1}$. Indices are cyclic.

To justify update 3, take a configuration of minimum length and choose a simple path $s_k\leadsto t_k$ for each $k$. If two paths meet, each of their sources can reach the other's endpoint by taking the other suffix. Swap those two reachability partners, retaining all source-to-witness pairs. This splits the cyclic sequence into two shorter cycles. Indeed, follow each of the two arcs between the swapped indices and close it with the crossed reachability. Each arc still uses distinct sources, goods and endpoints. Minimality rules this out, so the paths are vertex-disjoint.

Give each nonterminal vertex on a path its successor's old bundle. Give endpoint $t_k$ the set $Z_{k-1}$. Each old source bundle and its chosen pool good supply one such set, and all unused pieces return to the pool. Disjointness gives a valid allocation even when a path has length zero. Every path agent strictly improves, by envy or by its witness inequality. Every new target is an old bundle or an inclusion-minimal envied set. All its deletions are safe against the observer's old own value, and hence against its new one.

Every rotation and every update strictly increases $\sum_i v_i(B_i)$ on the strictly positive profiles under consideration. There are only $5^9$ partial allocations, counting the pool as a fifth destination. The process stops with an acyclic partial $\mathrm{EFX}_0$ allocation and no available update. If its pool is empty, this proves the theorem for the profile. This construction uses the bounded-charity updates of Chaudhury, Kavitha, Mehlhorn and Sgouritsa. [A Little Charity Guarantees Almost Envy-Freeness](https://arxiv.org/abs/1907.04596)

## 3. What can remain at termination?

Suppose the pool is nonempty. Let $q=|P|$, let $s$ be the number of sources, and let $b$ count the bundles of size at least two.

- **Every bundle is nonempty.** Update 2 is unavailable, so $v_i(B_i)\ge v_i(P)>0$ for every $i$.
- **Every source holds at least two goods.** If a source held only $h$, add a pool good $p$. Deleting $p$ leaves the unenvied source bundle. Deleting $h$ leaves a singleton worth at most the observer's pool value, hence at most its own value. This would allow update 1. Thus $s\le b$.
- **The pool has fewer goods than there are sources.** Suppose $q\ge s$. Assign a different pool good $p_u$ to each source $u$. Positivity makes $B_u\cup\{p_u\}$ envied by $u$. Choose a minimal envied subset and a witness $w(u)$ for it. Fix for *each agent* $t$ one source $\rho(t)$ reaching it, which exists in a finite acyclic graph. The map $u\mapsto \rho(w(u))$ on the sources has a directed cycle. On that cycle the witnesses are distinct because their images under the fixed map $\rho$ are distinct. Each witness is reachable from the next source and wants a minimal subset from the current source. With the distinct assigned pool goods this is a configuration for update 3, contradicting termination.
- **There are at most $5-q$ nonsingletons.** Four nonempty bundles, of which $b$ have an extra good, require $4+b\le9-q$ allocated goods.

Consequently

$$
q<s\le b\le 5-q .
$$

For $q=2$ this forces three pairs, each at a source, and a singleton. For $q=1$ there are eight allocated goods. With two nonsingletons their sizes are $4,2$ or $3,3$. With three they are $3,2,2$. With four they are all pairs. Assigning the possible source roles gives precisely the following table. Each string in a bundle column lists **good** labels. The source column lists **agent** labels. With two pool goods the pool is $\{7,8\}$, and with one it is $\{8\}$.

| Case | Pool size | Old bundles in agent order | Sources |
|---:|---:|---|---|
| 1 | 2 | 01, 23, 45, 6 | 0, 1, 2 |
| 2 | 1 | 0123, 45, 6, 7 | 0, 1 |
| 3 | 1 | 01, 23, 45, 67 | 0, 1 |
| 4 | 1 | 01, 23, 45, 67 | 0, 1, 2 |
| 5 | 1 | 01, 23, 45, 67 | 0, 1, 2, 3 |
| 6 | 1 | 012, 345, 6, 7 | 0, 1 |
| 7 | 1 | 012, 34, 56, 7 | 0, 1, 2 |
| 8 | 1 | 012, 34, 56, 7 | 1, 2 |
| 9 | 1 | 012, 34, 56, 7 | 0, 1 |

The count requires no classification of labelled graphs. Each argument in the [hand proof](proof.md) applies directly to the envy graph of the given allocation.
