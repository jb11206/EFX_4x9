# Case 9: a one-edge path to the singleton

This continuation treats the positive path \(D\to H\), where \(H\) holds
\(h\), the other source is \(J\), and the remaining pair holder \(R\) holds
\(V\). Choose offers \(C_D=U_D+p\) witnessed by \(J\) and
\(Q=U_J+p\) witnessed by \(H\). The source sizes are three and two in either
order. Work at the extremum (6), with the reduction and Lemmas 6–7 of
[proof.md](proof.md). This file supplies the restrictions and conditional cuts used by
[Theorem SE12](case-nine-singleton-completion.md), which completes both
source-size orientations of this endpoint.

## The sole deficient agent

After excluding the length-two paths already closed in
[pair-matching.md](pair-matching.md), \(D\) is the only deficient agent.
Indeed, \(D\) envies \(h\), which must be its favourite: every other good is
individually affordable at its old utility. Agent \(H\) is capped. Source
\(J\) cannot reach \(H\), a witness of its own offer, and therefore does not
envy \(h\); it too is capped. If \(R\) envied \(h\), no source reaching
\(R\) could be \(J\). Thus \(D\) reaches \(R\), and its path cannot pass
through \(H\), since that would create a cycle. The path would be the direct
edge \(D\to R\), giving the already closed witness path \(D\to R\to H\).
Consequently \(R\) is capped as well.

The difficult split has

\[
W=U_D+L_J\quad\text{a triple},\qquad Q=U_J+p\quad\text{a pair}.
\]

The other split has a safe pair at the trivial junction and is covered by
Lemma 6. In both difficult splits,

\[
v_J(W)>u_J\ge m_J,\qquad v_H(W)<u_H=v_H(h).
\tag{SE1}
\]

The first inequality uses \(v_J(L_J)\ge v_J(p)\) and the witnessed offer
\(C_D\). The second uses \(v_H(L_J)<v_H(p)\), the fact that \(D\) reaches
\(H\), and the corresponding non-witness bound on \(C_D\).

## Proposition SE1: the other source can afford its own offer at its cap

If \(v_J(Q)\ge m_J\), the profile has a complete EFX allocation or an
increase of extremum (6).

**Proof.** Use the four thresholds

\[
(t_D,t_R,t_H,t_J)=(u_D,u_R,u_H,m_J).
\]

Inside \(W\), choose an inclusion-minimal set \(Z\) exceeding at least one
threshold. Such a set exists by (SE1). Every proper subset of \(Z\) is
affordable at all four thresholds. Agent \(H\) cannot be a witness.

If \(J\) witnesses \(Z\), assign

\[
J:Z,\qquad D:\{h\},\qquad H:Q,\qquad R:V.
\]

These disjoint packets give all four agents their caps and satisfy EFX.
For the target \(Z\), use minimality and the fact that every holder meets
its threshold; every other target has at most two goods. Corollary 5 completes
this allocation.

If \(D\) witnesses \(Z\), assign

\[
D:Z,\qquad J:Q,\qquad H:\{h\},\qquad R:V.
\]

Agent \(D\) strictly improves and the other three remain capped. Minimality
handles every deletion from \(Z\). Each good in the other pair targets is
from an old nonsingleton or the pool, and hence was already affordable at
\(u_D\); the capped observers afford every singleton. This increases (6).

It remains that \(R\) witnesses \(Z\), while \(J\) and \(D\) do not. Since
\(J\) witnesses the whole \(W\), \(Z\) is a proper subset of the triple.
No singleton exceeds any of the four thresholds: all goods of \(W\) lie
in old nonsingletons, and no singleton exceeds \(m_J\). Thus \(Z\) is a
pair. Its witness inequality is \(v_R(Z)>u_R\), and every singleton of
\(Z\) was affordable at **all old utilities**, so it is also a globally
minimal envied set for the old allocation.

The set \(Z\subseteq W\) avoids \(U_J\). By the single-set clause of
Lemma 7, a witness reachable from \(J\) would already give a strict Pareto
improvement. Thus \(R\) is reachable exclusively from \(D\). Its path is
either \(D\to R\) or \(D\to H\to R\). In the first case assign

\[
D:V,\qquad R:Z,\qquad H:\{h\},\qquad J:Q;
\]

in the second assign

\[
D:\{h\},\qquad H:V,\qquad R:Z,\qquad J:Q.
\]

Every path recipient strictly improves, any unused nonsource retains its
old bundle, and \(J\) stays capped. The pair \(Z\) has deletions affordable
at the chosen thresholds; all other targets are singletons or pairs of old
nonsingleton or pool goods. Thus these allocations are partial EFX and
increase (6). This exhausts the witnesses. \(\square\)

## Proposition SE2: a common favourite in the nonsource pair

Suppose \(J\) and \(R\) share a favourite good \(g\in V\). Then there is
a completion or an increase of (6).

**Proof.** Let \(w\) be the other good of \(V\). First prepare disjoint
packets for \(J,R\) that cap them and avoid \(B_D+w\), \(h\) and the pool
good. The first choice is \(J:B_J\), \(R:\{g\}\). If \(R\), at utility
\(m_R=v_R(g)\), objects to a deletion from \(B_J\), then \(B_J\) must be
a triple: a deletion from a pair is only a singleton and cannot exceed
\(m_R\). In that event give the offending pair to \(R\) and give \(g\)
to \(J\). In either choice both are capped, they satisfy their mutual
deletion tests, and every deletion of either packet is affordable to \(D,H\)
at their old utilities. For the only possible triple target this is old EFX;
all other relevant deletions are individual old nonsingleton goods.

In \(B_D+w\), choose \(Z\) inclusion-minimal subject to exceeding one of
the thresholds

\[
(t_D,t_H,t_J,t_R)=(u_D,u_H,m_J,m_R).
\]

Such a set exists since \(D\) strictly prefers \(B_D+w\) to \(B_D\).
If \(D\) witnesses \(Z\), give it \(Z\), keep \(h\) with \(H\), and use
the prepared packets for \(J,R\). Agent \(D\) improves with the three
others capped. If \(H\) witnesses \(Z\), give it \(Z\), give \(h\) to
\(D\), and use those same two prepared packets. All four are now capped.
In both assignments the prepared packets pass the preceding old-utility
tests, and minimality handles every deletion from \(Z\).

If \(J\) or \(R\) witnesses \(Z\), give it \(Z\), give \(g\) to the
other, and give \(h,Q\) to \(D,H\), respectively. The sets are disjoint:
\(B_D+w\) avoids \(h,Q,g\). All four holders reach their caps. All
deletions from \(Z\) pass by minimality; all other targets have at most
two goods. Apply Corollary 5 in the four-cap branches. \(\square\)

## Proposition SE3: a cap on the nonsource pair

If \(v_J(V)\ge m_J\), the path gives a completion or an increase of (6).

**Proof.** Proposition SE1 lets us assume \(v_J(Q)<m_J\). Every favourite
of \(J\) lies in \(\{h\}\cup V\): a favourite outside \(\{h\}\cup V\cup Q\)
would give four capped packets by assigning it to \(J\) and assigning
\(h,Q,V\) to \(D,H,R\), while no favourite can be in \(Q\).

If \(v_R(Q)\ge m_R\), the packets \(Q,V\) satisfy Lemma M's matching
condition for \(H,J,R\): \(Q\) is acceptable to \(H,R\), and \(V\) to
\(J,R\). Every selected pair of these three agents can take the two
packets. The complement of \(h,Q,V\) contains \(B_D+L_J\), which \(D\)
strictly prefers to its old bundle. Lemma M gives the increase.

If \(R\) has a favourite outside \(\{h\}\cup V\cup Q\), give it that
singleton and give \(V,h,Q\) to \(J,D,H\), respectively. These are four
capped packets. We may therefore suppose that \(R\) has a favourite in
\(\{h\}\cup V\), since a favourite in \(Q\) was just handled.

Use an inclusion-minimal threshold-exceeding \(Z\subseteq W\), with
thresholds \((u_D,u_H,m_J,m_R)\). It exists by (SE1), and \(H\) cannot
witness it.

If \(R\) favours \(h\), a witness \(D\) can take \(Z\) while
\(J,R,H\) take \(V,h,Q\); a witness \(R\) can take \(Z\) while
\(J,D,H\) take \(V,h,Q\); and a witness \(J\) can take \(Z\) while
\(R,D,H\) take \(V,h,Q\). Each assignment either strictly improves \(D\)
while preserving the other caps or caps all four agents. Minimality and
singleton deletion bounds verify EFX.

Otherwise choose a favourite \(g\in V\) of \(R\). If \(J\) favours \(h\),
use the same minimal \(Z\). For a witness \(D\), give \(D:Z,J:h,H:Q,R:g\).
For a witness \(J\), give \(J:Z,D:h,H:Q,R:g\). For a witness \(R\), give
\(R:Z,J:V,D:h,H:Q\). These are again the required improvements or four-cap
allocations, with all deletions checked by the same thresholds.

Finally suppose \(J\) has a favourite in \(V\). If \(J,R\) can take
distinct favourite goods in that pair, assign those singletons and give
\(h,Q\) to \(D,H\). Otherwise they share a favourite in \(V\), and
Proposition SE2 applies. This exhausts the possibilities. \(\square\)

## Proposition SE4: the remaining envy graph is an exact path

After Propositions SE1–SE3 and the length-two witness-path theorems, a
surviving one-edge cycle \(D\to H\) has exactly the envy edges

\[
D\longrightarrow H\longrightarrow R,
\]

while \(J\) is isolated. In particular \(v_D(V)\le u_D\). The offer
\(Q\) is witnessed by \(H\) but not by \(R\), since a witness \(R\)
would allow the length-two path theorem.

**Proof.** The earlier propositions give \(J\) favourite \(h\), with
\(v_J(V),v_J(Q)<m_J\). In \(W\), minimize against thresholds
\((t_D,t_R,t_H,t_J)=(u_D,u_R,u_H,m_J)\), exactly as in Proposition SE1.
A witness \(J\) gives \(J:Z,D:h,H:Q,R:V\), capping all four. A witness
\(D\) gives \(D:Z,J:h,H:Q,R:V\), improving \(D\) and retaining the
other three caps. Agent \(H\) cannot witness by (SE1).

Thus only \(R\) can witness a surviving minimal set \(Z\). As in SE1,
it is a pair that is globally minimal at the old utilities and is witnessed
by \(R\) above \(u_R\). Lemma 7 forces \(R\) to be reachable exclusively
from \(D\). If \(D\to R\) is an edge, assign

\[
D:V,\qquad R:Z,\qquad J:\{h\},\qquad H:Q.
\]

The two path agents strictly improve; the other two remain capped. The
minimal-set and singleton deletion bounds give partial EFX and an increase
of (6). Hence this edge is absent.

The only remaining path from \(D\) to \(R\) is \(D\to H\to R\).
Source \(J\) cannot reach either \(H\) or \(R\), and cannot reach the
other source. Thus it is isolated. Acyclicity and the source conditions
exclude every other edge. \(\square\)

## Proposition SE5: the other pair holder cannot take the deficient bundle

In the exact-path branch of SE4, a surviving profile satisfies

\[
v_R(B_D)<m_R
\]

for either source size.

**Proof.** If \(v_R(B_D)\ge m_R\), try

\[
D:\{h\},\qquad H:V,\qquad R:B_D,\qquad J:B_J.
\]

All four reach their caps: \(D,H\) improve along the first two edges,
\(R\) reaches its cap by the assumed bound, and \(J\) retains its old
bundle. If \(B_D\) is a triple, its three observers \(D,H,J\) all meet
their old utilities, so its old deletion inequalities remain valid. All
other targets have size at most two, so Corollary 5 applies.

If \(B_J\) is the triple, only \(R\), whose raw utility may have fallen,
can object to one of its deletions. If no such objection occurs, the same
completion applies. Otherwise let \(P\subseteq B_J\) be the offending
pair. Give \(R\) the pair \(P\), give \(J\) its witnessed offer \(C_D\),
and keep \(h,V\) with \(D,H\). In this orientation \(C_D\) is a pair
from \(B_D+p\), so it is disjoint from \(P\). Agent \(R\) receives
more than its provisional capped value on \(B_D\), and \(J\) receives
more than its original utility. All four are capped and all targets have
size at most two. Corollary 5 finishes. \(\square\)

**Further restriction for a deficient triple.** Write \(B_D=F\),
\(B_J=\{x,r\}\), \(Q=x+p\). Every favourite of \(R\) is in
\(V\cup\{h,r\}\).

**Proof.** The bound \(v_R(F)<m_R\) excludes favourites in \(F\). Both goods of
\(V\) are worth at least \(p\) to \(R\), since a strictly improving
one-good swap with the pool would preserve EFX and contradict the extremum.
If \(p\) were a favourite, both goods of \(V\) would have value \(p\),
and \(v_R(F+r)<2v_R(p)=u_R\), since \(F\) is below the cap and \(r\)
cannot exceed it. This contradicts the crossing-pair witness in SE4. Thus
\(p\) is not a favourite, even if ties are allowed. If \(x\) were a
favourite, then

\[
v_R(F+r)<v_R(x+r)\le u_R,
\]

because the old source bundle \(x+r\) was unenvied. This contradicts SE4's
minimal crossing pair \(Z\subseteq W\subseteq F+r\) witnessed by \(R\)
above \(u_R\). Only \(V,h,r\) remain. \(\square\)

## Proposition SE6: the other pair holder favours the singleton or its own pair

In a surviving exact-path branch, every favourite of \(R\) lies in
\(\{h\}\cup V\). This holds for either source size.

**Proof.** Proposition SE5 excludes favourites in \(B_D\). Let
\(e+t\subseteq W\), with \(e\in U_D\), \(t\in L_J\), be a minimal
pair witnessed by \(R\) as in SE4. Such a pair must cross the two parts:
a pair lying within either old source bundle is unenvied by \(R\).
Write \(U_J=\{x\}\), so \(Q=x+p\). The source bundle \(B_J=x+L_J\)
is unenvied, and hence

\[
v_R(e+t)>u_R\ge v_R(x+L_J).
\]

Cancelling \(t\) shows that \(R\) values \(e\) above \(x\) and above
every good of \(L_J\setminus\{t\}\). Those goods cannot be favourites
since \(v_R(e)\le v_R(B_D)<m_R\). If \(p\) were a favourite, both
goods of \(V\) would have its value by the pair-swap bound, so
\(u_R=2m_R\). But \(v_R(e)<m_R\) and \(v_R(t)\le m_R\), contradicting
the displayed strict witness inequality. Therefore a favourite outside
\(\{h\}\cup V\) could only be \(t\).

If \(t\) is a favourite, try

\[
D:\{h\},\qquad H:V,\qquad J:C_D,\qquad R:\{t\}.
\]

These are disjoint and all four agents are capped. If \(C_D\) is a
pair, every target has size at most two and Corollary 5 applies. If
\(C_D\) is a triple, its observers \(D,H\) meet their old utilities.
Only \(R\) might object after falling to its cap on \(t\). If it does,
give \(R\) the offending deletion pair \(P\subseteq C_D\), give \(J\)
its old bundle \(B_J\), and keep \(h,V\) with \(D,H\). In this
orientation \(B_J\) is a pair, disjoint from \(P\subseteq B_D+p\).
All four remain capped and all targets have size at most two. If there
is no objection, the provisional allocation itself satisfies EFX.
Thus the favourite \(t\) is also excluded. \(\square\)

## Proposition SE7: two more packet bounds

In a surviving exact-path branch,

\[
v_R(C_D)<m_R,\qquad v_J(B_D)<m_J.
\]

Moreover every pair \(P\subseteq W\) obeys

\[
v_D(P)\le u_D,\qquad v_J(P)<m_J,
\]

while \(v_H(W)<v_H(h)\). Thus only \(R\) can object to a deletion from the
triple \(W\) when \(D,H,J\) meet, respectively, \(u_D,v_H(h),m_J\).

**Proof.** If \(R\) can take \(C_D\) at its cap, try
\(D:h,H:V,J:B_J,R:C_D\). If \(C_D\) is a triple, all its observers
\(D,H,J\) meet their old utilities and every other target has size at
most two. If \(B_J\) is the triple instead, only \(R\) could object
to one of its deletions after losing raw utility. For an offending pair
\(P\subseteq B_J\), replace the two assignments by \(R:P,J:C_D\).
In this orientation \(C_D\) is a pair, so every target has size at most
two. Each construction gives four capped agents in partial EFX.

If \(J\) can take \(B_D\) at its cap, assign
\(D:h,H:Q,R:V,J:B_D\). When \(B_D\) is a triple its observers \(D,H,R\)
meet their old utilities. Otherwise every target has size at most two.
This again gives four capped agents.

Finally, for a pair \(P\subseteq W\), a value \(v_J(P)\ge m_J\) permits
\(J:P,D:h,H:Q,R:V\), capping all four. A value \(v_D(P)>u_D\) permits
\(D:P,J:h,H:Q,R:V\), strictly improving the sole deficient agent while
retaining the other three caps. All targets in both constructions have
size at most two, and \(D\) can afford their non-\(h\) singleton deletions
at its old utility. The bound for \(H\) is (SE1). \(\square\)

## Proposition SE8: two flexible packets for a deficient triple

Suppose \(B_D=F=\{a,b,c\}\), \(U_D=\{a,b\}\),
\(B_J=Y=\{x,r\}\), and \(Q=x+p\). In a surviving exact-path branch,

\[
v_D(x+c),v_D(r+c)\le u_D,
\qquad
v_R(x+c),v_R(r+c)\le u_R.
\tag{SE8a}
\]

There is a complete EFX allocation if

\[
\max\{v_H(C_D),v_H(Y+c)\}
\ge\max_{z\in V}v_H(z).
\tag{SE8b}
\]

If (SE8b) fails at \(z\in V\), it also gives a completion whenever
\(R\) has a favourite at the other good of \(V\).

**Proof.** If \(R\) values one of \(x+c,r+c\) above \(u_R\), give it
that pair, give \(J\) the offer \(C_D\), and give \(h,V\) to \(D,H\).
All four reach their caps. All observers of the triple \(C_D\) meet
their old utilities, and every other target has size at most two.

If \(D\) values one of these pairs above \(u_D\), give it that pair
and give \(C_D\) to \(J\). By SE6, \(R\) has a favourite either at
\(h\) or in \(V\). In the former case use \(R:h,H:V\); in the latter
give \(R\) its favourite singleton from \(V\) and leave \(h\) with
\(H\). Agent \(D\) strictly improves and the other three remain capped.
The observers \(D,H\) of \(C_D\) meet their old utilities. Agent \(R\),
whose raw utility may have fallen, accepts the **whole** \(C_D\) at its
cap by SE7. This proves EFX and an increase of (6), establishing (SE8a).

Agent \(J\) values both \(C_D\) and \(Y+c\) above its old utility.
The first is its witnessed offer; the second adds a positive good to its
old pair. Also \(v_J(c)<v_J(p)\), by comparing its witnessed \(a+b+p\)
with the unenvied source \(a+b+c\). The safe pair swap with the pool gives
\(v_J(x),v_J(r)\ge v_J(p)\). Consequently all deletions from \(Y+c\)
are affordable to \(J\) at \(u_J\), just as all deletions from the
minimal offer \(C_D\) are. Thus \(J\) can take either packet and accept
every deletion from the other.

Now give \(h\) to \(D\), keep \(V\) with \(R\), let \(H\) choose its
preferred packet from \(C_D,Y+c\), and give \(J\) the other. This is a
complete partition. Agents \(D,R\) accept \(C_D\) at their old utilities.
They accept \(Y+c\) because its deletion \(Y\) is an unenvied source
bundle and its other deletions obey (SE8a). They afford every singleton
deletion from \(V\). Agent \(J\) accepts its rival packet by the preceding
paragraph and accepts \(V\)'s singleton deletions at its cap. Agent \(H\)
accepts \(J\)'s whole packet by preference and accepts \(V\)'s singleton
deletions exactly when (SE8b) holds. The singleton \(h\) has no nonempty
deletion. This proves the conditional completion.

Finally suppose \(z\in V\) is worth more to \(H\) than both candidate
packets, and \(R\) favours its mate \(w\). In particular
\(v_H(z)>v_H(p)\), so \(H\) reaches its cap on \(x+z\), which it prefers
to its witnessed \(x+p\). Assign

\[
D:\{h\},\qquad H:x+z,\qquad J:C_D,\qquad R:\{w\}.
\]

All four are capped and the packets are disjoint. The observers \(D,H\)
of \(C_D\) meet their old utilities, while \(R\) accepts its whole value
by SE7. All other targets have at most two goods, so Corollary 5 completes
the allocation. \(\square\)

**The chooser failure repaired by SE12.** If (SE8b) fails, the chooser
\(H\) may fall below its old utility \(h\); its preference between two
packets alone does not check the singleton deletions of \(V\). After the
last repair, a surviving offending good \(z\) has \(R\) favouring either
\(h\) or that same \(z\). Replacing the chooser by \(D\) can recreate
the same problem for \(D\), whose preferred packet may be below \(u_D\).
Theorem SE12 repairs this exact comparison by a disjoint pair transfer,
and then switches to the source as chooser when necessary.

## Completion status

SE1–SE7 reduce the endpoint to the exact path (D	o H	o R), with
(J) isolated; the chosen witness remains (H). SE8 supplies the
triple-source cuts, and [SE10](case-nine-singleton-cuts.md) supplies
the pair-source cuts. [Theorem SE12](case-nine-singleton-completion.md)
checks the additional fixed-pair deletion comparison and completes
both orientations. The earlier restrictions remain valid, but no
one-edge singleton-endpoint branch is left open.
