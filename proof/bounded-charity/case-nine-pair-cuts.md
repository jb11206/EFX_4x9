# Complementary cuts when the chosen Case 9 endpoint is the pair

Work at the extremum (6), with
\[
B_R=V=\{z,w\},\quad B_H=\{h\},\quad D\to R,
\qquad C_D=U_D+p\text{ witnessed by }J,
\qquad Q=x+p\text{ witnessed by }R.
\]
Only the hard split needs consideration: \(L_D=\{c\}\),
\(U_J=\{x\}\), and \(U_D+L_J\) is a triple. The source sizes are
three and two in either order. The singleton holder \(H\) is capped.
The arguments below permit either cap status for each other agent.

## Lemma PC2: the opposite source is below the required value

Put \(\tau_J=\min\{u_J,m_J\}\). At a surviving state,
\[
v_J(B_D)<\tau_J.
\tag{PC2.1}
\]

**Proof.** Otherwise assign
\[
J:B_D,\qquad D:V,\qquad R:Q,\qquad H:h.
\]
The packets are disjoint. The two nonsource recipients \(D,R\)
strictly improve; \(J\) preserves its capped utility. Every observer
of the old source bundle \(B_D\) meets its old utility, so accepts all
its deletions. The other nonsingleton targets are pairs of individually
old-affordable goods. Agent \(J\), if capped, accepts their singleton
deletions at its cap; if deficient, it meets its old utility.

If \(J\) was deficient, this is a strict Pareto improvement. If \(J\)
was capped and either \(D\) or \(R\) was deficient, it increases (6).
If all three were capped, the old allocation already had four capped
agents and Corollary 5 completed the instance. These alternatives prove
the strict bound. \(\square\)

## Lemma PC3: the endpoint can choose despite retaining another pair

Suppose \(C,T\) partition \(B_D\cup B_J\cup\{p\}\), both are worth more
than \(u_J\) to \(J\), and \(J\) accepts every deletion from either while
holding the other. Suppose also that every deletion from \(C,T\) is
affordable to \(D,H\) at their old utilities. Then there is a complete
EFX allocation.

**Proof.** Both goods of the old pair \(V\) are worth at least \(p\)
to its holder \(R\). Replacing a strictly cheaper good by \(p\) would
otherwise improve \(R\) while all targets remain old-safe pairs or
unchanged bundles. Since \(R\) witnesses \(Q=x+p\),
\[
v_R(x)>v_R(V)-v_R(p)\ge
\max\{v_R(z),v_R(w)\}.
\tag{PC3.1}
\]

Give \(V\) to \(D\), retain \(h\) at \(H\), let \(R\) choose its
preferred packet from \(C,T\), and give the other to \(J\).
Agent \(D\) improves on its old utility and therefore accepts all cut
deletions. Agent \(H\) accepts them at its unchanged old utility.
Agent \(J\) accepts the other cut by hypothesis and every singleton
deletion of \(V\) at its improved old utility. Agent \(R\) accepts
the other cut by preference; since \(x\) is in one of the cuts, its
chosen value is at least \(v_R(x)\), which bounds both singleton
deletions of \(V\) by (PC3.1). The target \(h\) has empty deletion.
These packets partition all nine goods. \(\square\)

## Theorem PC4: a triple at the positive-path source is closed

If \(B_D=\{a,b,c\}\) and \(B_J=\{x,r\}\), the early pair-endpoint
branch has a complete EFX allocation, for every cap pattern.

**Proof.** Put
\[
C=\{a,b,p\}=C_D,\qquad T=\{x,r,c\}.
\]
Lemma PC2 and the witness inequality imply
\[
v_J(a+b+c)<\tau_J\le u_J<v_J(a+b+p),
\]
so \(v_J(c)<v_J(p)\). Both goods of \(J\)'s old pair are worth at
least \(p\) to \(J\), by the same pair-swap argument as in PC3.
Consequently
\[
d_J(T)=u_J<v_J(C),\qquad
d_J(C)\le u_J<v_J(T).
\]

The original minimal offer \(C\) has old-affordable deletions. The
mixed packet \(a+b+r\) is envied by \(J\), so Lemma 7 makes its
opposite mixed packet \(x+c\) unenvied by every agent. The lower union
\(r+c\) is also unenvied. The third deletion of \(T\) is the old
unenvied source pair \(x+r\). Thus every deletion of \(T\) is affordable
at every old utility. Lemma PC3 completes the allocation. \(\square\)

## Theorem PC5: a pair at the positive-path source, which reaches the singleton

Suppose \(B_D=\{y,c\}\), \(B_J=F=\{x,f,g\}\), and \(H\) is reachable
from \(D\). Then the early pair-endpoint branch has a complete EFX
allocation.

**Proof.** Every minimal offer from \(D\) has only \(J\) as a witness,
since \(D\) reaches \(R,H\). Every minimal offer from \(J\) has only
\(R\) as a witness in a surviving state. A witness \(D\) gives the
direct source cycle; a witness \(H\) gives either the already closed
one-edge singleton-endpoint branch or a closed length-two witness path;
a self-witness gives a single-source improvement.

Abbreviate \(v_J\) by \(v\), and let \(u=u_J\). By PC2,
\[
v(y+c)<\tau_J\le u<v(y+p),
\]
so \(v(c)<v(p)\). Each pair \(t+p\), \(t\in F\), has affordable
singleton deletions and cannot be witnessed by its own source \(J\).
Hence \(v(t+p)\le u\). It follows that \(v(y)>v(t)\) for every
\(t\in F\), and the sum of any two goods of \(F\) is at least \(v(p)\).

Choose \(A\subseteq F\) maximizing
\[
\min\{v(C),v(T)\},\qquad
C=y+p+A,\qquad T=(F\setminus A)+c.
\tag{PC5.1}
\]
The empty choice makes both values exceed \(u\), so a maximizer does
too. Thus \(v(A)<v(c)<v(p)\), and the preceding two-good bound gives
\(|A|\le1\).

Here is the mutual EFX check for \(J\). Put
\(\delta=v(y+p)-u>0\). If \(\delta\ge v(c)\), every nonempty \(A\)
lowers the initial smaller value \(u+v(c)\), so \(A=\varnothing\).
The pair \(y+p\) is at least as valuable as \(T\), and its singleton
deletions are affordable at \(u<v(T)\). If \(\delta<v(c)\), the
maximizer's packet difference is at most \(v(c)-\delta<v(c)\).
If a deletion from the larger \(T\) exceeds \(C\), a least good of
\(T\) is smaller than that difference and therefore is not \(c\).
Moving it from \(F\setminus A\) into \(A\) strictly increases the
smaller packet value, a contradiction. If the larger packet is \(C\),
then \(A\ne\varnothing\), and its least good lies in \(A\), below
each of \(y,p,c\). An offending deletion would permit moving that
good back and strictly increasing the smaller value. Therefore \(J\)
accepts every deletion from either cut while holding the other.

We next prove the needed old-utility safety for \(D,H\), and in fact
for all of \(D,R,H\). Every globally minimal envied set in \(T\)
has sole witness \(J\): it avoids \(y\), whereas \(y+p\) is an
offer witnessed by \(J\); a witness among \(D,R,H\) is reachable
from \(D\) and would invoke Lemma 7. Since \(v_J(T)>u_J\), choose
one such globally minimal set \(S\subseteq T\).

If \(A=\{t\}\), the pair \(p+t\) must be unenvied. Otherwise it is
a minimal offer from \(J\), witnessed by \(R\). Assign \(R:p+t\),
\(J:S\), \(D:V\), \(H:h\). The packets are disjoint, their deletions
are old-affordable, and \(D,R,J\) strictly improve. The pair \(y+t\)
is also unenvied. Agent \(J\) cannot witness it because
\(v_J(t)<v_J(c)\) and \(v_J(y+c)<u_J\). Any other witness can receive
\(y+t\), while \(J\) receives \(S\), by promotion along the old
path from \(D\) to that witness. The old path bundles are \(V,h\),
disjoint from the two new packets. Every changed holder improves and
every deletion is old-affordable. Both possibilities contradict the
extremum.

It follows that \(C\), either the pair \(y+p\) or the triple
\(y+p+t\), has affordable deletions at the old utilities of \(D,R,H\).
The deletion \(y+p\) itself has only \(J\) as a witness.

Finally suppose some proper subset \(E\subsetneq T\) exceeds an old
utility of one of \(D,R,H\). Inside \(E\), minimize subject to such an
excess and call the resulting set \(Z\), with witness \(i\).
Give \(C\) to \(J\), give \(Z\) to \(i\), and promote along the old
path from \(D\) to \(i\), keeping unused old bundles. Minimality checks
every proper subset of \(Z\) for \(D,R,H\); the new holder \(J\)
accepts even the whole \(Z\), since
\[
v_J(Z)\le v_J(E)\le d_J(T)\le v_J(C).
\]
The previous paragraph checks the target \(C\), and all old path
bundles retain their deletion bounds because every moved holder
improves. This is a strict Pareto improvement, which is impossible.
Thus every deletion from \(T\) is old-affordable to \(D,R,H\).
The cuts meet every hypothesis of Lemma PC3, which completes the
allocation. \(\square\)

## The residual pattern completed by PC12

If \(D\) is deficient, it strictly envies \(h\); if \(R\) is deficient,
the path \(D\to R\to H\) reaches \(H\). Thus PC5 applies whenever
either of those two agents is deficient. PC4 has no reachability
condition.

The only cap pattern not covered by PC4–PC5 has a pair at \(D\), a
triple at \(J\), both \(D,R\) capped, and \(J\) as the sole deficient
agent. Its exact old envy graph consists of the two edges
\[
D\to R,\qquad J\to H.
\]
Agent \(J\) favours \(h\). Reaching \(R\) from \(J\) would let the
source reach its own offer's witness, so no further edge can connect
the two paths. In this residual pattern a minimal envied subset of
the complementary packet \(T\) may be witnessed by \(H\), which is
not reachable from \(D\). The promotion used in PC5 does not cover
that witness. [PC6–PC9](case-nine-separated-edges.md) and [PC11–PC12](case-nine-pair-source-endpoint.md) handle that witness and complete this last pattern. Therefore every early pair endpoint is closed.
