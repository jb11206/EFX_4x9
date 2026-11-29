# Completing Case 9 when the chosen one-edge endpoint is the singleton

This argument completes the one-edge singleton-endpoint branches remaining
after SE1–SE7 in [case-nine-single-edge.md](case-nine-single-edge.md).
The longer witness paths are handled in the preceding Case 9 arguments.
The only surviving graph here is
\[
D\longrightarrow H\longrightarrow R,
\]
with \(J\) isolated. The old bundles are \(B_H=\{h\}\), \(B_R=V\),
and source bundles \(B_D,B_J\) of sizes three and two in either order.
Only \(D\) is deficient. Both \(D,J\) have favourite \(h\), and
\(J,R,H\) are capped.

Write the source offers as
\[
C_D=U_D+p,\qquad Q=x+p,
\]
witnessed by \(J,H\), respectively. Put
\[
L_D=\{c\},\qquad L_J=B_J\setminus\{x\}.
\]
The hard mixed packet \(W=U_D+L_J\) is a triple. By SE4 there is a
crossing pair
\[
a+t\subseteq W,\qquad a\in U_D,\quad t\in L_J,
\qquad v_R(a+t)>u_R\ge m_R.
\tag{SE12.1}
\]
All these statements are restrictions on an extremal state, not
additional hypotheses on the original valuation profile.

## Theorem SE12

Every remaining one-edge singleton-endpoint branch of Case 9 admits a
complete EFX allocation.

**Proof.** We first establish the chooser comparison that was missing
from the two complementary-packet arguments:
\[
v_D(C_D)\ge \max_{w\in V}v_D(w).
\tag{SE12.2}
\]
Suppose instead that \(v_D(w)>v_D(C_D)\) for some physical good
\(w\in V\). Assign
\[
D:w+c,\qquad J:h,\qquad H:x+p,\qquad R:a+t.
\tag{SE12.3}
\]
These packets are pairwise disjoint: \(c\) is the lower good at \(D\),
\(a\) is in its upper part, \(x\) is the upper good at \(J\), \(t\) is
in its lower part, and \(w\) belongs to the old nonsource pair \(V\).
Agent \(D\) strictly improves because
\[
v_D(w+c)>v_D(C_D+c)=u_D+v_D(p)>u_D.
\]
The other three agents are capped: \(J\) receives its favourite \(h\),
\(H\) receives its witnessed offer, and \(R\) receives the pair in
(SE12.1). Every nonsingleton target in (SE12.3) is a pair of goods
outside \(h\). Its singleton deletions are affordable to \(D\) at its
old utility and to the three capped observers at their caps. The target
\(h\) has only an empty deletion. Thus (SE12.3) is partial EFX, and it
strictly increases (6) by improving the sole deficient agent while
preserving the other three caps. This contradiction proves (SE12.2).

### The source at \(D\) is a pair

Use the packets \(C,T\) supplied by SE10 in
[case-nine-singleton-cuts.md](case-nine-singleton-cuts.md). They
partition \(B_D\cup B_J\cup\{p\}\), the packet \(C\) contains \(C_D\),
and both packets are worth more than \(u_J\) to \(J\). Agent \(J\)
accepts every deletion from either while holding the other. Every
deletion from either packet is affordable to \(H,R\) at their old
utilities.

Keep \(h,V\) with \(H,R\), let \(D\) choose its preferred packet from
\(C,T\), and give the other to \(J\). The two unchanged observers have
just been checked. Agent \(J\)'s mutual packet comparison checks the
other chosen packet, and its improved old utility checks each singleton
deletion of \(V\). Agent \(D\) accepts the other packet by preference,
and its chosen value is at least
\[
v_D(C)\ge v_D(C_D)\ge \max_{w\in V}v_D(w),
\]
so it also accepts every deletion of \(V\). The singleton \(h\) has
empty deletion. All nine goods are allocated, giving complete EFX.

### The source at \(D\) is a triple

Write
\[
B_D=\{a,b,c\},\qquad B_J=Y=\{x,r\},\qquad
C=\{a,b,p\},\qquad T=Y+c.
\]
SE8 in [case-nine-single-edge.md](case-nine-single-edge.md) proves that
both packets are worth more than \(u_J\) to \(J\), that \(J\) accepts
every deletion from either while holding the other, and that \(R\) at
\(V\) accepts every deletion from both. It also completes the allocation
whenever
\[
\max\{v_H(C),v_H(T)\}\ge \max_{z\in V}v_H(z).
\tag{SE12.4}
\]

If (SE12.4) holds, use that completion. Otherwise some \(z\in V\)
satisfies
\[
v_H(z)>\max\{v_H(C),v_H(T)\}.
\]
The old singleton holder \(H\) is capped, so
\[
v_H(h)\ge v_H(z)>\max\{v_H(C),v_H(T)\}.
\]
Consequently \(H\), if left at \(h\), accepts even both entire packets.

Now keep \(h,V\) with \(H,R\), let \(D\) choose its preferred packet
from \(C,T\), and give the other to \(J\). The preceding bounds check
\(H,R\). Agent \(J\) accepts the other packet by its mutual EFX
comparison and accepts the singleton deletions of \(V\) at its improved
old utility. Agent \(D\) accepts the other packet by preference, and
its chosen value is at least \(v_D(C)=v_D(C_D)\), which bounds the
two singleton deletions of \(V\) by (SE12.2). Again the four packets
partition all nine goods and satisfy every physical deletion inequality.
This completes both source-size orientations. \(\square\)

## Complete endpoint coverage

SE12 closes every one-edge witness path ending at the singleton.
The pair endpoints are completed by [PC4–PC5](case-nine-pair-cuts.md)
and [PC12](case-nine-pair-source-endpoint.md). Together with the direct,
two-positive-path and length-two results, this closes Case 9. The
assembled [Theorem 30](proof.md#7-the-complete-theorem) applies the
closedness argument to all nonnegative valuations, retaining ties
and every physical zero-valued deletion.
