# The remaining Case 9 graph with two separate envy edges

This file continues PC2–PC5 in
[case-nine-pair-cuts.md](case-nine-pair-cuts.md). The sole remaining
early pair-endpoint pattern has
\[
B_D=\{y,c\},\qquad B_J=F=\{x,f,g\},\qquad B_R=V,\qquad
B_H=\{h\},
\]
and exactly the old envy edges \(D\to R,\ J\to H\).
Agents \(D,R,H\) are capped and \(J\) is the sole deficient agent,
with favourite \(h\). The chosen minimal offers are
\[
C_D=y+p\text{ witnessed by }J,\qquad
Q=x+p\text{ witnessed by }R.
\]
Every minimal offer from \(J\) has sole witness \(R\). A witness \(D\)
would give the direct source cycle, and \(H\) is reachable from \(J\).
Every minimal offer from \(D\) has sole witness \(J\): a witness \(H\)
would give the already closed two-positive-path cycle on \(D\to R\)
and \(J\to H\); \(D,R\) are reachable from \(D\).

These are restrictions on a putative surviving extremal state. The
following arguments, together with the short favourite-\(x\) completion
linked at the end, close this last pattern.

## Lemma PC6: the nonempty side of the max-min cut is closed

Choose the max-min cut from PC5, whose numerical construction does not
require reachability of \(H\) from \(D\):
\[
C=y+p+A,\qquad T=(F\setminus A)+c.
\]
Both packets beat \(u_J\), are mutually EFX for \(J\), and
\(|A|\le1\). If \(A\ne\varnothing\), this branch is closed.

**Proof.** The mixed packet \(y+f+g\) is envied by \(J\). Lemma 7
therefore makes \(x+c\) unenvied by every agent; it also makes the
lower union \(c+f+g\) unenvied. In particular,
\[
v_J(c+f+g)\le v_J(x+f+g)=u_J,
\]
so \(v_J(c)\le v_J(x)\). The cut construction gives
\(v_J(A)<v_J(c)\), so a nonempty \(A=\{a\}\) cannot contain \(x\).
It contains \(f\) or \(g\).

Every pair in \(F+c\) is unenvied at the old utilities: pairs inside
\(F\) lie in an old source; the pair \(x+c\) and the pairs in
\(c+f+g\) were just checked. Thus the triple
\(T=(F\setminus\{a\})+c\) has globally affordable deletions. Since
\(J\) envies it, it is a globally minimal envied set witnessed by \(J\).

Consider the three deletions of \(C=y+p+a\). The pair \(y+p\)
is affordable to \(D,H\), since its sole witness is \(J\).
The pair \(p+a\), if envied, is a minimal offer from \(J\) with
sole witness \(R\), so it too is affordable to \(D,H\).
Agent \(J\) does not envy \(y+a\), because
\[
v_J(y+a)<v_J(y+c)<u_J
\]
by the cut inequality and PC2. If \(D\) or \(R\) envies \(y+a\),
give that pair to the witness and \(T\) to \(J\), promoting from
\(D\) to \(R\) when needed and keeping \(H\) at \(h\).
The targets are disjoint and old-safe; \(J\) strictly improves and
the other changed holders strictly improve. This contradicts the
extremum.

If \(H\) envies \(y+a\), instead use
\[
H:y+a,\qquad J:h,\qquad D:V,\qquad R:x+p.
\]
The packets are disjoint because \(a\ne x\). Every agent is capped,
and every target has at most two goods, so Corollary 5 completes.
Consequently a surviving state has no such objection either.

All deletions of \(C,T\) are now affordable to \(D,H\) at their old
utilities. The pair-endpoint chooser in PC3 completes the allocation.
\(\square\)

## Lemma PC7: the two possible triple objections

After PC6, use \(A=\varnothing\), so \(C=y+p\) and \(T=F+c\).
The only deletion failures preventing the PC3 completion are
\[
v_H(x+c+f)>v_H(h)
\quad\text{or}\quad
v_H(x+c+g)>v_H(h).
\tag{PC7.1}
\]
Every pair inside \(F+c\) is unenvied by every agent.

**Proof.** The pair bounds were proved in PC6. Hence any envied
three-good subset of \(F+c\) is globally minimal. A witness \(D\)
or \(R\) is reachable from \(D\), and the subset avoids \(y\), so
Lemma 7 gives a strict improvement with the disjoint offer \(y+p\)
assigned to \(J\). Thus \(D,R\) accept every deletion of \(T\).
Agent \(H\) accepts \(F\) itself because it was a source, and accepts
\(c+f+g\) because it is the lower union. These exhaust the other
two triple deletions. The cut \(C=y+p\) already has affordable
singleton deletions. If neither inequality in (PC7.1) holds, PC3
completes the allocation. \(\square\)

## Lemma PC8: the endpoint favours its witnessed upper good or the singleton

Every favourite of \(R\) lies in \(\{x,h\}\).

**Proof.** Both goods of \(V\) are worth at least \(p\) to \(R\).
The witness inequality \(v_R(x+p)>v_R(V)\) therefore gives
\[
v_R(x)>\max_{z\in V}v_R(z)\ge v_R(p).
\]
The unenvied source \(F\) gives
\[
v_R(f+g)<v_R(p).
\]
The pairs \(y+p\) and \(c+p\) have affordable singleton deletions.
If either were envied by \(R\), it would be a minimal offer from
\(D\) witnessed by a reachable agent, an available single-source
path improvement. Thus
\[
v_R(y+p),v_R(c+p)\le u_R<v_R(x+p),
\]
so both \(y,c\) are worth strictly less than \(x\) to \(R\).
All physical goods other than \(x,h\) have now been excluded.
\(\square\)

## Theorem PC9: the endpoint's singleton favourite closes the branch

If \(h\) is a favourite of \(R\), this residual Case 9 branch is
closed.

**Proof.** After PC6, the cuts are \(C=y+p\) and \(T=F+c\).
They are mutually EFX for \(J\), with \(v_J(C)>u_J\). If \(H\)
accepts every deletion from \(T\), PC3 completes. Otherwise choose
an offending proper subset \(E\subsetneq T\), so
\(v_H(E)>v_H(h)\). The mutual cut comparison gives
\[
v_J(E)\le d_J(T)\le v_J(C).
\]

Inside \(E\), choose \(Z\) inclusion-minimal subject to exceeding at
least one of the thresholds
\[
(t_D,t_J,t_R,t_H)=
\bigl(v_D(V),\,v_J(C),\,m_R,\,v_H(h)\bigr).
\tag{PC9.1}
\]
Such a set exists because \(H\) exceeds its threshold on \(E\).
Agent \(J\) cannot witness any subset of \(E\) at its stated
threshold. For each remaining witness, use the corresponding row:

| Witness | \(D\) | \(J\) | \(R\) | \(H\) |
|---|---|---|---|---|
| \(D\) | \(Z\) | \(C\) | \(V\) | \(h\) |
| \(R\) | \(V\) | \(C\) | \(Z\) | \(h\) |
| \(H\) | \(V\) | \(C\) | \(h\) | \(Z\) |

All packets are disjoint: \(Z\subseteq T\) avoids \(y,p,V,h\).
In each row \(D,R,H\) remain capped. In the last row this uses the
assumption that \(h\) is a favourite of \(R\); in the second row
\(R\) receives more than its cap, though its raw utility may fall.
Agent \(J\) receives \(C\), strictly improving its deficient utility.

Minimality at (PC9.1) checks every deletion of \(Z\): its three
observers meet the corresponding thresholds. Every other nonsingleton
target is either \(C\) or \(V\), a pair of non-\(h\) goods. Its
singleton deletions are affordable to the capped agents and to \(J\)
at its improved old utility. The remaining target \(h\) has empty
deletion. Thus each row is partial EFX and increases (6), a
contradiction. No objection survives, proving completion by PC3.
\(\square\)

## Completion of the separated-edge branch

The only possible favourites of \(R\) are \(x,h\), by PC8.
Theorem PC9 closes a favourite \(h\). The short
[Theorem PC11](case-nine-pair-source-endpoint.md) closes a favourite
\(x\): give \(J\) its improved pair offer \(y+p\), give \(D\) the
old pair \(V\), and give \(R,H\) their favourite singletons \(x,h\).
Agent \(J\) strictly improves while the other three caps are preserved;
all targets have at most two goods.

These arguments complete the last cap pattern isolated by PC4–PC5.
Together with those theorems, every early pair-endpoint branch of
Case 9 is closed. No overlap of physical goods is used: in particular,
the final favourite-\(x\) allocation gives \(x\) only to \(R\).

The longer complementary-triple restriction considered during the
research is unnecessary for this completion and is omitted here.
