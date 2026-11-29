# Complete five-low four-singles branch, all source counts

Four distinct bare physical marks weakly dominate all five physical final lows at every observer. If there is any partial literal EFX state with one assigned tail per mark, then complete literal EFX exists. Choose a coordinatewise Pareto maximum among the all-singles EFX states; no comparison with another occupancy is needed. Every improving state used by the proof is again an all-singles state. No common ranking among the lows, tail sum condition, support profile, or restriction on the old strict graph is assumed.

The chapter [the union-cycle chapter](five-low-tail-four-singles-cycle-normalization.md) supplies the exact union-cycle reduction. In brief, each old receipt pays every raw mark and each row's own old tail weakly outranks v (otherwise its unchanged-mark single can take v with unchanged raw heads and strictly gain). Add strict veto arcs targeting an old source s whenever the observer wants its physical mark+v above old. If some source has none, append. Otherwise the union of old strict-envy and veto arcs has a directed cycle. Pure cycles, or a mixed cycle with one transition from old envy to veto, yield a strict four-singles improvement: rotate old wholes along envy arcs; rotate raw marks with own tails along veto arcs, substituting v only at the unique transition whose old tail was already carried by the predecessor. At most four vertices, the only remaining cycle is alternating. Its graph is exactly
\[
 S:C+s \longrightarrow I:F+i,\qquad T:D+t\longrightarrow J:G+j
\]
in old strict envy, and exactly I's strict veto of D+v, J's strict veto of C+v in the added graph. Any other arc gives a shorter mixed cycle with one transition. In that residual
\[
v_I>\max(s_I,t_I),\qquad v_J>\max(s_J,t_J).
\]
Indeed, any old source tail at either nonsource pricing weakly at least as much as its raw mark's retention slack would allow its single to retain, alongside the other nonsource taking its actual distinct v veto and both sources taking their strictly desired old nonsource wholes. This would strictly improve at four used, all heads raw. Exact derivation of the stronger slack bounds is given in the normalization. No old veto I→S or J→T means old I pays C+v, old J pays D+v.

## One of two paired source budgets always holds

In the alternating residual, compare both prospective gained receipts, S's F+i and T's G+j, with the physical crossed singles C+t and D+s. At either fixed row, both old source wholes C+s and D+t are bought, and
\[
 (C+t)+(D+s)=(C+s)+(D+t)
\]
under its additive valuation. Thus at that row the gained receipt cannot strictly fail both C+t and D+s.

If neither crossed single is jointly paid by both gained receipts, each has one strict failure and these are at different rows. Give each of S,T its failed crossed single. They are physically disjoint and replace the old two source singles, regardless of which goes to which source. Keep I:F+i,J:G+j. Each source strictly improves even over its prospective gained receipt, hence over old. Exactly four tails used, all packets still singly padded and every literal raw head unchanged. Contradiction. Therefore either both gained source receipts buy C+t, or both buy D+s (possibly both).

## A joint C+t budget or a joint D+s budget completes

Suppose first the C+t budget holds. Let \(Q=C+s+t\), with literal maximum head \(C+\max(s,t)\). Try \(S:F+i,\ T:G+j,\ I:D+v,\ J:Q\). Both sources on their gained receipts buy the literal C head by the C+t budget and old C+s, and every raw mark. I gains over F+i and buys the C head from its old payment of C+v, since v at I strictly exceeds both s,t. All other nonempty opponent heads are raw marks. J on Q buys them unless Q fails the greatest raw mark \(M_J=\max(C_J,D_J,F_J,G_J)\).

If Q fails \(M_J\), note \(C_J>G_J\): J strictly wants C+v above old G+j and J's own j price weakly dominates v. Since Q buys raw C, a maximizing mark for \(M_J>Q_J\) is either D or F. If D attains it, use \(S:Q,\ T:G+j,\ I:F+i,\ J:D+v\). If F attains it, use \(S:Q,\ T:G+j,\ I:D+v,\ J:F+i\). In either cut S on Q retains old C+s and pays all raw rival heads, T on its gained G+j pays H(Q) and all raw heads, I on either receipt retains old and pays H(Q) by C+v as above, and J receives a packet at least \(M_J>Q_J\), paying H(Q) and all raw heads. If D and F tie, either valid orientation can be taken.

Suppose instead the joint D+s budget holds. Let \(Q'=D+s+t\), and try \(S:F+i,\ T:G+j,\ I:Q',\ J:C+v\). Both gained sources pay H(Q') by D+s and old D+t, and all raw heads; J gains and pays H(Q') through its old D+v and \(v_J>\max(s_J,t_J)\). If I on Q' buys its biggest raw mark, done. Otherwise \(D_I>F_I\) from I's actual D+v desire and its own i price weakly dominating v, so a maximizing raw mark strictly above Q' is C or G. If C attains it, give \(S:F+i,\ T:Q',\ I:C+v,\ J:G+j\). If G attains it, give \(S:F+i,\ T:Q',\ I:G+j,\ J:C+v\). T on Q' retains D+t and pays all raw heads, S on its gain pays H(Q') and raw heads, J on either receipt retains old and buys H(Q') through D+v, and I's receipt pays the full max raw price and H(Q').

All displayed final layouts use each of s,t,i,j,v exactly once. EFX is checked at every physical one-good deletion: in each layout three singleton tails expose their raw marks, and the single double-tail packet exposes the mark plus its observer-dearer tail. Weak payment includes ties and zero prices. Together with the union-cycle reduction this exhausts the four-singles occupancy at any source count. It does not assert the 2+2 or 2+1+1 branches.