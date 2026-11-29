# A four-or-later pure payment always completes

Let A and B share the physical favorite \(x\), C favor physical \(y\), D favor physical \(z\), all distinct. Let \(L\) be the six pure labels. Prices are finite nonnegative additive and heads delete actual physical goods (including zero-price goods). Assume \(y_B\ge\max(z_B,\max_B L)\), and D's pure-two cap \(z_D\ge\operatorname{Top}_{2,D}(L)\). No Hall or four-pair obstruction is needed for this lemma.

Use four receipt thresholds \(f_A=x_A,f_B=y_B,f_C=y_C,f_D=z_D\), and define
\[
 k_i=\min\{k:\operatorname{Top}_{k,i}(L)>f_i\},
\]
with empty minimum \(+\infty\). If \(\min_i k_i\ge4\), complete literal EFX exists.

If every k is infinite, allocate \(A:x,B:L,C:y,D:z\): the three bare guards buy the pure head and no other head is nonzero. Otherwise let k be the least finite cardinality. If some A, B or C attains k, give it any strictly paid physical k-set in L. Send physical x as a **bare singleton** to the other shared row when a shared row wins, or to A when C wins. Physical y goes to C unless C won the pure block, in which case y goes to B. Give D its z. At most two pure goods remain; attach at most one to each of y,z. Each naked or padded anchor receipt pays the relevant row's threshold: in particular B holds either x or y when it is not the pure winner. All heads of the pure block have size k−1 and hence cost at most each other row's threshold. The padded anchors expose single atoms, and the x label is not exposed. An observer with its own favorite floor buys them; B buys them even from the y-floor by the stated B price order. The pure winner buys every exposed atom from its threshold for the same reasons.

It remains to handle D as the **only** row attaining the least cardinality. Form \(U\) initially from D's three greatest physical pure labels, and \(Z=\{z\}\). This is a scalar EFX cut at D: \(H_D(U)\le z_D\) by the D cap and \(H_D(Z)=0\). In descending D price order append the remaining three physical pure labels to whichever side has smaller whole value at D, breaking a tie in favor of U. Scalar EFX persists. Indeed each appended tail is a least-valued physical atom of its recipient, so its new deletion head is the recipient's old whole value, at most the other side's old receipt; the recipient itself only gains.

Since \(k_D=k\ge4\), U starts below or equal to z at D. By the order and tie rule it first strictly exceeds z after it has k goods. If k<6 the very next tail must be assigned to Z, so at the end Z has at most two pads and \(|U|\le k+1\) (when k=6, U has six goods and Z is bare). Thus A:x and C:y buy H(U) by their strictly larger values of k, and U's actual D receipt pays \(z_D\).

If A:x and C:y buy H(Z) also, freeze those two bare guards, give B its more valuable whole side U or Z, and give D the other scalar side. B needs no exposed outside floor. A and C paid both heads and D has the scalar cut.

Only k=4 permits a guard veto of H(Z): when Z has at most one pad it exposes at most one physical atom, which A and C can both buy from their favorite floors. In the veto case Z has two pads and U has exactly four pure goods. If A refuses H(Z), give A its expensive actual pair \(P\subset Z\), B \(x+t\) with \(t=Z-P\), C bare y, and D U. If C refuses instead, give C its expensive actual pair, B \(y+t\), A bare x, and D U. These exits do not require the other guard to have paid Z. The new pair owner buys U's pure three-head from its improved favorite floor. The other bare guard pays the same pure head from its existing strict cardinality bound. B pays that three-head and all exposed pair atoms from \(k_B>4\) and its y-or-x budget. D's strictly paid U receipt buys every exposed atom from its own favorite floor. No pure head grows in these recuts.

This exhausts the sole D case, proving the stated threshold result. In the high-B three-mandatory-label branch, after the separate shared-paid and C-paid pure triple exits, k_A,k_B,k_C are at least four (at B this uses its y-based pure-three cap). If D's greatest physical triple G has \(G_D\le z_D\), then k_D is also at least four and this theorem closes the instance.
