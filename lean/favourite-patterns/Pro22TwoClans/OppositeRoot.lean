import Pro22TwoClans.ScalarTransfer
import Pro22TwoClans.PureRecuts

/-!
# Opposite-root weak-C repair: marked debtor, all old rows buy D+y

This is the indicated subcase of the pinned
two-clans-two-scalar-sources-weak-c-opposite-root.md
at 21ec19824fc1bc2f7b8c2d1597c4aaee30ecfc24.

Rows are S=0, T=1, A=I=2, J=3. The frozen pair F+p and singleton G
may occupy rows 0 and 3 in either physical path orientation.
The theorem derives complete literal EFX from explicit price inequalities.
It does not assume the new allocation is EFX, nor claim the other
opposite-root cases have been proved.

UNCHECKED SOURCE: no Lean runtime was available for a pinned replay.
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

private theorem opposite_triple_value (w : Valuation) (i : Agent)
    (c u q : Good) (hcu : c ≠ u) (hcq : c ≠ q) (huq : u ≠ q) :
    value w i ({c,u,q} : Finset Good) = w i c + w i u + w i q := by
  simp [value, hcu, hcq, huq, add_assoc]

/-- Both mixed heads buy the low-low physical head whenever the indicated
scalar core dominates the second low. No low-price positivity is required. -/
theorem opposite_triple_heads (w : Valuation) (i : Agent)
    (c u q : Good) (hcu : c ≠ u) (hcq : c ≠ q) (huq : u ≠ q)
    (floor : ℝ) (hq : w i q ≤ w i c)
    (huPay : w i c + w i u ≤ floor)
    (hqPay : w i c + w i q ≤ floor) :
    ∀ g ∈ ({c,u,q} : Finset Good),
      value w i (({c,u,q} : Finset Good).erase g) ≤ floor := by
  intro g hg
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with hgc | hgu | hgq
  · rw [hgc, Finset.erase_insert (by simp [hcu,hcq])]
    have hh : w i u + w i q ≤ floor := by linarith
    simpa [value,huq] using hh
  · rw [hgu, Finset.erase_insert_of_ne hcu, Finset.erase_insert (by simp [huq])]
    simpa [value,hcq] using hqPay
  · rw [hgq, Finset.erase_insert_of_ne hcq, Finset.erase_insert_of_ne huq, Finset.erase_singleton]
    simpa [value,hcu] using huPay

theorem opposite_pair_heads (w : Valuation) (i : Agent)
    (F p : Good) (hFp : F ≠ p) (floor : ℝ)
    (hp : w i p ≤ w i F) (hF : w i F ≤ floor) :
    ∀ g ∈ ({F,p} : Finset Good),
      value w i (({F,p} : Finset Good).erase g) ≤ floor := by
  intro g hg
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl
  · simpa [value, hFp, hFp.symm] using hp.trans hF
  · simpa [value, hFp, hFp.symm] using hF

theorem opposite_four_packets
    (w : Valuation) (hn : Nonnegative w) (W Z : Finset Good)
    (F p G : Good) (hFp : F ≠ p) (hFpPrice : ∀ i, w i p ≤ w i F)
    (Y : Agent → Finset Good)
    (hblocks : ∀ i, Y i = W ∨ Y i = Z ∨ Y i = {F,p} ∨ Y i = {G})
    (hW : ∀ i g, g ∈ W → value w i (W.erase g) ≤ value w i (Y i))
    (hZ : ∀ i g, g ∈ Z → value w i (Z.erase g) ≤ value w i (Y i))
    (hF : ∀ i, w i F ≤ value w i (Y i)) : LiteralEFX w Y := by
  intro i j g hg
  rcases hblocks j with h | h | h | h
  · rw [h] at hg ⊢
    exact hW i g hg
  · rw [h] at hg ⊢
    exact hZ i g hg
  · rw [h] at hg ⊢
    exact opposite_pair_heads w i F p hFp (value w i (Y i)) (hFpPrice i) (hF i) g hg
  · rw [h] at hg ⊢
    have hgg : g = G := Finset.mem_singleton.mp hg
    subst g
    simpa using value_nonnegative w hn i (Y i)

/-- The marked-debtor all-D+y opposite-root repair.

The stock hypotheses say only which physical goods are assigned and which
physical core each packet contains. Source/head budgets are literal scalar
inequalities at the old state. No EFX hypothesis about the new state is an input.

Here q is the formerly free physical low. A=2 chooses between
W=C+x+q and Z=D+t+y; T=1 gets the other. The old F+p and G packets
are delivered intact to rows 0 and 3 along either possible S-to-A path. -/
theorem complete_scalar_of_opposite_root_marked_all_dy
    (w : Valuation) (hn : Nonnegative w)
    (C D F G x y t p q : Good)
    (hCx : C ≠ x) (hCq : C ≠ q) (hxq : x ≠ q)
    (hDt : D ≠ t) (hDy : D ≠ y) (hty : t ≠ y) (hFp : F ≠ p)
    (old : Agent → Finset Good)
    (hold : old = ![{C,x,y},{D,t},{F,p},{G}])
    (R0 R3 : Finset Good)
    (hshape : (R0 = {F,p} ∧ R3 = {G}) ∨ (R0 = {G} ∧ R3 = {F,p}))
    (hstock : Complete (![R0,{C,x,q},{D,t,y},R3] : Agent → Finset Good))
    (hcores : oneCore {C,D,F,G} (![R0,{C,x,q},{D,t,y},R3]))
    (hCpremium : ∀ i, w i q ≤ w i C)
    (hDpremium : ∀ i, w i y ≤ w i D)
    (hFpremium : ∀ i, w i p ≤ w i F)
    (hsourceC : ∀ i, w i C + w i x + w i y ≤ value w i (old i))
    (hsourceD : ∀ i, w i D + w i t ≤ value w i (old i))
    (hweakC : ∀ i, w i C + w i q ≤ value w i (old i))
    (hallDy : ∀ i, w i D + w i y ≤ value w i (old i))
    (hrawF : ∀ i, w i F ≤ value w i (old i))
    (hquoteT : w 1 D + w 1 t < w 1 C + w 1 x + w 1 q)
    (hTyq : w 1 y < w 1 q) (hTqt : w 1 q ≤ w 1 t)
    (hquoteA : w 2 F + w 2 p < w 2 D + w 2 q)
    (hAqp : w 2 q ≤ w 2 p)
    (hgain0 : value w 0 (old 0) ≤ value w 0 R0)
    (hgain3 : value w 3 (old 3) ≤ value w 3 R3) :
    ∃ Y : Agent → Finset Good,
      Complete Y ∧ LiteralEFX w Y ∧ oneCore {C,D,F,G} Y := by
  classical
  let W : Finset Good := {C,x,q}
  let Z : Finset Good := {D,t,y}
  have hWval (i : Agent) : value w i W = w i C + w i x + w i q :=
    opposite_triple_value w i C x q hCx hCq hxq
  have hZval (i : Agent) : value w i Z = w i D + w i t + w i y :=
    opposite_triple_value w i D t y hDt hDy hty
  have hOldT : value w 1 (old 1) = w 1 D + w 1 t := by
    simp [hold, value, hDt]
  have hDF : w 2 F < w 2 D := by linarith
  have hFZ : w 2 F ≤ value w 2 Z := by
    rw [hZval]
    linarith [hn 2 t, hn 2 y]
  have hTgainW : value w 1 (old 1) < value w 1 W := by
    rw [hOldT, hWval]
    exact hquoteT
  have hTkeepZ : value w 1 (old 1) ≤ value w 1 Z := by
    rw [hOldT, hZval]
    linarith [hn 1 y]
  have oldW (i : Agent) :
      ∀ g ∈ W, value w i (W.erase g) ≤ value w i (old i) := by
    apply opposite_triple_heads w i C x q hCx hCq hxq _ (hCpremium i)
    · linarith [hsourceC i, hn i y]
    · exact hweakC i
  have oldZ (i : Agent) :
      ∀ g ∈ Z, value w i (Z.erase g) ≤ value w i (old i) := by
    exact opposite_triple_heads w i D t y hDt hDy hty _ (hDpremium i)
      (hsourceD i) (hallDy i)
  have tZ :
      ∀ g ∈ Z, value w 1 (Z.erase g) ≤ value w 1 (old 1) := by
    apply opposite_triple_heads w 1 D t y hDt hDy hty _ (hDpremium 1)
    · exact hOldT.symm.le
    · rw [hOldT]
      linarith
  have hR0 : R0 = {F,p} ∨ R0 = {G} := by
    rcases hshape with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have hR3 : R3 = {F,p} ∨ R3 = {G} := by
    rcases hshape with h | h
    · exact Or.inr h.2
    · exact Or.inl h.2
  by_cases hchoose : value w 2 W ≤ value w 2 Z
  · let Y : Agent → Finset Good := ![R0,W,Z,R3]
    refine ⟨Y,hstock,?_,hcores⟩
    apply opposite_four_packets w hn W Z F p G hFp hFpremium Y
    · intro i
      fin_cases i
      · rcases hR0 with h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rcases hR3 with h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
    · intro i g hg
      fin_cases i
      · exact (oldW 0 g hg).trans hgain0
      · exact value_erase_le w hn 1 W g hg
      · exact (value_erase_le w hn 2 W g hg).trans hchoose
      · exact (oldW 3 g hg).trans hgain3
    · intro i g hg
      fin_cases i
      · exact (oldZ 0 g hg).trans hgain0
      · exact (tZ g hg).trans hTgainW.le
      · exact value_erase_le w hn 2 Z g hg
      · exact (oldZ 3 g hg).trans hgain3
    · intro i
      fin_cases i
      · exact (hrawF 0).trans hgain0
      · exact (hrawF 1).trans hTgainW.le
      · exact hFZ
      · exact (hrawF 3).trans hgain3
  · have hreverse : value w 2 Z ≤ value w 2 W := (lt_of_not_ge hchoose).le
    let Y0 : Agent → Finset Good := ![R0,W,Z,R3]
    let Y : Agent → Finset Good := ![R0,Z,W,R3]
    have heq : Y = (fun i => Y0 (Equiv.swap 1 2 i)) := by
      funext i
      fin_cases i <;> simp [Y, Y0, Equiv.swap_apply_def]
    have hcomplete : Complete Y := by
      rw [heq]
      exact complete_row_permutation hstock (Equiv.swap 1 2)
    have hone : oneCore {C,D,F,G} Y := by
      rw [heq]
      exact fun i => hcores (Equiv.swap 1 2 i)
    refine ⟨Y,hcomplete,?_,hone⟩
    apply opposite_four_packets w hn W Z F p G hFp hFpremium Y
    · intro i
      fin_cases i
      · rcases hR0 with h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · rcases hR3 with h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
    · intro i g hg
      fin_cases i
      · exact (oldW 0 g hg).trans hgain0
      · exact (oldW 1 g hg).trans hTkeepZ
      · exact value_erase_le w hn 2 W g hg
      · exact (oldW 3 g hg).trans hgain3
    · intro i g hg
      fin_cases i
      · exact (oldZ 0 g hg).trans hgain0
      · exact value_erase_le w hn 1 Z g hg
      · exact (value_erase_le w hn 2 Z g hg).trans hreverse
      · exact (oldZ 3 g hg).trans hgain3
    · intro i
      fin_cases i
      · exact (hrawF 0).trans hgain0
      · exact (hrawF 1).trans hTkeepZ
      · exact hFZ.trans hreverse
      · exact (hrawF 3).trans hgain3

end Pro22TwoClans

