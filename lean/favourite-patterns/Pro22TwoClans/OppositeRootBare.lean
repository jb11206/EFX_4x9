import Pro22TwoClans.OppositeRootRepairs

/-!
# Full bare-debtor weak-C opposite-root exclusion

This module derives the old path, physical recut stock, actual two-clan
native labels, frozen receipt floors, and the remaining mixed-head
payment.  It covers the bare hard debtor J of the pinned weak-C
opposite-root proof.  The marked hard debtor is a separate branch.

                                                            
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

def oppositeBareTrial (chain : Bool) (C D F G x t p q : Good) : Agent → Finset Good :=
  if chain then ![{F,p},{C,x,t},{G},{D,q}]
  else ![{G},{C,x,t},{F,p},{D,q}]

/-- The direct and length-two opposite-root paths give disjoint, exact
eight-good trial stocks.  The old y is the released physical low. -/
theorem opposite_bare_trial_stock
    (chain : Bool) (C D F G x y t p q : Good) (X : Agent → Finset Good)
    (hXshape : X = ![{C,x,y},{D,t},{F,p},{G}])
    (hX : PartialCoreState {C,D,F,G} X)
    (hxB : x ∉ ({C,D,F,G} : Finset Good))
    (htB : t ∉ ({C,D,F,G} : Finset Good))
    (hpB : p ∉ ({C,D,F,G} : Finset Good))
    (hq : ∀ i, q ∉ X i) :
    PartialCoreState {C,D,F,G} (oppositeBareTrial chain C D F G x t p q) ∧
      physicalLoad (oppositeBareTrial chain C D F G x t p q) = 8 := by
  classical
  let b : Agent → Good := ![C,D,F,G]
  let e : Equiv.Perm Agent :=
    if chain then pathPerm 0 [2,3,1] else pathPerm 0 [3,1]
  let T : Agent → Finset Good :=
    if chain then ![{p},{x,t},∅,{q}] else ![∅,{x,t},{p},{q}]
  have hb (i : Agent) : b i ∈ ({C,D,F,G} : Finset Good) := by fin_cases i <;> simp [b]
  have hbX (i : Agent) : b i ∈ X i := by fin_cases i <;> simp [b,hXshape]
  have hinj := hX.cores_injective b hbX
  have hcover := hX.cores_cover b hb hbX
  have hqB := hX.free_not_core hq
  have hCx : C ≠ x := fun he => hxB (by simp [← he])
  have hCt : C ≠ t := fun he => htB (by simp [← he])
  have hFp : F ≠ p := fun he => hpB (by simp [← he])
  have hDq : D ≠ q := fun he => hqB (by simp [← he])
  have hxt : x ≠ t := by
    intro he
    exact Finset.disjoint_left.mp (hX.disjoint 0 1 (by decide))
      (show x ∈ X 0 by simp [hXshape]) (show x ∈ X 1 by simp [hXshape,he])
  have hxp : x ≠ p := by
    intro he
    exact Finset.disjoint_left.mp (hX.disjoint 0 2 (by decide))
      (show x ∈ X 0 by simp [hXshape]) (show x ∈ X 2 by simp [hXshape,he])
  have htp : t ≠ p := by
    intro he
    exact Finset.disjoint_left.mp (hX.disjoint 1 2 (by decide))
      (show t ∈ X 1 by simp [hXshape]) (show t ∈ X 2 by simp [hXshape,he])
  have hqx : q ≠ x := fun he => hq 0 (by simp [hXshape,he])
  have hqt : q ≠ t := fun he => hq 1 (by simp [hXshape,he])
  have hqp : q ≠ p := fun he => hq 2 (by simp [hXshape,he])
  have havoid (i : Agent) (g : Good) (hg : g ∈ T i) :
      g ∉ ({C,D,F,G} : Finset Good) := by
    cases chain <;> fin_cases i <;> simp_all [T] <;> aesop
  have hdis (i j : Agent) (hij : i ≠ j) : Disjoint (T i) (T j) := by
    cases chain <;> fin_cases i <;> fin_cases j <;>
      simp_all [T,hxt,hxp,htp,hqx,hqt,hqp,hxt.symm,hxp.symm,htp.symm,
        hqx.symm,hqt.symm,hqp.symm]
  have hnew := assemble_partial_core_state {C,D,F,G} (fun i => b (e i)) T
    (fun i => hb (e i)) (hinj.comp e.injective)
    (fun g hg => by
      obtain ⟨i,hi⟩ := hcover g hg
      exact ⟨e.symm i,by simpa using hi⟩)
    havoid hdis
  have heq : oppositeBareTrial chain C D F G x t p q =
      fun i => insert (b (e i)) (T i) := by
    funext i
    cases chain <;> fin_cases i <;> simp [oppositeBareTrial,b,e,T,pathPerm,Equiv.swap_apply_def]
  refine ⟨by rw [heq]; exact hnew,?_⟩
  cases chain <;>
    simp [physicalLoad,oppositeBareTrial,Fin.sum_univ_four,hCx,hCt,hxt,hFp,hDq]

theorem pureGoods_eq_of_two_actual_natives
    (a b k G : Good) (hk : k = a ∨ k = b) (hG : G = a ∨ G = b) (hkG : k ≠ G) :
    pureGoods k G = pureGoods a b := by
  rcases hk with hk | hk <;> rcases hG with hG | hG
  · exact False.elim (hkG (hk.trans hG.symm))
  · rw [hk,hG]
  · rw [hk,hG]
    ext g
    simp [pureGoods,or_comm]
  · exact False.elim (hkG (hk.trans hG.symm))

/-- All bare-hard-debtor weak-C opposite-root states are excluded under
the globally intersecting actual paid graph.  Every needed path and
native-floor fact is derived from the stated old source configuration.
The free q, both old pads, all core deletions, and observer-zero goods
are physical labels throughout.

The hypothesis `hquoteT` is the actual mixed C+x+q quote at the opposite
root T.  Its source normalization is the weak-C branch entrance, not an
unfinished EFX existence theorem.
-/
theorem no_bare_weak_C_opposite_root
    (v : Valuation) (hn : Nonnegative v) (native : Agent → Good)
    (a b : Good) (hab : a ≠ b)
    (hchoice : ∀ i, native i = a ∨ native i = b)
    (hcardA : ((Finset.univ : Finset Agent).filter (fun i => native i = a)).card = 2)
    (hcardB : ((Finset.univ : Finset Agent).filter (fun i => native i = b)).card = 2)
    (hstrict : ∀ i g, g ≠ native i → v i g < v i (native i))
    (hinter : ∀ U ∈ paidSupport v native (pureGoods a b),
      ∀ V ∈ paidSupport v native (pureGoods a b), ∃ g, g ∈ U ∧ g ∈ V)
    (C D F G x y t p q : Good) (hxy : x ≠ y)
    (hcore : ∀ i, native i ∈ ({C,D,F,G} : Finset Good))
    (hlo : ∀ l ∈ ({x,y,t,p,q} : Finset Good), l ∉ ({C,D,F,G} : Finset Good))
    (z : Agent → ℝ) (hz : ∀ i, 0 ≤ z i)
    (X : Agent → Finset Good)
    (hXshape : X = ![{C,x,y},{D,t},{F,p},{G}])
    (lower : Agent → ℝ)
    (hm : CoreBoundedMaximum (coreShift v {C,D,F,G} z) {C,D,F,G} lower 8 X)
    (hq : ∀ i, q ∉ X i)
    (hsourceS : SeedSource (coreShift v {C,D,F,G} z) X 0)
    (hsourceT : SeedSource (coreShift v {C,D,F,G} z) X 1)
    (honly : ∀ s, SeedSource (coreShift v {C,D,F,G} z) X s → s = 0 ∨ s = 1)
    (hpremium : ∀ i c, c ∈ ({C,D,F,G} : Finset Good) →
      ∀ l, l ∉ ({C,D,F,G} : Finset Good) →
        coreShift v {C,D,F,G} z i l ≤ coreShift v {C,D,F,G} z i c)
    (hquoteT : value (coreShift v {C,D,F,G} z) 1 (X 1) <
      coreShift v {C,D,F,G} z 1 C + coreShift v {C,D,F,G} z 1 x +
        coreShift v {C,D,F,G} z 1 q)
    (hhardJ : value (coreShift v {C,D,F,G} z) 3 (X 3) <
      coreShift v {C,D,F,G} z 3 D + coreShift v {C,D,F,G} z 3 q) : False := by
  classical
  let B : Finset Good := {C,D,F,G}
  let w := coreShift v B z
  have hxB : x ∉ B := hlo x (by simp)
  have hyB : y ∉ B := hlo y (by simp)
  have htB : t ∉ B := hlo t (by simp)
  have hpB : p ∉ B := hlo p (by simp)
  have hqB : q ∉ B := hm.eligible.1.free_not_core hq
  have hCx : C ≠ x := fun he => hxB (by simp [B,← he])
  have hCy : C ≠ y := fun he => hyB (by simp [B,← he])
  have hDt : D ≠ t := fun he => htB (by simp [B,← he])
  have hDq : D ≠ q := fun he => hqB (by simp [B,← he])
  have hTqt : w 1 q ≤ w 1 t := hm.single_pad_ge_free hpremium 1 D t q
    (by simp [B]) htB (by simp [hXshape]) hq
  have hnoT : ¬ Relation.ReflTransGen (StrictWholeEnvy w X) 1 3 := by
    apply hm.no_reachable_single_quote hpremium 1 3 D t q
      (by simp [B]) htB (by simp [hXshape]) hq
    simpa [value,hDq,w,B] using hhardJ
  have hreach : Relation.ReflTransGen (StrictWholeEnvy w X) 0 3 := by
    obtain ⟨s,hs,hr⟩ := hm.some_source_reaches 3
    rcases honly s hs with rfl | rfl
    · exact hr
    · exact False.elim (hnoT hr)
  have hpath := two_source_reach_three (StrictWholeEnvy w X) hsourceS hsourceT
    (lt_irrefl _) hreach
  have rawArrow (i j : Agent) (he : StrictWholeEnvy w X i j) :
      value v i (X i) < value v i (X j) := by
    change value w i (X i) < value w i (X j) at he
    rw [coreShift_value v B z i (X i) (hm.eligible.1.cores i),
      coreShift_value v B z i (X j) (hm.eligible.1.cores j)] at he
    linarith
  have rawPath : value v 0 (X 0) < v 0 G ∨
      (value v 0 (X 0) < value v 0 ({F,p} : Finset Good) ∧ value v 2 (X 2) < v 2 G) := by
    rcases hpath with h | h
    · exact Or.inl (by simpa [hXshape,value] using rawArrow 0 3 h)
    · exact Or.inr ⟨by simpa [hXshape] using rawArrow 0 2 h.1,
        by simpa [hXshape,value] using rawArrow 2 3 h.2⟩
  have hbudget := opposite_old_active_budgets v hn z C D F G x y t p X hXshape
    hm.eligible.1.cores hm.eligible.2.1 hxB htB hpB
  obtain ⟨k,hk,hNativeT,hNativeJ,hgeometry⟩ := bare_opposite_path_native_geometry
    v native a b hab hchoice hcardA hcardB hstrict C D F G x y t p X hXshape hcore hbudget rawPath
  let names : Agent → Good := ![C,D,F,G]
  have hnames (i : Agent) : names i ∈ X i := by fin_cases i <;> simp [names,hXshape]
  have hinj := hm.eligible.1.cores_injective names hnames
  have hCG : C ≠ G := fun he => (by decide : (0 : Agent) ≠ 3)
    (hinj (by simpa [names] using he))
  have hDG : D ≠ G := fun he => (by decide : (1 : Agent) ≠ 3)
    (hinj (by simpa [names] using he))
  have hFG : F ≠ G := fun he => (by decide : (2 : Agent) ≠ 3)
    (hinj (by simpa [names] using he))
  have hkG : k ≠ G := by
    rcases hk with rfl | rfl | rfl
    · exact hCG
    · exact hDG
    · exact hFG
  have hL : pureGoods k G = pureGoods a b := pureGoods_eq_of_two_actual_natives a b k G
    (by simpa [hNativeT] using hchoice 1) (by simpa [hNativeJ] using hchoice 3) hkG
  have hinter' : ∀ U ∈ paidSupport v native (pureGoods k G),
      ∀ V ∈ paidSupport v native (pureGoods k G), ∃ g, g ∈ U ∧ g ∈ V := by
    simpa [hL] using hinter
  have hsourceC (i : Agent) : w i C + w i x + w i y ≤ value w i (X i) := by
    have hh : value w i (X 0) ≤ value w i (X i) := le_of_not_gt (hsourceS i)
    simpa [hXshape,value,hCx,hCy,hxy,add_assoc] using hh
  have hsourceD (i : Agent) : w i D + w i t ≤ value w i (X i) := by
    have hh : value w i (X 1) ≤ value w i (X i) := le_of_not_gt (hsourceT i)
    simpa [hXshape,value,hDt] using hh
  have shiftGain (i j : Agent) (hh : value v i (X i) ≤ value v i (X j)) :
      value w i (X i) ≤ value w i (X j) := by
    rw [coreShift_value v B z i (X i) (hm.eligible.1.cores i),
      coreShift_value v B z i (X j) (hm.eligible.1.cores j)]
    linarith
  rcases hgeometry with hdirect | hchain
  · let Y := oppositeBareTrial false C D F G x t p q
    have hstock := (opposite_bare_trial_stock false C D F G x y t p q X hXshape
      hm.eligible.1 hxB htB hpB hq).1
    have hg0 : value w 0 (X 0) ≤ value w 0 ({G} : Finset Good) := by
      have hh := shiftGain 0 3 (by simpa [hXshape,value] using hdirect.1.le)
      simpa [hXshape] using hh
    have hg2 : value w 2 (X 2) ≤ value w 2 ({F,p} : Finset Good) := by simp [hXshape]
    exact no_weak_C_opposite_root_bare_trial v hn z hz C D F G x y t p q k native
      hNativeT hNativeJ hk hinter' hlo X hXshape lower hm {G} {F,p}
      (Or.inl ⟨rfl,rfl,hdirect.2.1,hdirect.2.2.1,hdirect.2.2.2⟩)
      Y (by simp [Y,oppositeBareTrial]) hstock hg0 hg2 hsourceC hsourceD hquoteT hTqt hhardJ hpremium
  · let Y := oppositeBareTrial true C D F G x t p q
    have hstock := (opposite_bare_trial_stock true C D F G x y t p q X hXshape
      hm.eligible.1 hxB htB hpB hq).1
    have hg0 : value w 0 (X 0) ≤ value w 0 ({F,p} : Finset Good) := by
      have hh := shiftGain 0 2 (by simpa [hXshape] using hchain.1.le)
      simpa [hXshape] using hh
    have hg2 : value w 2 (X 2) ≤ value w 2 ({G} : Finset Good) := by
      have hh := shiftGain 2 3 (by simpa [hXshape,value] using hchain.2.1.le)
      simpa [hXshape] using hh
    exact no_weak_C_opposite_root_bare_trial v hn z hz C D F G x y t p q k native
      hNativeT hNativeJ hk hinter' hlo X hXshape lower hm {F,p} {G}
      (Or.inr ⟨rfl,rfl,hchain.2.2.1,hchain.2.2.2.1,hchain.2.2.2.2⟩)
      Y (by simp [Y,oppositeBareTrial]) hstock hg0 hg2 hsourceC hsourceD hquoteT hTqt hhardJ hpremium

end Pro22TwoClans
