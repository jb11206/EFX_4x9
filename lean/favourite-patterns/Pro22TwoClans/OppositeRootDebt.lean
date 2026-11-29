import Pro22TwoClans.OppositeRootMarked

/-!
# Marked hard debtor with an old D+y debt

The debt is forced to bare J, the old arrows S-to-I and T-to-J are
forced, and the original two-clan paid graph pays the only new C+t head
or contradicts itself.  The trial has four used lows and strictly
improves the old scalar maximum.

                                                            
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

theorem opposite_marked_debt_stock
    (C D F G x y t p q : Good)
    (h : ScalarInventory {C,D,F,G} (![C,D,F,G] : Agent → Good)
      (![x,y,t,p,q] : Fin 5 → Good)) :
    PartialCoreState {C,D,F,G} (![{F,p},{C,x,t},{D,q},{G}] : Agent → Finset Good) ∧
      physicalLoad (![{F,p},{C,x,t},{D,q},{G}] : Agent → Finset Good) = 8 := by
  let e := pathPerm 0 [2,1]
  let K : Agent → Finset (Fin 5) := ![{3},{0,2},{4},∅]
  have hd : ∀ i j, i ≠ j → Disjoint (K i) (K j) := by decide
  have hc : (∑ i : Agent, (K i).card) = 4 := by decide
  have heq : (![{F,p},{C,x,t},{D,q},{G}] : Agent → Finset Good) =
      scalarLayout (![C,D,F,G] : Agent → Good) (![x,y,t,p,q] : Fin 5 → Good) e K := by
    funext i
    fin_cases i <;> simp (disch := decide) [scalarLayout,e,K,pathPerm,Equiv.swap_apply_def]
  rw [heq]
  exact ⟨h.layout e K hd,by rw [h.layout_load,hc]⟩

theorem no_marked_opposite_root_dy_debt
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
    (hweakC : ∀ i, coreShift v {C,D,F,G} z i C + coreShift v {C,D,F,G} z i q ≤
      value (coreShift v {C,D,F,G} z) i (X i))
    (hquoteT : value (coreShift v {C,D,F,G} z) 1 (X 1) <
      coreShift v {C,D,F,G} z 1 C + coreShift v {C,D,F,G} z 1 x +
        coreShift v {C,D,F,G} z 1 q)
    (hhardI : value (coreShift v {C,D,F,G} z) 2 (X 2) <
      coreShift v {C,D,F,G} z 2 D + coreShift v {C,D,F,G} z 2 q)
    (hdebt : ∃ i, value (coreShift v {C,D,F,G} z) i (X i) <
      coreShift v {C,D,F,G} z i D + coreShift v {C,D,F,G} z i y) : False := by
  classical
  let B : Finset Good := {C,D,F,G}
  let w := coreShift v B z
  have hnn : Nonnegative w := coreShift_nonnegative v hn B z hz
  have hxB : x ∉ B := hlo x (by simp)
  have hyB : y ∉ B := hlo y (by simp)
  have htB : t ∉ B := hlo t (by simp)
  have hpB : p ∉ B := hlo p (by simp)
  have hqB : q ∉ B := hm.eligible.1.free_not_core hq
  have hCB : C ∈ B := by simp [B]
  have hDB : D ∈ B := by simp [B]
  have hFB : F ∈ B := by simp [B]
  have hGB : G ∈ B := by simp [B]
  have hCx : C ≠ x := fun he => hxB (he ▸ hCB)
  have hCy : C ≠ y := fun he => hyB (he ▸ hCB)
  have hCt : C ≠ t := fun he => htB (he ▸ hCB)
  have hDt : D ≠ t := fun he => htB (he ▸ hDB)
  have hDy : D ≠ y := fun he => hyB (he ▸ hDB)
  have hDq : D ≠ q := fun he => hqB (he ▸ hDB)
  have hFp : F ≠ p := fun he => hpB (he ▸ hFB)
  have hinv := scalar_inventory_of_double_single_single C D F G x y t p q hxy X hXshape
    hm.eligible.1 hlo hq
  have hxt : x ≠ t := fun he => (by decide : (0 : Fin 5) ≠ 2)
    (hinv.lowInjective (by simpa using he))
  have hty : t ≠ y := fun he => (by decide : (2 : Fin 5) ≠ 1)
    (hinv.lowInjective (by simpa using he))
  have hCD : C ≠ D := fun he => (by decide : (0 : Agent) ≠ 1)
    (hinv.coreInjective (by simpa using he))
  have hCF : C ≠ F := fun he => (by decide : (0 : Agent) ≠ 2)
    (hinv.coreInjective (by simpa using he))
  have hCG : C ≠ G := fun he => (by decide : (0 : Agent) ≠ 3)
    (hinv.coreInjective (by simpa using he))
  have hDF : D ≠ F := fun he => (by decide : (1 : Agent) ≠ 2)
    (hinv.coreInjective (by simpa using he))
  have hDG : D ≠ G := fun he => (by decide : (1 : Agent) ≠ 3)
    (hinv.coreInjective (by simpa using he))
  have hFG : F ≠ G := fun he => (by decide : (2 : Agent) ≠ 3)
    (hinv.coreInjective (by simpa using he))
  have hTqt : w 1 q ≤ w 1 t := hm.single_pad_ge_free hpremium 1 D t q
    (by simp [B]) htB (by simp [hXshape]) hq
  have hsourceC (i : Agent) : w i C + w i x + w i y ≤ value w i (X i) := by
    have hh : value w i (X 0) ≤ value w i (X i) := le_of_not_gt (hsourceS i)
    simpa [hXshape,value,hCx,hCy,hxy,add_assoc] using hh
  have hsourceD (i : Agent) : w i D + w i t ≤ value w i (X i) := by
    have hh : value w i (X 1) ≤ value w i (X i) := le_of_not_gt (hsourceT i)
    simpa [hXshape,value,hDt] using hh
  have hTyq : w 1 y < w 1 q := by
    change value w 1 (X 1) < w 1 C + w 1 x + w 1 q at hquoteT
    linarith [hsourceC 1]
  have hDyT : w 1 D + w 1 y ≤ value w 1 (X 1) := by
    have hh := hsourceD 1
    linarith
  have hnoTI : ¬ Relation.ReflTransGen (StrictWholeEnvy w X) 1 2 := by
    apply hm.no_reachable_single_quote hpremium 1 2 D t q
      (by simp [B]) htB (by simp [hXshape]) hq
    simpa [value,hDq,w,B] using hhardI
  have hreachI : Relation.ReflTransGen (StrictWholeEnvy w X) 0 2 := by
    obtain ⟨s,hs,hr⟩ := hm.some_source_reaches 2
    rcases honly s hs with rfl | rfl
    · exact hr
    · exact False.elim (hnoTI hr)
  have dyPaid (i : Agent) (hr : Relation.ReflTransGen (StrictWholeEnvy w X) 0 i) :
      w i D + w i y ≤ value w i (X i) :=
    hm.opposite_root_dy_paid_on_S_reach C D F G x y t p q hxy hnn hXshape hlo hq
      hsourceS hsourceT hpremium hweakC hquoteT i hr
  have hbadJ : value w 3 (X 3) < w 3 D + w 3 y := by
    obtain ⟨i,hi⟩ := hdebt
    change value w i (X i) < w i D + w i y at hi
    fin_cases i
    · exact False.elim ((not_lt_of_ge (dyPaid 0 Relation.ReflTransGen.refl)) hi)
    · exact False.elim ((not_lt_of_ge hDyT) hi)
    · exact False.elim ((not_lt_of_ge (dyPaid 2 hreachI)) hi)
    · exact hi
  have hnoSJ : ¬ Relation.ReflTransGen (StrictWholeEnvy w X) 0 3 :=
    fun hr => (not_lt_of_ge (dyPaid 3 hr)) hbadJ
  have hreachJ : Relation.ReflTransGen (StrictWholeEnvy w X) 1 3 := by
    obtain ⟨s,hs,hr⟩ := hm.some_source_reaches 3
    rcases honly s hs with rfl | rfl
    · exact False.elim (hnoSJ hr)
    · exact hr
  have hTarrow : StrictWholeEnvy w X 1 3 := by
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hreachJ with he | hr
    · exact False.elim ((by decide : (3 : Agent) ≠ 1) he)
    · cases hr with
      | single he => exact he
      | @tail j _ hr he =>
        fin_cases j
        · have hh := source_reachable_only_itself w X 1 0 hsourceS hr.to_reflTransGen
          exact False.elim ((by decide : (1 : Agent) ≠ 0) hh)
        · exact he
        · exact False.elim (hnoTI hr.to_reflTransGen)
        · exact False.elim ((lt_irrefl _) he)
  have hSarrow : StrictWholeEnvy w X 0 2 := by
    rcases two_source_reach_two (StrictWholeEnvy w X) hsourceS hsourceT
        (lt_irrefl _) hreachI with h | h
    · exact h
    · exact False.elim (hnoSJ (Relation.ReflTransGen.single h.1))
  have rawArrow (i j : Agent) (he : StrictWholeEnvy w X i j) :
      value v i (X i) < value v i (X j) := by
    change value w i (X i) < value w i (X j) at he
    rw [coreShift_value v B z i (X i) (hm.eligible.1.cores i),
      coreShift_value v B z i (X j) (hm.eligible.1.cores j)] at he
    linarith
  have hbudget := opposite_old_active_budgets v hn z C D F G x y t p X hXshape
    hm.eligible.1.cores hm.eligible.2.1 hxB htB hpB
  obtain ⟨k,hk,hkG,hNativeS,hNativeI,hNativeT,hNativeJ,hFpPaid⟩ :=
    marked_direct_native_geometry v native a b hchoice hcardA hcardB hstrict
      C D F G x y t p X hXshape hcore hbudget
      (by simpa [hXshape,value] using rawArrow 1 3 hTarrow)
  have hL := pureGoods_eq_of_two_actual_natives a b k G
    (by simpa [hNativeS] using hchoice 0) (by simpa [hNativeJ] using hchoice 3) hkG
  have hinter' : ∀ U ∈ paidSupport v native (pureGoods k G),
      ∀ V ∈ paidSupport v native (pureGoods k G), ∃ g, g ∈ U ∧ g ∈ V := by
    simpa [hL] using hinter
  let Y : Agent → Finset Good := ![{F,p},{C,x,t},{D,q},{G}]
  obtain ⟨hY,hsize⟩ := opposite_marked_debt_stock C D F G x y t p q hinv
  have hgainT : value w 1 (X 1) < value w 1 (Y 1) := by
    have hv : value w 1 (Y 1) = w 1 C + w 1 x + w 1 t := by
      simp [Y,value,hCx,hCt,hxt,add_assoc]
    rw [hv]
    change value w 1 (X 1) < w 1 C + w 1 x + w 1 q at hquoteT
    linarith
  have hgains (i : Agent) : value w i (X i) ≤ value w i (Y i) := by
    fin_cases i
    · simpa [hXshape,Y] using hSarrow.le
    · exact hgainT.le
    · simpa [Y,value,hDq,w,B] using hhardI.le
    · simp [Y,hXshape]
  have rawGain (i : Agent) : value v i (X i) ≤ value v i (Y i) := by
    have hh := hgains i
    rw [coreShift_value v B z i (X i) (hm.eligible.1.cores i),
      coreShift_value v B z i (Y i) (hY.cores i)] at hh
    linarith
  have hfloor (i : Agent) (hi : i ≠ 1) : v i (native i) ≤ value v i (Y i) := by
    have hkMem : k ∈ ({C,D,F} : Finset Good) := by
      simpa only [Finset.mem_insert,Finset.mem_singleton] using hk
    fin_cases i
    · simpa [hNativeS] using (hbudget 0 k hkMem).trans (rawGain 0)
    · exact False.elim (hi rfl)
    · simpa [hNativeI] using (hbudget 2 k hkMem).trans (rawGain 2)
    · simp [Y,hNativeJ,value]
  have hJdy : v 3 G < value v 3 ({D,y} : Finset Good) := by
    have hh := hbadJ
    have hh' : v 3 G < v 3 D + v 3 y := by
      simp [w,B,hXshape,value,coreShift,hyB] at hh
      linarith
    simpa [value,hDy] using hh'
  have purePair (c r s l : Good) (hcr : c ≠ r) (hcs : c ≠ s)
      (hr : r ∈ B) (hs : s ∈ B) (hl : l ∉ B) :
      ({c,l} : Finset Good) ⊆ pureGoods r s := by
    intro g hg
    simp only [Finset.mem_insert,Finset.mem_singleton] at hg
    rcases hg with hg | hg
    · rw [hg]
      exact mem_pureGoods.mpr ⟨hcr,hcs⟩
    · rw [hg]
      exact outside_cores_mem_pure B r s l hr hs hl
  have hFpDy : Disjoint ({F,p} : Finset Good) ({D,y} : Finset Good) := by
    apply Finset.disjoint_left.mpr
    intro g hg hh
    have hgi : g ∈ X 2 := by simpa [hXshape] using hg
    simp only [Finset.mem_insert,Finset.mem_singleton] at hh
    rcases hh with rfl | rfl
    · exact Finset.disjoint_left.mp (hm.eligible.1.disjoint 2 1 (by decide)) hgi (by simp [hXshape])
    · exact Finset.disjoint_left.mp (hm.eligible.1.disjoint 2 0 (by decide)) hgi (by simp [hXshape])
  have hCtFp : Disjoint ({C,t} : Finset Good) ({F,p} : Finset Good) := by
    apply Finset.disjoint_left.mpr
    intro g hg hh
    have hg1 : g ∈ Y 1 := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hg
      rcases hg with rfl | rfl <;> simp [Y]
    exact Finset.disjoint_left.mp (hY.disjoint 1 0 (by decide)) hg1 (by simpa [Y] using hh)
  have hCtDy : Disjoint ({C,t} : Finset Good) ({D,y} : Finset Good) := by
    simp [Finset.disjoint_insert_left,Finset.disjoint_singleton_left,hCD.symm,hCy.symm,hDt,hty.symm]
  have finish (hCtgate : ∀ i, i ≠ 1 → w i C + w i t ≤ value w i (Y i)) : False := by
    have hCxold (i : Agent) : w i C + w i x ≤ value w i (X i) := by
      linarith [hsourceC i,hnn i y]
    have hDold (i : Agent) : w i D ≤ value w i (X i) := by
      linarith [hsourceD i,hnn i t]
    have hFold (i : Agent) : w i F ≤ value w i (X i) := by
      have hh := hm.eligible.2.1 i 2 p (by simp [hXshape])
      simpa [hXshape,value,hFp,hFp.symm,w,B] using hh
    have hblocks (j : Agent) : Y j = {C,x,t} ∨ Y j = {D,q} ∨
        Y j = {F,p} ∨ Y j = {G} := by
      fin_cases j <;> simp [Y]
    exact no_opposite_root_trial_with_paid_head w hnn B lower X Y hm hY hsize.le
      C D F G x t p q hCx hCt hxt hDq hFp 1 (by simp [Y]) hblocks hgains ⟨1,hgainT⟩
      hCxold hDold hFold (fun i => hpremium i C hCB t htB)
      (fun i => hpremium i D hDB q hqB) (fun i => hpremium i F hFB p hpB) hCtgate
  rcases hk with hk | hk | hk
  · rw [hk] at hinter' hNativeI hFpPaid
    have hW : ({D,y} : Finset Good) ∈ paidSupport v native (pureGoods C G) :=
      mem_paidSupport.mpr ⟨3,purePair D C G y hCD.symm hDG hCB hGB hyB,
        by simp [hDy],by simpa [hNativeJ] using hJdy.le⟩
    have hcap := paid_support_caps_disjoint_pair v native (pureGoods C G) hinter'
      {D,y} hW {F,p} (purePair F C G p hCF.symm hFG hCB hGB hpB)
      (by simp [hFp]) hFpDy 2
    have hpaid : v 2 (native 2) ≤ value v 2 ({F,p} : Finset Good) := by
      simpa [hNativeI] using hFpPaid
    exact (not_lt_of_ge hpaid) hcap
  · rw [hk] at hinter' hNativeI hFpPaid
    have hW : ({F,p} : Finset Good) ∈ paidSupport v native (pureGoods D G) :=
      mem_paidSupport.mpr ⟨2,purePair F D G p hDF.symm hFG hDB hGB hpB,
        by simp [hFp],by simpa [hNativeI] using hFpPaid⟩
    apply finish
    intro i hi
    exact shifted_mixed_head_paid_of_native_disjoint_pair v B z native (pureGoods D G)
      hinter' {F,p} hW C t hCB htB (purePair C D G t hCD hCG hDB hGB htB)
      hCtFp Y hY.cores i (hfloor i hi)
  · rw [hk] at hinter' hNativeI hFpPaid
    have hW : ({D,y} : Finset Good) ∈ paidSupport v native (pureGoods F G) :=
      mem_paidSupport.mpr ⟨3,purePair D F G y hDF hDG hFB hGB hyB,
        by simp [hDy],by simpa [hNativeJ] using hJdy.le⟩
    apply finish
    intro i hi
    exact shifted_mixed_head_paid_of_native_disjoint_pair v B z native (pureGoods F G)
      hinter' {D,y} hW C t hCB htB (purePair C F G t hCF hCG hFB hGB htB)
      hCtDy Y hY.cores i (hfloor i hi)

end Pro22TwoClans
