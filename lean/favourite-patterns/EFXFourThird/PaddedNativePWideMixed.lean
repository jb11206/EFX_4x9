import EFXFourThird.PaddedNativePWideRaw

/-! The exact final mixed B-tariff with old short paid and C refusing
the wide-cut move to K. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

set_option maxHeartbeats 1000000 in
theorem padded_native_p_wide_mixed_mount_complete
    {v : Valuation} {x y z r a b c : Good} (ctx : OrientedThreeAnchors v x y z)
    (P : Finset Good) (h : PaddedNative v (threeTails x y z) y z r P)
    (ord : PaddedOrderedTails v ((threeTails x y z).erase r) P a b c)
    (W Y : Finset Good) (hw : W = insert c (insert b P)) (hy : Y = ({y,a} : Finset Good))
    (refuse : PaddedWideRefusal v x y z r ((threeTails x y z).erase r) W Y)
    (noRaw : value v 1 P ≤ v 1 y + v 1 b + v 1 c)
    (mixed : v 1 b + v 1 c < v 1 a)
    (bWide : ∀ g ∈ W, value v 1 (W.erase g) ≤ value v 1 Y)
    (badC : ∃ g ∈ W, v 2 z + v 2 r < value v 2 (W.erase g)) : HasCompleteEFX v := by
  let K : Finset Good := {z,r}
  let N := (threeTails x y z).erase r
  have ho (t : Good) (ht : t ∈ ({a,b,c} : Finset Good)) : t ∈ N ∧ t ∉ P := by
    rw [ord.physical] at ht
    exact Finset.mem_sdiff.mp ht
  obtain ⟨aN,aP⟩ := ho a (by simp)
  obtain ⟨bN,bP⟩ := ho b (by simp)
  obtain ⟨cN,cP⟩ := ho c (by simp)
  have hya := (threeTails_avoids (Finset.mem_of_mem_erase aN)).2.1.symm
  have hr := h.pad_mem
  have hzr := (threeTails_avoids hr).2.2.symm
  have hYsize : Y.card = 2 := by rw [hy]; simp [Finset.card_insert_of_notMem,hya]
  have hWsize : W.card = 4 := by
    rw [hw,Finset.card_insert_of_notMem (by simp [ord.bc.symm,cP]),Finset.card_insert_of_notMem bP,h.pair_size]
  have cW : c ∈ W := by rw [hw]; simp
  have crop : W.erase c = insert b P := by rw [hw,Finset.erase_insert (by simp [ord.bc.symm,cP])]
  have cv : value v 2 (insert b P) = v 2 b + value v 2 P := value_insert v 2 b P bP
  have cb : v 3 c ≤ v 3 r := by
    obtain ⟨cn,cL⟩ := Finset.mem_erase.mp cN
    exact h.d_atom_head c (Finset.mem_sdiff.mpr ⟨cL,fun hh => (Finset.mem_insert.mp hh).elim cn cP⟩)
  have wide : PaddedActiveTwoHeads v x z r W := by
    apply padded_native_active_two_heads ctx P h W refuse.cut.stock.left_subset
    intro ym
    have no : y ∉ Y := Finset.disjoint_left.mp refuse.cut.stock.disjoint ym
    exact False.elim (no (by simp [hy]))
  by_cases ha : v 0 x < v 0 z + v 0 r
  · exact padded_native_A_native_pair_spend ctx hr W Y refuse hWsize hYsize wide ha
  push Not at ha
  by_cases ht : v 0 x < v 0 z + v 0 c
  · exact padded_native_A_new_native_pair_spend ctx hr W Y refuse hWsize hYsize wide cW cN cb ht
  push Not at ht
  have yB : value v 1 Y = v 1 y + v 1 a := by rw [hy,value_physical_pair v 1 hya]
  have bFloor : v 1 y ≤ value v 1 Y := by linarith [ctx.nonnegative 1 a]
  by_cases bk : value v 1 Y < value v 1 K
  · exact padded_native_wide_D_take ctx hr W Y hYsize refuse K Y (Or.inr ⟨rfl,rfl⟩)
      (fun g hg => (bWide g hg).trans bk.le) refuse.cut.scalar.1 (bFloor.trans bk.le) refuse.cut.floorRight
  push Not at bk
  have bk' : v 1 z + v 1 r ≤ value v 1 Y := by
    rwa [value_physical_pair v 1 hzr] at bk
  have Cwide : ∀ g ∈ W, value v 2 (W.erase g) ≤ value v 2 (insert b P) := by
    intro g hg
    rcases padded_native_p_wide_actual_head_shapes (v := v) 2 h.pair_size bP cP ord.bc.symm W hw g hg with hh | hh | ⟨p,hp,hh⟩
    · rw [hh]
    · rw [hh,value_insert v 2 c P cP]; linarith [ord.price_bc]
    · have hcp : c ≠ p := fun he => cP (he.symm ▸ hp)
      have ht : ({c,p} : Finset Good) ⊆ N :=
        Finset.insert_subset_iff.mpr ⟨cN,Finset.singleton_subset_iff.mpr (h.pair_sub hp)⟩
      have hc : ({c,p} : Finset Good).card = 2 := by simp [Finset.card_insert_of_notMem,hcp]
      have price := h.c_greatest_pair {c,p} ht hc
      rw [value_physical_pair v 2 hcp] at price
      rw [hh]; linarith
  obtain ⟨g,hg,hCost⟩ := badC
  have cK : v 2 z + v 2 r ≤ value v 2 (W.erase c) := by
    rw [crop]
    exact hCost.le.trans (Cwide g hg)
  have cBudget : v 2 y + v 2 c ≤ value v 2 (W.erase c) := by
    rw [crop,cv]
    linarith [h.c_paid,ord.price_bc]
  have bBudget : v 1 y + v 1 c ≤ value v 1 Y := by
    linarith [ctx.nonnegative 1 b]
  have bC : ∀ g ∈ W.erase c, value v 1 ((W.erase c).erase g) ≤ value v 1 Y := by
    rw [crop]
    apply literal_insert_pair_heads 1 P b _ h.pair_size bP
    · linarith
    · intro p hp
      linarith [ctx.pure_ceiling p (Finset.mem_of_mem_erase (h.pair_sub hp)),ctx.nonnegative 1 c]
  exact padded_native_reverse_mount_finish ctx hr refuse.cut hWsize hYsize wide cW cN
    ha ht bk' cK bBudget cBudget bC

end EFXFourThird
