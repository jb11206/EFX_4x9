import EFXFourThird.ShiftedHallGreatestPHighScreens

/-! Exact high-s quartet stock and its complete D-guarded branch. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

set_option maxHeartbeats 1800000 in
theorem shifted_hall_p_high_quartet_stock
    {v : Valuation} {x y z p q r s : Good} (ctx : OrientedThreeAnchors v x y z)
    (h : ShiftedHallPaid v x y z p q) (bad : ShiftedHallRefusal v x y z p q r s) :
    let W := insert r (insert q (shiftedHallPair x y z p q r s))
    ScalarStock (insert y ((threeTails x y z).erase p)) ({y,s} : Finset Good) W ∧
      W.card = 4 ∧ W ⊆ threeTails x y z := by
  dsimp
  let J := shiftedHallJ q r s
  let P := shiftedHallPair x y z p q r s
  let W := insert r (insert q P)
  obtain ⟨base,_,jsub⟩ := shifted_hall_greatest_p_stock ctx h bad
  obtain ⟨qr,qs,rs,cq,_,_⟩ := shifted_hall_J_physical_crops bad
  obtain ⟨pc,pl,_,_,_⟩ := shifted_hall_paid_P_guard ctx h bad
  have qJ : q ∈ J := by simp [J,shiftedHallJ]
  have rJ : r ∈ J := by simp [J,shiftedHallJ]
  have qY : q ≠ y := (threeTails_avoids h.q_mem).2.1
  have rL := Finset.mem_of_mem_erase (jsub rJ)
  have rY : r ≠ y := (threeTails_avoids rL).2.1
  have qP : q ∉ P := fun hp => Finset.disjoint_left.mp base.disjoint hp (Finset.mem_insert_of_mem qJ)
  have rP : r ∉ P := fun hp => Finset.disjoint_left.mp base.disjoint hp (Finset.mem_insert_of_mem rJ)
  have t1 := base.transfer (show q ∈ insert y J from Finset.mem_insert_of_mem qJ)
  rw [Finset.erase_insert_of_ne qY.symm,cq] at t1
  have t2 := t1.transfer (show r ∈ insert y ({r,s} : Finset Good) by simp)
  rw [Finset.erase_insert_of_ne rY.symm,Finset.erase_insert (by simp [rs])] at t2
  have hCard : W.card = 4 := by
    change (insert r (insert q P)).card = 4
    rw [Finset.card_insert_of_notMem (by simp [qr.symm,rP]),Finset.card_insert_of_notMem qP,pc]
  exact ⟨t2.symm,hCard,Finset.insert_subset_iff.mpr
    ⟨rL,Finset.insert_subset_iff.mpr ⟨h.q_mem,pl⟩⟩⟩

set_option maxHeartbeats 2000000 in
theorem shifted_hall_p_high_D_guarded_quartet
    {v : Valuation} {x y z p q r s : Good} (ctx : OrientedThreeAnchors v x y z)
    (h : ShiftedHallPaid v x y z p q) (bad : ShiftedHallRefusal v x y z p q r s)
    (bcd : ∀ g ∈ insert r (insert q (shiftedHallPair x y z p q r s)),
      value v 1 ((insert r (insert q (shiftedHallPair x y z p q r s))).erase g) ≤ v 1 y + v 1 s ∧
      value v 2 ((insert r (insert q (shiftedHallPair x y z p q r s))).erase g) ≤ v 2 y + v 2 s)
    (dd : ∀ g ∈ insert r (insert q (shiftedHallPair x y z p q r s)),
      value v 3 ((insert r (insert q (shiftedHallPair x y z p q r s))).erase g) ≤ v 3 z + v 3 p) :
    HasCompleteEFX v := by
  let P := shiftedHallPair x y z p q r s
  let W := insert r (insert q P)
  let Y : Finset Good := {y,s}
  have pL := Finset.mem_of_mem_erase h.p_mem
  have Tsub : shiftedHallTails x y z p q ⊆ threeTails x y z :=
    (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have sL := Tsub (Finset.mem_of_mem_erase bad.s_mem)
  have ys := (threeTails_avoids sL).2.1.symm
  have yc : Y.card = 2 := by simp [Y,Finset.card_insert_of_notMem,ys]
  have byTot : value v 1 Y = v 1 y + v 1 s := value_physical_pair v 1 ys
  have cyTot : value v 2 Y = v 2 y + v 2 s := value_physical_pair v 2 ys
  have bf : v 1 y ≤ value v 1 Y := by linarith [ctx.nonnegative 1 s]
  have pW : P ⊆ W := (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  have cOld : v 2 y + v 2 p < value v 2 P := bad.c_expensive
  have cf : v 2 y ≤ value v 2 W := by
    linarith [value_subset_monotone ctx.nonnegative 2 pW,ctx.nonnegative 2 p]
  obtain ⟨stock,wc,wL⟩ := shifted_hall_p_high_quartet_stock ctx h bad
  by_cases a : ∀ g ∈ W, value v 0 (W.erase g) ≤ v 0 x
  · exact shifted_hall_guarded_active_same_width ctx pL Y W stock
      (small_bundle_head_le_favorite v ctx.nonnegative 0 x (ctx.favorites 0) Y yc.le)
      a (fun t ht => (small_bundle_head_le_favorite v ctx.nonnegative 3 z
        (ctx.favorites 3) Y yc.le t ht).trans (le_add_of_nonneg_right (ctx.nonnegative 3 p))) dd
      bf cf (fun t ht => (bcd t ht).1.trans (le_of_eq byTot.symm))
      (fun t ht => (small_bundle_head_le_favorite v ctx.nonnegative 2 y
        (ctx.favorites 2) Y yc.le t ht).trans cf)
  push Not at a
  obtain ⟨t,ht,ha⟩ := a
  have original := complete_padded_native_cut ctx.xy ctx.xz ctx.yz pL stock
  exact shifted_hall_A_spend_from_stock (q := p) (p := s) ctx W wc wL sL pL original dd ht ha
    (fun d hd => (value_erase_le v ctx.nonnegative 2 (W.erase t) d hd).trans (bcd t ht).2)

end EFXFourThird
