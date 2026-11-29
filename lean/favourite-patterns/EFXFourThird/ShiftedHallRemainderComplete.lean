import EFXFourThird.ShiftedHallRemainderLast

/-! Complete the greatest crop-remainder D pad in the pinned Hall proof. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

set_option maxHeartbeats 1800000 in
theorem shifted_hall_remainder_modified_quartet_complete
    {v : Valuation} {x y z p q r s a b : Good} (ctx : OrientedThreeAnchors v x y z)
    (h : ShiftedHallPaid v x y z p q) (bad : ShiftedHallRefusal v x y z p q r s)
    (geo : ShiftedHallRemainderGeometry x y z p q r s a b)
    (pb : v 3 p ≤ v 3 b) (qb : v 3 q ≤ v 3 b) (ab : v 3 a ≤ v 3 b)
    (cAlert : value v 2 (shiftedHallPair x y z p q r s) - v 2 y + v 2 a < v 2 q)
    (qHigh : v 1 p + v 1 a < v 1 q) : HasCompleteEFX v := by
  let L := threeTails x y z
  let P := shiftedHallPair x y z p q r s
  let T := shiftedHallTails x y z p q
  let W := insert p (insert a P)
  let Y : Finset Good := {y,q}
  have hT : T ⊆ L := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have bL : b ∈ L := hT geo.b_mem
  have hi := shifted_hall_remainder_quartet_stock ctx h geo
  obtain ⟨wc,wPure,wC,dW,cTwo⟩ := shifted_hall_remainder_quartet_budgets ctx h bad geo pb qb cAlert
  have hyq := (threeTails_avoids h.q_mem).2.1.symm
  have yc : Y.card = 2 := by simp [Y,Finset.card_insert_of_notMem,hyq]
  have qB := ctx.pure_ceiling q h.q_mem
  have bYtot : value v 1 Y = v 1 y + v 1 q := value_physical_pair v 1 hyq
  have cYtot : value v 2 Y = v 2 y + v 2 q := value_physical_pair v 2 hyq
  have bFloor : v 1 y ≤ value v 1 Y := by linarith [ctx.nonnegative 1 q]
  have cFloor : v 2 y ≤ value v 2 Y := by linarith [ctx.nonnegative 2 q]
  have aY := small_bundle_head_le_favorite v ctx.nonnegative 0 x (ctx.favorites 0) Y yc.le
  have dY : ∀ t ∈ Y, value v 3 (Y.erase t) ≤ v 3 z + v 3 b := by
    intro t ht
    exact (small_bundle_head_le_favorite v ctx.nonnegative 3 z
      (ctx.favorites 3) Y yc.le t ht).trans (le_add_of_nonneg_right (ctx.nonnegative 3 b))
  by_cases aW : ∀ t ∈ W, value v 0 (W.erase t) ≤ v 0 x
  · by_cases bW : ∀ t ∈ W, value v 1 (W.erase t) ≤ value v 1 Y
    · exact shifted_hall_guarded_active_same_width ctx bL Y W hi aY aW dY dW bFloor wC bW
        (fun t ht => (small_bundle_head_le_favorite v ctx.nonnegative 2 y
          (ctx.favorites 2) Y yc.le t ht).trans wC)
    push Not at bW
    obtain ⟨t,ht,invoice⟩ := bW
    obtain ⟨pc,pl,_,_,_⟩ := shifted_hall_paid_P_guard ctx h bad
    have pP : p ∉ P := by
      have sT : P ⊆ T := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      intro pp
      exact (Finset.mem_erase.mp (sT pp)).1 rfl
    have pa : p ≠ a := ((Finset.mem_erase.mp geo.a_mem).1).symm
    have oldPay : value v 1 (insert a P) ≤ v 1 y + v 1 p := by
      have r := h.b_heads b geo.b_mem
      change value v 1 (T.erase b) ≤ _ at r
      have ee : T.erase b = insert a P := geo.a_crop
      rwa [ee] at r
    have bFee : v 1 y + v 1 q < value v 1 (insert p P) := by
      rcases padded_native_p_wide_actual_head_shapes (v := v) 1 pc geo.a_not_P pP pa W rfl t ht with hh | hh | ⟨d,hd,hh⟩
      · rw [hh,bYtot] at invoice
        linarith [ctx.nonnegative 1 a]
      · rwa [hh,bYtot] at invoice
      · rw [hh,bYtot] at invoice
        linarith [ctx.pure_ceiling d (pl hd)]
    by_cases cW : ∀ t ∈ W, value v 2 (W.erase t) ≤ value v 2 Y
    · have bfW : v 1 y ≤ value v 1 W := by
        have sub : insert p P ⊆ W := by
          intro d hd
          have hm : d = p ∨ d ∈ P := Finset.mem_insert.mp hd
          rcases hm with he | he
          · rw [he]; simp [W]
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem he)
        have old := value_subset_monotone ctx.nonnegative 1 sub
        linarith [ctx.nonnegative 1 q]
      have bwY : ∀ t ∈ Y, value v 1 (Y.erase t) ≤ value v 1 W := by
        refine literal_small_packet_head_from_atom_caps ctx.nonnegative 1 Y _ yc.le
          (value_nonnegative v ctx.nonnegative 1 W) ?_
        intro t ht
        rcases Finset.mem_insert.mp ht with hh | hh
        · rw [hh]; exact bfW
        · rw [Finset.mem_singleton.mp hh]; exact qB.trans bfW
      exact shifted_hall_guarded_active_same_width ctx bL W Y hi.symm aW aY dW dY bfW cFloor bwY cW
    exact shifted_hall_remainder_last_scalar ctx h bad geo pb qb ab cAlert qHigh bFee
  push Not at aW
  obtain ⟨t,ht,invoice⟩ := aW
  have hStock := complete_padded_native_cut ctx.xy ctx.xz ctx.yz bL hi
  refine shifted_hall_A_spend_from_stock (p := q) (q := b) ctx W wc wPure h.q_mem bL hStock dW ht invoice ?_
  intro c hc
  have sub : (W.erase t).erase c ⊆ W :=
    (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have cp : (W.erase t).card = 3 := by rw [Finset.card_erase_of_mem ht,wc]
  exact cTwo _ sub (by rw [Finset.card_erase_of_mem hc,cp])

/-- Every greatest crop-remainder D mark is now checked, including ties
in the max choice and physical zero-price deletions. -/
theorem shifted_hall_greatest_remainder_complete
    {v : Valuation} {x y z p q r s b : Good} (ctx : OrientedThreeAnchors v x y z)
    (h : ShiftedHallPaid v x y z p q) (bad : ShiftedHallRefusal v x y z p q r s)
    (hb : b ∈ ({r,s} : Finset Good))
    (pb : v 3 p ≤ v 3 b) (qb : v 3 q ≤ v 3 b) (rb : v 3 r ≤ v 3 b) (sb : v 3 s ≤ v 3 b) :
    HasCompleteEFX v := by
  obtain ⟨a,ha,geo⟩ := shifted_hall_remainder_geometry bad hb
  have ab : v 3 a ≤ v 3 b := by
    rcases Finset.mem_insert.mp ha with hh | hh
    · rw [hh]; exact rb
    · rw [Finset.mem_singleton.mp hh]; exact sb
  by_cases cFirst : ∀ t ∈ insert y ({p,q} : Finset Good),
    value v 2 ((insert y ({p,q} : Finset Good)).erase t) ≤
      value v 2 ((shiftedHallTails x y z p q).erase b)
  · exact shifted_hall_remainder_pad_first_trial ctx h bad geo.b_mem geo.b_not_P pb qb cFirst
  have cAlert := shifted_hall_first_remainder_C_tariff ctx h bad geo.a_not_P geo.a_crop cFirst
  by_cases bSecond : ∀ t ∈ insert q (shiftedHallPair x y z p q r s),
    value v 1 ((insert q (shiftedHallPair x y z p q r s)).erase t) ≤ v 1 y + v 1 p + v 1 a
  · exact shifted_hall_remainder_pad_second_trial ctx h bad geo pb qb ab cAlert bSecond
  obtain ⟨_,qHigh,_⟩ := shifted_hall_second_remainder_B_tariff ctx h bad
    geo.a_mem geo.b_mem geo.a_not_P geo.b_not_P geo.a_crop geo.b_crop bSecond
  exact shifted_hall_remainder_modified_quartet_complete ctx h bad geo pb qb ab cAlert qHigh

/-- Only the greatest-original-p portion of shifted Hall remains a
formal parameter. Both other physical greatest-mark branches are checked. -/
theorem shifted_hall_from_greatest_original_p
    {v : Valuation} {x y z p q : Good} (ctx : OrientedThreeAnchors v x y z)
    (h : ShiftedHallPaid v x y z p q)
    (greatestP : ∀ r s, ShiftedHallRefusal v x y z p q r s →
      v 3 q ≤ v 3 p → v 3 r ≤ v 3 p → v 3 s ≤ v 3 p → HasCompleteEFX v) :
    HasCompleteEFX v := by
  refine shifted_hall_reduce_to_two_pad_exits ctx h greatestP ?_
  intro r s bad b hb pb qb rb sb
  exact shifted_hall_greatest_remainder_complete ctx h bad hb pb qb rb sb

end EFXFourThird
