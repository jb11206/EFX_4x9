import EFXFourThird.ShiftedHallGreatestPPriceRouter

/-! Strong-gap literal C protection and the original fully guarded
wide allocation. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

set_option maxHeartbeats 1700000 in
theorem shifted_hall_own_p_strong_pair_budget
    {v : Valuation} {x y z p q r s : Good} (ctx : OrientedThreeAnchors v x y z)
    (h : ShiftedHallPaid v x y z p q) (bad : ShiftedHallRefusal v x y z p q r s)
    (gap : ShiftedHallStrongCGap v x y z p q r s) :
    ∀ Q : Finset Good, Q ⊆ shiftedHallJ q r s → Q.card = 2 →
      value v 2 Q < value v 2 (shiftedHallPair x y z p q r s) - v 2 y := by
  intro Q sub qc
  let J := shiftedHallJ q r s
  obtain ⟨_,jc,_⟩ := shifted_hall_greatest_p_stock ctx h bad
  obtain ⟨qr,qs,rs,cq,cr,cs⟩ := shifted_hall_J_physical_crops bad
  have js : ¬ J ⊆ Q := by
    intro hh
    have hc := Finset.card_le_card hh
    change J.card ≤ Q.card at hc
    have jc' : J.card = 3 := jc
    omega
  obtain ⟨d,hd,notQ⟩ := Finset.not_subset.mp js
  have subset : Q ⊆ J.erase d := by
    intro j hj
    exact Finset.mem_erase.mpr ⟨fun he => notQ (he ▸ hj),sub hj⟩
  have card : (J.erase d).card = 2 := by
    rw [Finset.card_erase_of_mem hd,show J.card = 3 from jc]
  have e : Q = J.erase d := Finset.eq_of_subset_of_card_le subset (by rw [card,qc])
  rw [e]
  change d ∈ ({q,r,s} : Finset Good) at hd
  simp only [Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with hh | hh | hh
  · subst d
    change value v 2 ((shiftedHallJ q r s).erase q) < _
    rw [cq,value_physical_pair v 2 rs]
    linarith [gap.s_low,le_max_right (v 2 q) (v 2 r)]
  · subst d
    change value v 2 ((shiftedHallJ q r s).erase r) < _
    rw [cr,value_physical_pair v 2 qs]
    linarith [gap.s_low,le_max_left (v 2 q) (v 2 r)]
  · subst d
    change value v 2 ((shiftedHallJ q r s).erase s) < _
    rw [cs,value_physical_pair v 2 qr]
    exact gap.qr_low

set_option maxHeartbeats 1800000 in
theorem shifted_hall_own_p_strong_C_wide_budget
    {v : Valuation} {x y z p q r s : Good} (ctx : OrientedThreeAnchors v x y z)
    (h : ShiftedHallPaid v x y z p q) (bad : ShiftedHallRefusal v x y z p q r s)
    (gap : ShiftedHallStrongCGap v x y z p q r s) :
    ∀ t ∈ insert y (shiftedHallJ q r s),
      value v 2 ((insert y (shiftedHallJ q r s)).erase t) ≤
        value v 2 (shiftedHallPair x y z p q r s) := by
  let J := shiftedHallJ q r s
  let P := shiftedHallPair x y z p q r s
  let B := insert y J
  obtain ⟨_,jc,jsub⟩ := shifted_hall_greatest_p_stock ctx h bad
  have jc' : J.card = 3 := jc
  have hy : y ∉ J := fun h => (threeTails_avoids (Finset.mem_of_mem_erase (jsub h))).2.1 rfl
  have yFav : Favorite v 2 y := ctx.favorites 2
  have cap := shifted_hall_own_p_strong_pair_budget ctx h bad gap
  intro t ht
  change t ∈ B at ht
  change value v 2 (B.erase t) ≤ value v 2 P
  by_cases he : t = y
  · subst t
    change value v 2 ((insert y J).erase y) ≤ _
    rw [Finset.erase_insert hy]
    have qj : q ∈ J := by simp [J,shiftedHallJ]
    have c2 : (J.erase q).card = 2 := by rw [Finset.card_erase_of_mem qj,jc']
    have budget := cap (J.erase q) (Finset.erase_subset _ _) c2
    linarith [yFav q,value_erase v 2 q J qj]
  have tj : t ∈ J := (Finset.mem_insert.mp ht).resolve_left he
  have c2 : (J.erase t).card = 2 := by rw [Finset.card_erase_of_mem tj,jc']
  have hn : y ∉ J.erase t := fun hy' => hy (Finset.mem_of_mem_erase hy')
  have budget := cap (J.erase t) (Finset.erase_subset _ _) c2
  change value v 2 ((insert y J).erase t) ≤ _
  rw [Finset.erase_insert_of_ne (Ne.symm he),value_insert v 2 y _ hn]
  linarith

set_option maxHeartbeats 1900000 in
theorem shifted_hall_own_p_strong_guarded_direct
    {v : Valuation} {x y z p q r s : Good} (ctx : OrientedThreeAnchors v x y z)
    (h : ShiftedHallPaid v x y z p q) (bad : ShiftedHallRefusal v x y z p q r s)
    (gap : ShiftedHallStrongCGap v x y z p q r s)
    (aCap : ∀ t ∈ insert y (shiftedHallJ q r s),
      value v 0 ((insert y (shiftedHallJ q r s)).erase t) ≤ v 0 x)
    (dCap : ∀ t ∈ insert y (shiftedHallJ q r s),
      value v 3 ((insert y (shiftedHallJ q r s)).erase t) ≤ v 3 z + v 3 p) :
    HasCompleteEFX v := by
  let P := shiftedHallPair x y z p q r s
  let B := insert y (shiftedHallJ q r s)
  have pL := Finset.mem_of_mem_erase h.p_mem
  obtain ⟨st,_,_⟩ := shifted_hall_greatest_p_stock ctx h bad
  obtain ⟨pc,pl,_,_,_⟩ := shifted_hall_paid_P_guard ctx h bad
  have cf : v 2 y ≤ value v 2 P := by
    have old := bad.c_expensive
    change v 2 y + v 2 p < value v 2 P at old
    linarith [ctx.nonnegative 2 p]
  have bf : v 1 y ≤ value v 1 B :=
    atom_le_whole_of_member ctx.nonnegative 1 B (Finset.mem_insert_self _ _)
  refine shifted_hall_guarded_active_same_width ctx pL B P st.symm aCap
    (small_bundle_head_le_favorite v ctx.nonnegative 0 x (ctx.favorites 0) P pc.le)
    dCap (fun t ht =>
      (small_bundle_head_le_favorite v ctx.nonnegative 3 z (ctx.favorites 3) P pc.le t ht).trans
        (le_add_of_nonneg_right (ctx.nonnegative 3 p))) bf cf ?_
    (shifted_hall_own_p_strong_C_wide_budget ctx h bad gap)
  exact literal_small_packet_head_from_atom_caps ctx.nonnegative 1 P _ pc.le
    (value_nonnegative v ctx.nonnegative 1 B) (fun t ht => (ctx.pure_ceiling t (pl ht)).trans bf)

end EFXFourThird
