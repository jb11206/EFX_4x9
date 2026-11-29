import EFXFourThird.ShiftedHallGreatestPGuards

/-! The alternative C-cut / C-choose screens in the last greatest-p
shifted Hall branch. Both screens use actual physical deletion prices. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem shifted_hall_p_screen_y_atom
    {v : Valuation} {x y z p q r s t : Good} (ctx : OrientedThreeAnchors v x y z)
    (h : ShiftedHallPaid v x y z p q) (bad : ShiftedHallRefusal v x y z p q r s)
    (ht : t ∈ shiftedHallJ q r s) (i : Agent) :
    let G := insert y ((shiftedHallJ q r s).erase t)
    y ∈ G ∧ ∃ d ∈ G, v i y ≤ value v i (G.erase d) := by
  dsimp
  let K := (shiftedHallJ q r s).erase t
  let G := insert y K
  obtain ⟨_,jc,jsub⟩ := shifted_hall_greatest_p_stock ctx h bad
  have kc : K.card = 2 := by
    change ((shiftedHallJ q r s).erase t).card = 2
    rw [Finset.card_erase_of_mem ht,jc]
  obtain ⟨d,hd⟩ := Finset.card_pos.mp (by rw [kc]; decide : 0 < K.card)
  have dL := Finset.mem_of_mem_erase (jsub (Finset.mem_of_mem_erase hd))
  have dy : d ≠ y := (threeTails_avoids dL).2.1
  have yG : y ∈ G := Finset.mem_insert_self _ _
  have dG : d ∈ G := Finset.mem_insert_of_mem hd
  exact ⟨yG,d,dG,atom_le_whole_of_member ctx.nonnegative i (G.erase d)
    (Finset.mem_erase.mpr ⟨dy.symm,yG⟩)⟩

theorem shifted_hall_greatest_p_C_scalar
    {v : Valuation} {x y z p q r s t : Good} (ctx : OrientedThreeAnchors v x y z)
    (h : ShiftedHallPaid v x y z p q) (bad : ShiftedHallRefusal v x y z p q r s)
    (ht : t ∈ shiftedHallJ q r s)
    (pGreat : ∀ d ∈ shiftedHallJ q r s, v 3 d ≤ v 3 p)
    (scalar : ScalarIsEFX v 2 (insert t (shiftedHallPair x y z p q r s))
      (insert y ((shiftedHallJ q r s).erase t))) : HasCompleteEFX v := by
  let F := insert t (shiftedHallPair x y z p q r s)
  let G := insert y ((shiftedHallJ q r s).erase t)
  have pL := Finset.mem_of_mem_erase h.p_mem
  obtain ⟨stock,aF,aG,dF,dG⟩ := shifted_hall_greatest_p_triple_guards ctx h bad ht pGreat
  obtain ⟨yG,d,hd,hdy⟩ := shifted_hall_p_screen_y_atom ctx h bad ht 2
  have bG : v 1 y ≤ value v 1 G := atom_le_whole_of_member ctx.nonnegative 1 G yG
  have cG : v 2 y ≤ value v 2 G := atom_le_whole_of_member ctx.nonnegative 2 G yG
  have cF : v 2 y ≤ value v 2 F := hdy.trans (scalar.2 d hd)
  rcases le_total (value v 1 F) (value v 1 G) with hh | hh
  · exact shifted_hall_guarded_active_same_width ctx pL G F stock.symm aG aF dG dF bG cF
      (fun t ht => (value_erase_le v ctx.nonnegative 1 F t ht).trans hh) scalar.2
  · exact shifted_hall_guarded_active_same_width ctx pL F G stock aF aG dF dG (bG.trans hh) cG
      (fun t ht => (value_erase_le v ctx.nonnegative 1 G t ht).trans hh) scalar.1

theorem shifted_hall_greatest_p_C_chooses_pure
    {v : Valuation} {x y z p q r s t : Good} (ctx : OrientedThreeAnchors v x y z)
    (h : ShiftedHallPaid v x y z p q) (bad : ShiftedHallRefusal v x y z p q r s)
    (ht : t ∈ shiftedHallJ q r s)
    (pGreat : ∀ d ∈ shiftedHallJ q r s, v 3 d ≤ v 3 p)
    (pref : value v 2 (insert y ((shiftedHallJ q r s).erase t)) ≤
      value v 2 (insert t (shiftedHallPair x y z p q r s)))
    (bHead : ∀ d ∈ insert t (shiftedHallPair x y z p q r s),
      value v 1 ((insert t (shiftedHallPair x y z p q r s)).erase d) ≤
        value v 1 (insert y ((shiftedHallJ q r s).erase t))) : HasCompleteEFX v := by
  let F := insert t (shiftedHallPair x y z p q r s)
  let G := insert y ((shiftedHallJ q r s).erase t)
  have pL := Finset.mem_of_mem_erase h.p_mem
  obtain ⟨stock,aF,aG,dF,dG⟩ := shifted_hall_greatest_p_triple_guards ctx h bad ht pGreat
  have yG : y ∈ G := Finset.mem_insert_self _ _
  exact shifted_hall_guarded_active_same_width ctx pL G F stock.symm aG aF dG dF
    (atom_le_whole_of_member ctx.nonnegative 1 G yG)
    ((atom_le_whole_of_member ctx.nonnegative 2 G yG).trans pref)
    bHead (fun d hd => (value_erase_le v ctx.nonnegative 2 G d hd).trans pref)

theorem shifted_hall_greatest_p_C_chooses_mixed
    {v : Valuation} {x y z p q r s t : Good} (ctx : OrientedThreeAnchors v x y z)
    (h : ShiftedHallPaid v x y z p q) (bad : ShiftedHallRefusal v x y z p q r s)
    (ht : t ∈ shiftedHallJ q r s)
    (pGreat : ∀ d ∈ shiftedHallJ q r s, v 3 d ≤ v 3 p)
    (pref : value v 2 (insert t (shiftedHallPair x y z p q r s)) ≤
      value v 2 (insert y ((shiftedHallJ q r s).erase t)))
    (bHead : ∀ d ∈ insert y ((shiftedHallJ q r s).erase t),
      value v 1 ((insert y ((shiftedHallJ q r s).erase t)).erase d) ≤
        value v 1 (insert t (shiftedHallPair x y z p q r s))) : HasCompleteEFX v := by
  let F := insert t (shiftedHallPair x y z p q r s)
  let G := insert y ((shiftedHallJ q r s).erase t)
  have pL := Finset.mem_of_mem_erase h.p_mem
  obtain ⟨stock,aF,aG,dF,dG⟩ := shifted_hall_greatest_p_triple_guards ctx h bad ht pGreat
  obtain ⟨yG,d,hd,hdy⟩ := shifted_hall_p_screen_y_atom ctx h bad ht 1
  exact shifted_hall_guarded_active_same_width ctx pL F G stock aF aG dF dG
    (hdy.trans (bHead d hd)) (atom_le_whole_of_member ctx.nonnegative 2 G yG)
    bHead (fun d hd => (value_erase_le v ctx.nonnegative 2 F d hd).trans pref)

end EFXFourThird
