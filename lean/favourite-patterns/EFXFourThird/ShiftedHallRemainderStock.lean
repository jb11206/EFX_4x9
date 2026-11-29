import EFXFourThird.ShiftedHallPadRouter

/-! Exact physical geometry and the second trial after the D-pad moves
to one of the two actual crop omissions. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

structure ShiftedHallRemainderGeometry (x y z p q r s a b : Good) : Prop where
  a_mem : a ∈ shiftedHallTails x y z p q
  b_mem : b ∈ shiftedHallTails x y z p q
  a_not_P : a ∉ shiftedHallPair x y z p q r s
  b_not_P : b ∉ shiftedHallPair x y z p q r s
  a_crop : (shiftedHallTails x y z p q).erase b = insert a (shiftedHallPair x y z p q r s)
  b_crop : (shiftedHallTails x y z p q).erase a = insert b (shiftedHallPair x y z p q r s)

theorem shifted_hall_remainder_geometry
    {v : Valuation} {x y z p q r s b : Good}
    (bad : ShiftedHallRefusal v x y z p q r s) (hb : b ∈ ({r,s} : Finset Good)) :
    ∃ a ∈ ({r,s} : Finset Good), ShiftedHallRemainderGeometry x y z p q r s a b := by
  let T := shiftedHallTails x y z p q
  let P := shiftedHallPair x y z p q r s
  have hr : r ∈ T := bad.r_mem
  have hs : s ∈ T := Finset.mem_of_mem_erase bad.s_mem
  have hsr : s ≠ r := (Finset.mem_erase.mp bad.s_mem).1
  have hrP : r ∉ P := fun hm => (Finset.mem_erase.mp (Finset.mem_of_mem_erase hm)).1 rfl
  have hsP : s ∉ P := Finset.notMem_erase _ _
  have rCrop : T.erase r = insert s P := (Finset.insert_erase bad.s_mem).symm
  have sCrop : T.erase s = insert r P := by
    have hr' : r ∈ T.erase s := Finset.mem_erase.mpr ⟨hsr.symm,hr⟩
    have comm : (T.erase s).erase r = P := by
      change (T.erase s).erase r = (T.erase r).erase s
      ext g
      simp only [Finset.mem_erase]
      tauto
    exact (Finset.insert_erase hr').symm.trans (congrArg (insert r) comm)
  rcases Finset.mem_insert.mp hb with he | he
  · subst b
    exact ⟨s,by simp,⟨hs,hr,hsP,hrP,rCrop,sCrop⟩⟩
  · have he' := Finset.mem_singleton.mp he
    subst b
    exact ⟨r,by simp,⟨hr,hs,hrP,hsP,sCrop,rCrop⟩⟩

theorem shifted_hall_remainder_second_stock
    {v : Valuation} {x y z p q r s a b : Good} (ctx : OrientedThreeAnchors v x y z)
    (h : ShiftedHallPaid v x y z p q) (geo : ShiftedHallRemainderGeometry x y z p q r s a b) :
    ScalarStock (insert y ((threeTails x y z).erase b))
      (insert y ({p,a} : Finset Good)) (insert q (shiftedHallPair x y z p q r s)) := by
  let P := shiftedHallPair x y z p q r s
  have old := shifted_hall_remainder_pad_stock ctx h geo.b_mem
  rw [geo.a_crop] at old
  have first := old.transfer (show a ∈ insert a P by simp)
  have second := first.symm.transfer
    (show q ∈ insert a (insert y ({p,q} : Finset Good)) by simp)
  rw [Finset.erase_insert geo.a_not_P] at second
  have qa : q ≠ a := ((Finset.mem_erase.mp (Finset.mem_of_mem_erase geo.a_mem)).1).symm
  have qy : q ≠ y := (threeTails_avoids h.q_mem).2.1
  have qp : q ≠ p := ((Finset.mem_erase.mp h.p_mem).1).symm
  have eq : (insert a (insert y ({p,q} : Finset Good))).erase q = insert y ({p,a} : Finset Good) := by
    ext t
    simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨hn,ht | ht | ht | ht⟩
      · exact Or.inr (Or.inr ht)
      · exact Or.inl ht
      · exact Or.inr (Or.inl ht)
      · exact False.elim (hn ht)
    · rintro (ht | ht | ht)
      · exact ⟨fun hh => qy (hh.symm.trans ht),Or.inr (Or.inl ht)⟩
      · exact ⟨fun hh => qp (hh.symm.trans ht),Or.inr (Or.inr (Or.inl ht))⟩
      · exact ⟨fun hh => qa (hh.symm.trans ht),Or.inl ht⟩
  rw [eq] at second
  exact second.symm

theorem shifted_hall_remainder_quartet_stock
    {v : Valuation} {x y z p q r s a b : Good} (ctx : OrientedThreeAnchors v x y z)
    (h : ShiftedHallPaid v x y z p q) (geo : ShiftedHallRemainderGeometry x y z p q r s a b) :
    ScalarStock (insert y ((threeTails x y z).erase b))
      ({y,q} : Finset Good) (insert p (insert a (shiftedHallPair x y z p q r s))) := by
  have old := shifted_hall_remainder_pad_stock ctx h geo.b_mem
  rw [geo.a_crop] at old
  have new := old.symm.transfer (show p ∈ insert y ({p,q} : Finset Good) by simp)
  have py : p ≠ y := (threeTails_avoids (Finset.mem_of_mem_erase h.p_mem)).2.1
  have pq : p ≠ q := (Finset.mem_erase.mp h.p_mem).1
  have eq : (insert y ({p,q} : Finset Good)).erase p = ({y,q} : Finset Good) := by
    rw [Finset.erase_insert_of_ne py.symm]
    have hi : p ∉ ({q} : Finset Good) := by simp [pq]
    rw [Finset.erase_insert hi]
  rw [eq] at new
  exact new.symm

end EFXFourThird
