import EFXFourThird.ShiftedHallRemainderComplete

/-! Physical stock for the last greatest-original-p branch. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

def shiftedHallJ (q r s : Good) : Finset Good := {q,r,s}

set_option maxHeartbeats 1600000 in
theorem shifted_hall_greatest_p_stock
    {v : Valuation} {x y z p q r s : Good} (ctx : OrientedThreeAnchors v x y z)
    (h : ShiftedHallPaid v x y z p q) (bad : ShiftedHallRefusal v x y z p q r s) :
    let P := shiftedHallPair x y z p q r s
    let J := shiftedHallJ q r s
    ScalarStock (insert y ((threeTails x y z).erase p)) P (insert y J) ∧
      J.card = 3 ∧ J ⊆ (threeTails x y z).erase p := by
  dsimp
  let L := threeTails x y z
  let T := shiftedHallTails x y z p q
  let U := shiftedHallTriple x y z p q r
  let P := shiftedHallPair x y z p q r s
  let J := shiftedHallJ q r s
  have inverse (g : Good) : g ∈ P ↔ g ≠ s ∧ g ≠ r ∧ g ≠ p ∧ g ≠ q ∧ g ∈ L := by
    simp [P,shiftedHallPair,shiftedHallTriple,shiftedHallTails,L,Finset.mem_erase]
  have hz (g : Good) (hg : g ∈ P) : g ∈ L := ((inverse g).mp hg).2.2.2.2
  have hT : T ⊆ L := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have rL := hT bad.r_mem
  have sT : s ∈ T := Finset.mem_of_mem_erase bad.s_mem
  have sL := hT sT
  have qL := h.q_mem
  have qp : q ≠ p := ((Finset.mem_erase.mp h.p_mem).1).symm
  have rp : r ≠ p := (Finset.mem_erase.mp bad.r_mem).1
  have sp : s ≠ p := (Finset.mem_erase.mp sT).1
  have rq : r ≠ q := (Finset.mem_erase.mp (Finset.mem_of_mem_erase bad.r_mem)).1
  have sq : s ≠ q := (Finset.mem_erase.mp (Finset.mem_of_mem_erase sT)).1
  have sr : s ≠ r := (Finset.mem_erase.mp bad.s_mem).1
  have jCard : J.card = 3 := by
    simp [J,shiftedHallJ,Finset.card_insert_of_notMem,rq.symm,sq.symm,sr.symm]
  have jSub : J ⊆ L.erase p := by
    intro g hg
    change g ∈ ({q,r,s} : Finset Good) at hg
    simp only [Finset.mem_insert,Finset.mem_singleton] at hg
    rcases hg with hq | hr | hs
    · subst g; exact Finset.mem_erase.mpr ⟨qp,qL⟩
    · subst g; exact Finset.mem_erase.mpr ⟨rp,rL⟩
    · subst g; exact Finset.mem_erase.mpr ⟨sp,sL⟩
  refine ⟨⟨?_,?_⟩,jCard,jSub⟩
  · apply Finset.disjoint_left.mpr
    intro g hg hj
    obtain ⟨gs,gr,gp,gq,gL⟩ := (inverse g).mp hg
    change g ∈ insert y ({q,r,s} : Finset Good) at hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with hy | hq | hr | hs
    · exact (threeTails_avoids gL).2.1 hy
    · exact gq hq
    · exact gr hr
    · exact gs hs
  · ext g
    change (g ∈ P ∪ insert y J ↔ g ∈ insert y (L.erase p))
    rw [Finset.mem_union,inverse]
    change ((_ ∧ _ ∧ _ ∧ _ ∧ _) ∨ g ∈ insert y ({q,r,s} : Finset Good)) ↔ _
    simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_erase]
    constructor
    · rintro (⟨_,_,gp,_,gL⟩ | hy | hq | hr | hs)
      · exact Or.inr ⟨gp,gL⟩
      · exact Or.inl hy
      · subst g; exact Or.inr ⟨qp,qL⟩
      · subst g; exact Or.inr ⟨rp,rL⟩
      · subst g; exact Or.inr ⟨sp,sL⟩
    · rintro (hy | ⟨gp,gL⟩)
      · exact Or.inr (Or.inl hy)
      · by_cases hq : g = q
        · exact Or.inr (Or.inr (Or.inl hq))
        by_cases hr : g = r
        · exact Or.inr (Or.inr (Or.inr (Or.inl hr)))
        by_cases hs : g = s
        · exact Or.inr (Or.inr (Or.inr (Or.inr hs)))
        exact Or.inl ⟨hs,hr,gp,hq,gL⟩

end EFXFourThird
