import EFXFourThird.ShiftedHallStrongDUnmarked
import EFXFourThird.ShiftedHallOnlyStrongD

/-! The last filtered strong-gap D refusal and the exact complete
shifted Hall entrance of the pinned third-method 4×9 proof. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

set_option maxHeartbeats 2200000 in
theorem shifted_hall_strong_D_pure_complete
    {v : Valuation} {x y z p q r s : Good} (ctx : OrientedThreeAnchors v x y z)
    (h : ShiftedHallPaid v x y z p q) (bad : ShiftedHallRefusal v x y z p q r s)
    (pGreat : ∀ t ∈ shiftedHallJ q r s, v 3 t ≤ v 3 p)
    (gap : ShiftedHallStrongCGap v x y z p q r s)
    (fee : v 3 z + v 3 p < value v 3 (shiftedHallJ q r s))
    (yCheap : ∀ t ∈ shiftedHallJ q r s, v 3 y ≤ v 3 t) :
    HasCompleteEFX v := by
  let L := threeTails x y z
  let J := shiftedHallJ q r s
  obtain ⟨_,jc,jsub⟩ := shifted_hall_greatest_p_stock ctx h bad
  have jc' : J.card = 3 := jc
  obtain ⟨d,hd,min⟩ := Finset.exists_min_image J (v 3) (Finset.card_pos.mp (by rw [jc']; decide))
  let Q := J.erase d
  have qSub : Q ⊆ L := (Finset.erase_subset _ _).trans (jsub.trans (Finset.erase_subset _ _))
  have qTwo : Q.card = 2 := by rw [Finset.card_erase_of_mem hd,jc']
  have qPaid : v 3 z ≤ value v 3 Q := by
    have old := value_erase v 3 d J hd
    change value v 3 J = v 3 d + value v 3 Q at old
    change v 3 z + v 3 p < value v 3 J at fee
    linarith [pGreat d hd]
  by_cases marked : ∃ i : Agent, (i = 0 ∨ i = 1) ∧
    ∃ w ∈ L, v i x ≤ v i z + v i w
  · obtain ⟨i,shared,w,wL,cost⟩ := marked
    have wQ := three_anchors_paid_pair_contains_paid_pad ctx.nonnegative x y z ctx.xy ctx.xz ctx.yz
      ctx.no_seed shared (Or.inr rfl) wL cost Q qSub qTwo qPaid
    exact shifted_hall_strong_D_pure_mark_spend ctx h bad pGreat gap fee
      (Finset.mem_of_mem_erase wQ) i shared cost
  have none : ∀ w ∈ L, v 0 z + v 0 w ≤ v 0 x := by
    intro w wL
    by_contra! hp
    exact marked ⟨0,Or.inl rfl,w,wL,hp.le⟩
  exact shifted_hall_strong_D_pure_unmarked_complete ctx h bad pGreat gap fee yCheap none

set_option maxHeartbeats 1900000 in
theorem shifted_hall_own_p_last_D_veto
    {v : Valuation} {x y z p q r s : Good} (ctx : OrientedThreeAnchors v x y z)
    (h : ShiftedHallPaid v x y z p q) (bad : ShiftedHallRefusal v x y z p q r s)
    (pGreat : ∀ t ∈ shiftedHallJ q r s, v 3 t ≤ v 3 p)
    (gap : ShiftedHallStrongCGap v x y z p q r s)
    (guards : ∀ i : Agent, i = 0 ∨ i = 1 → ∀ t ∈ insert y (shiftedHallJ q r s),
      value v i ((insert y (shiftedHallJ q r s)).erase t) ≤ v i x)
    (t : Good) (ht : t ∈ insert y (shiftedHallJ q r s))
    (fee : v 3 z + v 3 p < value v 3 ((insert y (shiftedHallJ q r s)).erase t)) :
    HasCompleteEFX v := by
  let J := shiftedHallJ q r s
  obtain ⟨_,_,sub⟩ := shifted_hall_greatest_p_stock ctx h bad
  have jPure : J ⊆ threeTails x y z := sub.trans (Finset.erase_subset _ _)
  have hy : y ∉ J := fun hh => (threeTails_avoids (jPure hh)).2.1 rfl
  by_cases he : t = y
  · subst t
    change v 3 z + v 3 p < value v 3 ((insert y J).erase y) at fee
    rw [Finset.erase_insert hy] at fee
    by_cases hCheap : ∀ d ∈ J, v 3 y ≤ v 3 d
    · exact shifted_hall_strong_D_pure_complete ctx h bad pGreat gap fee hCheap
    push Not at hCheap
    obtain ⟨d,hd,cheap⟩ := hCheap
    have fresh : y ∉ J.erase d := fun hh => hy (Finset.mem_of_mem_erase hh)
    have mix : v 3 z + v 3 p < value v 3 (insert y (J.erase d)) := by
      rw [value_insert v 3 y _ fresh]
      linarith [value_erase v 3 d J hd]
    exact shifted_hall_strong_D_mixed_complete ctx h bad pGreat gap guards hd mix
  have tj : t ∈ J := (Finset.mem_insert.mp ht).resolve_left he
  change v 3 z + v 3 p < value v 3 ((insert y J).erase t) at fee
  rw [Finset.erase_insert_of_ne (Ne.symm he)] at fee
  exact shifted_hall_strong_D_mixed_complete ctx h bad pGreat gap guards tj fee

/-- Fully checked same-route shifted Hall transfer with all three exact
old constraints and the original physical recuts. -/
theorem shifted_hall_complete
    {v : Valuation} {x y z p q : Good} (ctx : OrientedThreeAnchors v x y z)
    (h : ShiftedHallPaid v x y z p q) : HasCompleteEFX v := by
  apply shifted_hall_complete_except_strong_D ctx h
  intro r s bad pGreat gap
  exact shifted_hall_own_p_last_D_veto ctx h bad pGreat gap

end EFXFourThird
