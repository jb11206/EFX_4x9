import EFXFourThird.ShiftedHallRemainderStock

/-! The second actual shifted stock trial at the greatest crop-remainder
D pad, before the new B mixed tariff. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

set_option maxHeartbeats 1600000 in
theorem shifted_hall_remainder_pad_second_trial
    {v : Valuation} {x y z p q r s a b : Good} (ctx : OrientedThreeAnchors v x y z)
    (h : ShiftedHallPaid v x y z p q) (bad : ShiftedHallRefusal v x y z p q r s)
    (geo : ShiftedHallRemainderGeometry x y z p q r s a b)
    (pb : v 3 p ≤ v 3 b) (qb : v 3 q ≤ v 3 b) (ab : v 3 a ≤ v 3 b)
    (cAlert : value v 2 (shiftedHallPair x y z p q r s) - v 2 y + v 2 a < v 2 q)
    (bf : ∀ t ∈ insert q (shiftedHallPair x y z p q r s),
      value v 1 ((insert q (shiftedHallPair x y z p q r s)).erase t) ≤
        v 1 y + v 1 p + v 1 a) : HasCompleteEFX v := by
  let L := threeTails x y z
  let T := shiftedHallTails x y z p q
  let P := shiftedHallPair x y z p q r s
  let E : Finset Good := {p,a}
  let B := insert y E
  let C := insert q P
  have hTL : T ⊆ L := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have pL := Finset.mem_of_mem_erase h.p_mem
  have aL := hTL geo.a_mem
  have bL := hTL geo.b_mem
  have ap : a ≠ p := (Finset.mem_erase.mp geo.a_mem).1
  have hyp := (threeTails_avoids pL).2.1.symm
  have hya := (threeTails_avoids aL).2.1.symm
  have hpq : p ≠ q := (Finset.mem_erase.mp h.p_mem).1
  have Ec : E.card = 2 := by simp [E,Finset.card_insert_of_notMem,ap.symm]
  have hyE : y ∉ E := by simp [E,hyp,hya]
  obtain ⟨pc,pl,noMarket,_,_⟩ := shifted_hall_paid_P_guard ctx h bad
  have hPtoT : P ⊆ T := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have qP : q ∉ P := fun hh => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hPtoT hh))).1 rfl
  have pP : p ∉ P := fun hh => (Finset.mem_erase.mp (hPtoT hh)).1 rfl
  have cSize : C.card = 3 := by rw [Finset.card_insert_of_notMem qP,pc]
  have cSub : C ⊆ L := Finset.insert_subset_iff.mpr ⟨h.q_mem,pl⟩
  have bTot : value v 1 B = v 1 y + v 1 p + v 1 a := by
    rw [value_insert v 1 y E hyE,value_physical_pair v 1 ap.symm]
    ring
  have bFloor : v 1 y ≤ value v 1 B := by linarith [ctx.nonnegative 1 p,ctx.nonnegative 1 a]
  have cTot : value v 2 C = v 2 q + value v 2 P := value_insert v 2 q P qP
  have cFirst := bad.c_expensive
  change v 2 y + v 2 p < value v 2 P at cFirst
  have cMore : v 2 y + v 2 p + v 2 a < value v 2 C := by
    change value v 2 P - v 2 y + v 2 a < v 2 q at cAlert
    linarith [ctx.nonnegative 2 p]
  have cFloor : v 2 y ≤ value v 2 C := by linarith [ctx.nonnegative 2 p,ctx.nonnegative 2 a]
  have tf : Favorite v 2 y := ctx.favorites 2
  have df : Favorite v 3 z := ctx.favorites 3
  have dP : value v 3 P ≤ v 3 z + v 3 b := by
    have hM : P ⊆ T.erase r := Finset.erase_subset _ _
    exact (value_subset_monotone ctx.nonnegative 3 hM).trans
      ((h.d_heads r bad.r_mem).trans (by linarith))
  have dE : value v 3 E ≤ v 3 z + v 3 b := by
    rw [value_physical_pair v 3 ap.symm]
    linarith [df p]
  have dY : ∀ t ∈ E, v 3 y + v 3 t ≤ v 3 z + v 3 b := by
    intro t ht
    rcases Finset.mem_insert.mp ht with he | he
    · rw [he]; linarith [df y]
    · rw [Finset.mem_singleton.mp he]; linarith [df y]
  have cE : value v 2 E ≤ value v 2 C := by
    rw [value_physical_pair v 2 ap.symm]
    linarith [tf p,ctx.nonnegative 2 p]
  have cY : ∀ t ∈ E, v 2 y + v 2 t ≤ value v 2 C := by
    intro t ht
    rcases Finset.mem_insert.mp ht with he | he
    · rw [he]; linarith [ctx.nonnegative 2 a]
    · rw [Finset.mem_singleton.mp he]; linarith [ctx.nonnegative 2 p]
  have aE : value v 0 E ≤ v 0 x :=
    (three_anchors_shared_pure_pair_caps ctx.nonnegative x y z ctx.xy ctx.xz ctx.yz ctx.no_seed 0
      (Or.inl rfl) E (Finset.insert_subset_iff.mpr ⟨pL,Finset.singleton_subset_iff.mpr aL⟩) Ec).le
  have aY : ∀ t ∈ E, v 0 y + v 0 t ≤ v 0 x := by
    intro t ht
    rcases Finset.mem_insert.mp ht with he | he
    · rw [he]; exact (noMarket 0 (Or.inl rfl) p pL pP).le
    · rw [Finset.mem_singleton.mp he]; exact (noMarket 0 (Or.inl rfl) a aL geo.a_not_P).le
  have stock := shifted_hall_remainder_second_stock ctx h geo
  refine shifted_hall_guarded_active_same_width ctx bL B C stock
    (literal_insert_pair_heads 0 E y _ Ec hyE aE aY) ?_
    (literal_insert_pair_heads 3 E y _ Ec hyE dE dY)
    (literal_insert_pair_heads 3 P q _ pc qP dP (fun t ht => by linarith [df t]))
    bFloor cFloor ?_ (literal_insert_pair_heads 2 E y _ Ec hyE cE cY)
  · intro t ht
    have hc : (C.erase t).card = 2 := by rw [Finset.card_erase_of_mem ht,cSize]
    exact (three_anchors_shared_pure_pair_caps ctx.nonnegative x y z ctx.xy ctx.xz ctx.yz ctx.no_seed 0
      (Or.inl rfl) (C.erase t) ((Finset.erase_subset _ _).trans cSub) hc).le
  · intro t ht
    rw [bTot]
    exact bf t ht

end EFXFourThird
