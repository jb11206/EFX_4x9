import EFXFourThird.ShiftedHallStrongDPureMark

/-! Both physical unmarked pure-D trial stocks. The cardinals are
three and three regardless of which side contains the p mark. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

set_option maxHeartbeats 2800000 in
theorem shifted_hall_strong_D_unmarked_stock
    {v : Valuation} {x y z p q r s t : Good} (ctx : OrientedThreeAnchors v x y z)
    (h : ShiftedHallPaid v x y z p q) (bad : ShiftedHallRefusal v x y z p q r s)
    (ht : t ∈ shiftedHallJ q r s) :
    let P := shiftedHallPair x y z p q r s
    let K := (shiftedHallJ q r s).erase t
    Complete (![{x},insert y K,P,insert t ({z,p} : Finset Good)] : Agent → Finset Good) ∧
    Complete (![{x},insert y ({p,t} : Finset Good),P,insert z K] : Agent → Finset Good) := by
  dsimp
  let L := threeTails x y z
  let P := shiftedHallPair x y z p q r s
  let J := shiftedHallJ q r s
  let K := J.erase t
  let U := insert y K
  let Z := insert t ({z,p} : Finset Good)
  let U' := insert y ({p,t} : Finset Good)
  let Z' := insert z K
  obtain ⟨st,_,jsub⟩ := shifted_hall_greatest_p_stock ctx h bad
  have pL := Finset.mem_of_mem_erase h.p_mem
  have jL : J ⊆ L := jsub.trans (Finset.erase_subset _ _)
  have tL := jL ht
  obtain ⟨tx,ty,tz⟩ := threeTails_avoids tL
  obtain ⟨px,py,pz⟩ := threeTails_avoids pL
  have tp : t ≠ p := (Finset.mem_erase.mp (jsub ht)).1
  have kL : K ⊆ L := (Finset.erase_subset _ _).trans jL
  have yK : y ∉ K := fun hh => (threeTails_avoids (kL hh)).2.1 rfl
  have zK : z ∉ K := fun hh => (threeTails_avoids (kL hh)).2.2 rfl
  have pK : p ∉ K := fun hh => (Finset.mem_erase.mp (jsub (Finset.mem_of_mem_erase hh))).1 rfl
  have tK : t ∉ K := Finset.notMem_erase _ _
  have m := padded_native_mount_inventory ctx.xy ctx.xz ctx.yz pL st.symm
    (show t ∈ insert y J from Finset.mem_insert_of_mem ht)
  have first : Complete (![{x},U,P,Z] : Agent → Finset Good) := by
    rw [Finset.erase_insert_of_ne ty.symm] at m
    exact m
  refine ⟨first,?_⟩
  have pre : Complete (![U,Z,P,{x}] : Agent → Finset Good) := by
    let e := (Equiv.swap (0 : Agent) 1).trans (Equiv.swap (0 : Agent) 3)
    refine shifted_hall_strong_D_permute first e ?_
    intro j
    fin_cases j <;> rfl
  have old : ScalarStock (U ∪ Z) U Z := by
    refine ⟨?_,rfl⟩
    simp only [U,Z,Finset.disjoint_insert_right,Finset.disjoint_singleton_right]
    exact ⟨by simp [ty,tK],by simp [ctx.yz.symm,zK],by simp [py,pK]⟩
  have new : ScalarStock (U ∪ Z) U' Z' := by
    constructor
    · simp only [U',Z',Finset.disjoint_insert_left,Finset.disjoint_singleton_left,Finset.mem_insert,not_or]
      exact ⟨⟨ctx.yz,yK⟩,⟨pz,pK⟩,⟨tz,tK⟩⟩
    · ext g
      simp only [U,Z,U',Z',Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
      tauto
  have post := complete_recut_first_two pre old new
  let e := (Equiv.swap (0 : Agent) 3).trans (Equiv.swap (0 : Agent) 1)
  refine shifted_hall_strong_D_permute post e ?_
  intro j
  fin_cases j <;> rfl

end EFXFourThird
