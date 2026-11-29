import EFXFourThird.LowerCapYQuartetDScalar

/-! The charged A pair in the only-D-refuses wing. The leftover physical
label moves onto B's x; the actual D triple keeps its literal guards. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

set_option maxHeartbeats 2600000 in
theorem lower_cap_y_quartet_D_actual_A_spend
    {v : Valuation} {x y z q t m n : Good} {P K : Finset Good}
    (ctx : OrientedThreeAnchors v x y z) (cut : LowerCapYQuartet v x y z q P K)
    (qL : q ∈ threeTails x y z)
    (ht : t ∈ K)
    (mn : (m = q ∧ n = t) ∨ (m = t ∧ n = q))
    (bank : Complete (![({x} : Finset Good),P,insert y (K.erase t),insert t {z,q}] :
      Agent → Finset Good))
    (aDebt : v 0 x < v 0 z + v 0 m)
    (aOld : ∀ g ∈ insert y K, value v 0 ((insert y K).erase g) ≤ v 0 x)
    (cOld : ∀ g ∈ insert y K, value v 2 ((insert y K).erase g) ≤ value v 2 P)
    (cFloor : v 2 y ≤ value v 2 P)
    (dFloor : v 3 z ≤ value v 3 (insert y (K.erase t))) :
    HasCompleteEFX v := by
  let L := threeTails x y z
  let Y := insert y (K.erase t)
  let Z := insert t ({z,q} : Finset Good)
  let A : Finset Good := {z,m}
  let B : Finset Good := {x,n}
  have pL : P ⊆ L := cut.pPure.trans (Finset.erase_subset _ _)
  have tL : t ∈ L := Finset.mem_of_mem_erase (cut.kPure ht)
  have ntq := (Finset.mem_erase.mp (cut.kPure ht)).1
  have ml : m ∈ L := by rcases mn with e | e <;> rw [e.1]; exact qL; exact tL
  have nl : n ∈ L := by rcases mn with e | e <;> rw [e.2]; exact tL; exact qL
  have nmn : m ≠ n := by rcases mn with e | e <;> rw [e.1,e.2]; exact ntq.symm; exact ntq
  have zm := (threeTails_avoids ml).2.2.symm
  have xn := (threeTails_avoids nl).1.symm
  have zn := (threeTails_avoids nl).2.2.symm
  have nza : n ∉ A := by simp [A,zn.symm,nmn.symm]
  have zeq : Z = insert n A := by
    change insert t ({z,q} : Finset Good) = insert n {z,m}
    rcases mn with e | e
    · rw [e.1,e.2]
    · rw [e.1,e.2]
      ext d
      simp [Z,A,or_comm,or_left_comm,or_assoc]
  have nZ : n ∈ Z := by rw [zeq]; exact Finset.mem_insert_self _ _
  have er : Z.erase n = A := by rw [zeq,Finset.erase_insert nza]
  have nxZ : x ∉ Z := by
    rw [zeq]
    simp [A,xn,ctx.xz,(threeTails_avoids ml).1.symm]
  let perm := (Equiv.swap (1 : Agent) 3).trans (Equiv.swap (1 : Agent) 2)
  have prev : Complete (![({x} : Finset Good),Z,P,Y] : Agent → Finset Good) := by
    refine shifted_hall_strong_D_permute bank perm ?_
    intro j
    fin_cases j <;> rfl
  have h1 : ScalarStock (insert x Z) ({x} : Finset Good) Z :=
    ⟨Finset.disjoint_singleton_left.mpr nxZ,by simp⟩
  have h2 : ScalarStock (insert x Z) B A := by
    have s := h1.transfer nZ
    rw [er,show (insert n ({x} : Finset Good)) = B from Finset.pair_comm n x] at s
    exact s
  have mid := complete_recut_first_two prev h1 h2
  let X : Agent → Finset Good := ![A,B,P,Y]
  have full : Complete X := by
    refine shifted_hall_strong_D_permute mid (Equiv.swap (0 : Agent) 1) ?_
    intro j
    fin_cases j <;> rfl
  have aCard : A.card = 2 := by simp [A,Finset.card_insert_of_notMem,zm]
  have bCard : B.card = 2 := by simp [B,Finset.card_insert_of_notMem,xn]
  have aV : value v 0 A = v 0 z + v 0 m := value_physical_pair v 0 zm
  have bV : value v 1 B = v 1 x + v 1 n := value_physical_pair v 1 xn
  have aFloor : v 0 x ≤ value v 0 A := by linarith
  have bFloor : v 1 x ≤ value v 1 B := by linarith [ctx.nonnegative 1 n]
  have bP : value v 1 P ≤ v 1 x :=
    (three_anchors_shared_pure_pair_caps ctx.nonnegative x y z ctx.xy ctx.xz ctx.yz
      ctx.no_seed 1 (Or.inr rfl) P pL cut.pCard).le
  have yEq : Y = (insert y K).erase t :=
    (Finset.erase_insert_of_ne (threeTails_avoids tL).2.1.symm).symm
  refine finish_native_one_wide ctx.nonnegative ctx.favorites X full 3 ?_ ?_ ?_
  · intro j hj
    fin_cases j
    · exact aCard.le
    · exact bCard.le
    · exact cut.pCard.le
    · exact (hj rfl).elim
  · intro i
    fin_cases i
    · exact aFloor
    · exact bFloor
    · exact cFloor
    · exact dFloor
  · intro i hi g hg
    change g ∈ Y at hg
    have hT : t ∈ insert y K := Finset.mem_insert_of_mem ht
    fin_cases i
    · exact (value_erase_le v ctx.nonnegative 0 Y g hg).trans
        (by rw [yEq]; exact (aOld t hT).trans aFloor)
    · exact (value_erase_le v ctx.nonnegative 1 Y g hg).trans
        (by rw [yEq]; exact (cut.bPay t hT).trans (bP.trans bFloor))
    · exact (value_erase_le v ctx.nonnegative 2 Y g hg).trans (by rw [yEq]; exact cOld t hT)
    · exact (hi rfl).elim

end EFXFourThird
