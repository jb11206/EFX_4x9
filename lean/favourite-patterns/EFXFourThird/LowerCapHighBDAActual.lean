import EFXFourThird.LowerCapHighBDPorts

/-! The last actual A veto of the high-B D-refusal: spend z with its
charged physical coupon, and mount the other coupon on B's x. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

set_option maxHeartbeats 3000000 in
theorem lower_cap_high_B_D_five_A_spend
    {v : Valuation} {x y z q t m n : Good}
    (ctx : OrientedThreeAnchors v x y z)
    (qL : q ∈ threeTails x y z) (ht : t ∈ (threeTails x y z).erase q)
    (bLow : ∀ H : Finset Good, H ⊆ (threeTails x y z).erase q →
      H.card = 4 → value v 1 H < v 1 y)
    (cLow : ∀ H : Finset Good, H ⊆ (threeTails x y z).erase q →
      H.card = 4 → value v 2 H < v 2 y)
    (aOld : value v 0 (((threeTails x y z).erase q).erase t) ≤ v 0 x)
    (dDebt : v 3 z + v 3 q < value v 3 (((threeTails x y z).erase q).erase t))
    (mn : (m = q ∧ n = t) ∨ (m = t ∧ n = q))
    (debt : v 0 x < v 0 z + v 0 m)
    (bank : Complete (![({x} : Finset Good),{y},((threeTails x y z).erase q).erase t,insert t {z,q}] :
      Agent → Finset Good)) :
    HasCompleteEFX v := by
  let L := threeTails x y z
  let M := L.erase q
  let U := M.erase t
  let Z := insert t ({z,q} : Finset Good)
  let A : Finset Good := {z,m}
  let B : Finset Good := {x,n}
  have tL := Finset.mem_of_mem_erase ht
  have tq := (Finset.mem_erase.mp ht).1
  have mL : m ∈ L := by rcases mn with h | h <;> rw [h.1]; exact qL; exact tL
  have nL : n ∈ L := by rcases mn with h | h <;> rw [h.2]; exact tL; exact qL
  have nmn : m ≠ n := by rcases mn with h | h <;> rw [h.1,h.2]; exact tq.symm; exact tq
  obtain ⟨mx,_,mz⟩ := threeTails_avoids mL
  obtain ⟨nx,_,nz⟩ := threeTails_avoids nL
  have notA : n ∉ A := by simp [A,nz,nmn.symm]
  have eq : Z = insert n A := by
    change insert t ({z,q} : Finset Good) = insert n {z,m}
    rcases mn with he | he
    · rw [he.1,he.2]
    · rw [he.1,he.2]
      ext a
      simp [or_comm,or_left_comm,or_assoc]
  have nZ : n ∈ Z := by rw [eq]; exact Finset.mem_insert_self _ _
  have er : Z.erase n = A := by rw [eq,Finset.erase_insert notA]
  have xZ : x ∉ Z := by rw [eq]; simp [A,nx.symm,mx.symm,ctx.xz]
  let e := (Equiv.swap (1 : Agent) 3).trans (Equiv.swap (1 : Agent) 2)
  have prev : Complete (![({x} : Finset Good),Z,{y},U] : Agent → Finset Good) := by
    refine shifted_hall_strong_D_permute bank e ?_
    intro i; fin_cases i <;> rfl
  have s0 : ScalarStock (insert x Z) ({x} : Finset Good) Z :=
    ⟨Finset.disjoint_singleton_left.mpr xZ,by simp⟩
  have s1 : ScalarStock (insert x Z) B A := by
    simpa [er,B,Finset.pair_comm n x] using s0.transfer nZ
  have mid := complete_recut_first_two prev s0 s1
  let X : Agent → Finset Good := ![A,B,{y},U]
  have full : Complete X := by
    refine shifted_hall_strong_D_permute mid (Equiv.swap (0 : Agent) 1) ?_
    intro i; fin_cases i <;> rfl
  have ac : A.card = 2 := by simp [A,Finset.card_insert_of_notMem,mz.symm]
  have bc : B.card = 2 := by simp [B,Finset.card_insert_of_notMem,nx.symm]
  have aq : value v 0 A = v 0 z + v 0 m := value_physical_pair v 0 mz.symm
  have bv : value v 1 B = v 1 x + v 1 n := value_physical_pair v 1 nx.symm
  have af : v 0 x ≤ value v 0 A := by rw [aq]; exact debt.le
  have bf : v 1 x ≤ value v 1 B := by rw [bv]; exact le_add_of_nonneg_right (ctx.nonnegative 1 n)
  have uc : U.card = 4 := by
    change ((threeTails x y z).erase q |>.erase t).card = 4
    rw [Finset.card_erase_of_mem ht,Finset.card_erase_of_mem qL,
      threeTails_card x y z ctx.xy ctx.xz ctx.yz]
  have uM : U ⊆ M := Finset.erase_subset _ _
  have bU : value v 1 U ≤ value v 1 B :=
    (bLow U uM uc).le.trans ((show v 1 y ≤ v 1 x from ctx.favorites 1 y).trans bf)
  have cU := (cLow U uM uc).le
  refine finish_native_one_wide ctx.nonnegative ctx.favorites X full 3 ?_ ?_ ?_
  · intro j hj
    fin_cases j
    · exact ac.le
    · exact bc.le
    · simp [X]
    · exact (hj rfl).elim
  · intro i
    fin_cases i
    · exact af
    · exact bf
    · simp [X,value]
    · exact (le_add_of_nonneg_right (ctx.nonnegative 3 q)).trans dDebt.le
  · intro i hi g hg
    change g ∈ U at hg
    fin_cases i
    · exact (value_erase_le v ctx.nonnegative 0 U g hg).trans (aOld.trans af)
    · exact (value_erase_le v ctx.nonnegative 1 U g hg).trans bU
    · simpa [X,value] using (value_erase_le v ctx.nonnegative 2 U g hg).trans cU
    · exact (hi rfl).elim

end EFXFourThird
