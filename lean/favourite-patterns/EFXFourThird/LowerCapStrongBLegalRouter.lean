import EFXFourThird.LowerCapLegalPadPorts

/-! All legal omissions in the strong-B lower-cap low-five branch.
The chosen minimum D deletion buys the actual shifted candidate, and
B can whole-choose against two bare tested guards. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

set_option maxHeartbeats 3500000 in
theorem lower_cap_legal_five_reduction
    {v : Valuation} {x y z q : Good} (ctx : OrientedThreeAnchors v x y z)
    (pad : LowerCapLegalPad v x y z q)
    (b3 : ∀ H : Finset Good, H ⊆ threeTails x y z → H.card = 3 → value v 1 H ≤ v 1 y)
    (noHall : ∀ a p : Good, ¬ ShiftedHallPaid v x y z a p) :
    HasCompleteEFX v ∨ LowerCapLowFive v x y z q := by
  let L := threeTails x y z
  let M := L.erase q
  have qL := pad.native
  have pureD := pad.pays
  have cLow (H : Finset Good) (hf : H ⊆ M) (hc : H.card = 4) : value v 2 H < v 2 y := by
    by_contra! cPaid
    have mark := lower_cap_legal_pad_mandatory_at_C ctx pad b3 noHall H
      (hf.trans (Finset.erase_subset _ _)) hc.le cPaid
    exact Finset.notMem_erase _ _ (hf mark)
  by_cases aPay : ∀ g ∈ M, value v 0 (M.erase g) ≤ v 0 x
  swap
  · left
    push Not at aPay
    obtain ⟨g,hg,fee⟩ := aPay
    exact lower_cap_legal_A_four_head_spend ctx qL b3 cLow pureD hg fee
  by_cases dPay : ∀ g ∈ M, value v 3 (M.erase g) ≤ v 3 z + v 3 q
  · exact lower_cap_legal_guarded_five ctx qL cLow aPay dPay
  left
  push Not at dPay
  obtain ⟨g,hg,dRefuse⟩ := dPay
  obtain ⟨t,ht,tMin⟩ := Finset.exists_min_image M (v 3) ⟨g,hg⟩
  have debt : v 3 z + v 3 q < value v 3 (M.erase t) := by
    linarith [value_erase v 3 g M hg,value_erase v 3 t M ht,tMin g hg]
  obtain ⟨a,ha,aLow⟩ := pad.cheap
  have tLow := (tMin a ha).trans aLow
  obtain ⟨bank,ds⟩ := lower_cap_legal_D_five_scalar ctx qL tLow pureD ht debt
  let U := M.erase t
  let P := ({z,q} : Finset Good)
  let Z := insert t P
  by_cases cAccept : ∀ g ∈ Z, value v 2 (Z.erase g) ≤ v 2 y
  swap
  · push Not at cAccept
    obtain ⟨r,hr,cd⟩ := cAccept
    exact lower_cap_legal_D_five_C_spend ctx qL ht b3 cLow (aPay t ht) debt hr cd bank
  by_cases aQ : v 0 x < v 0 z + v 0 q
  · exact lower_cap_legal_D_five_A_spend ctx qL ht b3 cLow (aPay t ht) debt
      (Or.inl ⟨rfl,rfl⟩) aQ bank
  by_cases aT : v 0 x < v 0 z + v 0 t
  · exact lower_cap_legal_D_five_A_spend ctx qL ht b3 cLow (aPay t ht) debt
      (Or.inr ⟨rfl,rfl⟩) aT bank
  have uc : U.card = 4 := by
    change ((threeTails x y z).erase q |>.erase t).card = 4
    rw [Finset.card_erase_of_mem ht,Finset.card_erase_of_mem qL,
      threeTails_card x y z ctx.xy ctx.xz ctx.yz]
  have uh := (cLow U (Finset.erase_subset _ _) uc).le
  have tl := Finset.mem_of_mem_erase ht
  have zn := (threeTails_avoids qL).2.2.symm
  have tq := (Finset.mem_erase.mp ht).1
  have pc : P.card = 2 := by simp [P,Finset.card_insert_of_notMem,zn]
  have tnp : t ∉ P := by simp [P,(threeTails_avoids tl).2.2,tq]
  have ap : value v 0 P ≤ v 0 x := by
    rw [show P = ({z,q} : Finset Good) from rfl,value_physical_pair v 0 zn]
    exact le_of_not_gt aQ
  have az : ∀ g ∈ Z, value v 0 (Z.erase g) ≤ v 0 x := by
    refine literal_insert_pair_heads 0 P t _ pc tnp ap ?_
    intro p hp
    rcases Finset.mem_insert.mp hp with he | he
    · subst p; linarith [le_of_not_gt aT]
    · rw [Finset.mem_singleton.mp he]
      have sub : ({t,q} : Finset Good) ⊆ L :=
        Finset.insert_subset tl (Finset.singleton_subset_iff.mpr qL)
      have cc : ({t,q} : Finset Good).card = 2 := by simp [Finset.card_insert_of_notMem,tq]
      have hb := three_anchors_shared_pure_pair_caps ctx.nonnegative x y z ctx.xy ctx.xz ctx.yz
        ctx.no_seed 0 (Or.inl rfl) _ sub cc
      rw [value_physical_pair v 0 tq] at hb
      exact hb.le
  exact lower_cap_high_B_two_bare_D_cut ctx U Z bank ds
    (fun g hg => (value_erase_le v ctx.nonnegative 0 U g hg).trans (aPay t ht))
    az (fun g hg => (value_erase_le v ctx.nonnegative 2 U g hg).trans uh) cAccept

theorem lower_cap_strong_B_reduce_to_three_mandatory
    {v : Valuation} {x y z q : Good} (ctx : OrientedThreeAnchors v x y z)
    (dCap : NativePurePairCap v 3 z (threeTails x y z))
    (qL : q ∈ threeTails x y z) (rq : LowerCapLowFive v x y z q)
    (b3 : ∀ H : Finset Good, H ⊆ threeTails x y z → H.card = 3 → value v 1 H ≤ v 1 y)
    (noHall : ∀ a p : Good, ¬ ShiftedHallPaid v x y z a p) :
    HasCompleteEFX v ∨ ∃ m n : Good,
      m ∈ (threeTails x y z).erase q ∧ n ∈ ((threeTails x y z).erase q).erase m ∧
      (∀ a ∈ (threeTails x y z).erase q, v 3 a ≤ v 3 m) ∧
      (∀ a ∈ ((threeTails x y z).erase q).erase m, v 3 a ≤ v 3 n) ∧
      ∀ (i : Agent) (H : Finset Good), H ⊆ threeTails x y z →
        (q ∉ H ∨ m ∉ H ∨ n ∉ H) → value v i H < v i z := by
  obtain ⟨m,n,hm,hn,mMax,nMax,mp,np⟩ := lower_cap_legal_second_and_third ctx dCap qL
  rcases lower_cap_legal_five_reduction ctx mp b3 noHall with y | rm
  · exact Or.inl y
  rcases lower_cap_legal_five_reduction ctx np b3 noHall with y | rn
  · exact Or.inl y
  exact Or.inr ⟨m,n,hm,hn,mMax,nMax,lower_cap_three_mandatory_below_z ctx qL hm hn rq rm rn⟩

end EFXFourThird
