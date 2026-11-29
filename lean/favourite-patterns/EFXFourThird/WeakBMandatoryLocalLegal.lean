import EFXFourThird.WeakBQuartetDOnly

/-! The original all-legal-pad recut with the actual local F pure-three
cap at B, for the weak-B q/p/n mandatory-native branch. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

set_option maxHeartbeats 2600000 in
theorem weak_local_legal_A_four_head_spend
    {v : Valuation} {x y z q g : Good} (ctx : OrientedThreeAnchors v x y z)
    (qL : q ∈ threeTails x y z)
    (b3 : ∀ H : Finset Good, H ⊆ (threeTails x y z).erase q →
      H.card = 3 → value v 1 H ≤ v 1 y)
    (cLow : ∀ T : Finset Good, T ⊆ (threeTails x y z).erase q →
      T.card = 4 → value v 2 T < v 2 y)
    (pureD : ∀ H : Finset Good, H ⊆ (threeTails x y z).erase q →
      H.card = 3 → value v 3 H ≤ v 3 z + v 3 q)
    (hg : g ∈ (threeTails x y z).erase q)
    (aDebt : v 0 x < value v 0 (((threeTails x y z).erase q).erase g)) :
    HasCompleteEFX v := by
  let L := threeTails x y z
  let M := L.erase q
  let U := M.erase g
  let B : Finset Good := {x,g}
  let D : Finset Good := {z,q}
  have gc := Finset.mem_of_mem_erase hg
  have nx := (threeTails_avoids gc).1.symm
  have nz := (threeTails_avoids qL).2.2.symm
  have xM : x ∉ M := fun h => (threeTails_avoids (Finset.mem_of_mem_erase h)).1 rfl
  have yM : y ∉ M := fun h => (threeTails_avoids (Finset.mem_of_mem_erase h)).2.1 rfl
  have stock0 : ScalarStock (insert y M) M ({y} : Finset Good) :=
    ⟨Finset.disjoint_singleton_right.mpr yM,by simp [Finset.union_comm]⟩
  have old := complete_padded_native_cut ctx.xy ctx.xz ctx.yz qL stock0
  have sx : ScalarStock (insert x M) ({x} : Finset Good) M :=
    ⟨Finset.disjoint_singleton_left.mpr xM,by simp⟩
  have sn : ScalarStock (insert x M) B U := by
    simpa [B,U,Finset.pair_comm g x] using sx.transfer hg
  have mid := complete_recut_first_two old sx sn
  let X : Agent → Finset Good := ![U,B,{y},D]
  have bank : Complete X := by
    refine shifted_hall_strong_D_permute mid (Equiv.swap (0 : Agent) 1) ?_
    intro i
    fin_cases i <;> rfl
  have bCard : B.card = 2 := by simp [B,Finset.card_insert_of_notMem,nx]
  have dCard : D.card = 2 := by simp [D,Finset.card_insert_of_notMem,nz]
  have bV : value v 1 B = v 1 x + v 1 g := value_physical_pair v 1 nx
  have dV : value v 3 D = v 3 z + v 3 q := value_physical_pair v 3 nz
  have bF : v 1 x ≤ value v 1 B := by rw [bV]; exact le_add_of_nonneg_right (ctx.nonnegative 1 g)
  have uc : U.card = 4 := by
    change ((threeTails x y z).erase q |>.erase g).card = 4
    rw [Finset.card_erase_of_mem hg,Finset.card_erase_of_mem qL,
      threeTails_card x y z ctx.xy ctx.xz ctx.yz]
  have uM : U ⊆ M := Finset.erase_subset _ _
  have capC := (cLow U uM uc).le
  refine finish_native_one_wide ctx.nonnegative ctx.favorites X bank 0 ?_ ?_ ?_
  · intro i ni
    fin_cases i
    · exact (ni rfl).elim
    · exact bCard.le
    · simp [X]
    · exact dCard.le
  · intro i
    fin_cases i
    · exact aDebt.le
    · exact bF
    · simp [X,value]
    · change v 3 z ≤ value v 3 D
      rw [dV]
      exact le_add_of_nonneg_right (ctx.nonnegative 3 q)
  · intro i ni t ht
    change t ∈ U at ht
    fin_cases i
    · exact (ni rfl).elim
    · exact (b3 _ ((Finset.erase_subset _ _).trans uM)
        (by rw [Finset.card_erase_of_mem ht,uc])).trans
        ((show v 1 y ≤ v 1 x from ctx.favorites 1 y).trans bF)
    · simpa [X,value] using (value_erase_le v ctx.nonnegative 2 U t ht).trans capC
    · change value v 3 (U.erase t) ≤ value v 3 D
      rw [dV]
      exact pureD _ ((Finset.erase_subset _ _).trans uM) (by rw [Finset.card_erase_of_mem ht,uc])




set_option maxHeartbeats 3100000 in
theorem weak_local_legal_D_five_C_spend
    {v : Valuation} {x y z q t r : Good}
    (ctx : OrientedThreeAnchors v x y z)
    (qL : q ∈ threeTails x y z) (ht : t ∈ (threeTails x y z).erase q)
    (b3 : ∀ H : Finset Good, H ⊆ (threeTails x y z).erase q →
      H.card = 3 → value v 1 H ≤ v 1 y)
    (cLow : ∀ H : Finset Good, H ⊆ (threeTails x y z).erase q →
      H.card = 4 → value v 2 H < v 2 y)
    (aA : value v 0 (((threeTails x y z).erase q).erase t) ≤ v 0 x)
    (dDebt : v 3 z + v 3 q < value v 3 (((threeTails x y z).erase q).erase t))
    (rMem : r ∈ insert t ({z,q} : Finset Good))
    (cDebt : v 2 y < value v 2 ((insert t ({z,q} : Finset Good)).erase r))
    (bank : Complete (![({x} : Finset Good),{y},((threeTails x y z).erase q).erase t,insert t {z,q}] :
      Agent → Finset Good)) :
    HasCompleteEFX v := by
  let L := threeTails x y z
  let M := L.erase q
  let U := M.erase t
  let P : Finset Good := {z,q}
  let Z := insert t P
  let B : Finset Good := {y,r}
  let C := Z.erase r
  have tl := Finset.mem_of_mem_erase ht
  have zq := (threeTails_avoids qL).2.2.symm
  have ntq := (Finset.mem_erase.mp ht).1
  have tz := (threeTails_avoids tl).2.2
  have zcard : Z.card = 3 := by
    have nt : t ∉ P := by simp [P,tz,ntq]
    have pc : P.card = 2 := by simp [P,Finset.card_insert_of_notMem,zq]
    change (insert t P).card = 3
    rw [Finset.card_insert_of_notMem nt,pc]
  have yc : y ∉ Z := by
    have ty := (threeTails_avoids tl).2.1
    have qy := (threeTails_avoids qL).2.1
    simp [Z,P,ty.symm,qy.symm,ctx.yz]
  have nr : y ≠ r := fun h => yc (h.symm ▸ rMem)
  let e := ((Equiv.swap (0 : Agent) 1).trans (Equiv.swap (0 : Agent) 3)).trans (Equiv.swap (0 : Agent) 2)
  have old : Complete (![({y} : Finset Good),Z,{x},U] : Agent → Finset Good) := by
    refine shifted_hall_strong_D_permute bank e ?_
    intro i; fin_cases i <;> rfl
  have oldS : ScalarStock (insert y Z) ({y} : Finset Good) Z :=
    ⟨Finset.disjoint_singleton_left.mpr yc,by simp⟩
  have fresh : ScalarStock (insert y Z) B C := by
    simpa [B,C,Finset.pair_comm r y] using oldS.transfer rMem
  have mid := complete_recut_first_two old oldS fresh
  have done : Complete (![({x} : Finset Good),B,C,U] : Agent → Finset Good) := by
    let e' := (Equiv.swap (0 : Agent) 2).trans (Equiv.swap (0 : Agent) 1)
    refine shifted_hall_strong_D_permute mid e' ?_
    intro j; fin_cases j <;> rfl
  have bc : B.card = 2 := by simp [B,Finset.card_insert_of_notMem,nr]
  have cc : C.card = 2 := by change (Z.erase r).card = 2; rw [Finset.card_erase_of_mem rMem,zcard]
  have uc : U.card = 4 := by
    change ((threeTails x y z).erase q |>.erase t).card = 4
    rw [Finset.card_erase_of_mem ht,Finset.card_erase_of_mem qL,
      threeTails_card x y z ctx.xy ctx.xz ctx.yz]
  have um : U ⊆ M := Finset.erase_subset _ _
  have cU := (cLow U um uc).le
  have bf : v 1 y ≤ value v 1 B :=
    atom_le_whole_of_member ctx.nonnegative 1 B (Finset.mem_insert_self _ _)
  have cf : v 2 y ≤ value v 2 C := cDebt.le
  have df : v 3 z ≤ value v 3 U :=
    (le_add_of_nonneg_right (ctx.nonnegative 3 q)).trans dDebt.le
  refine shifted_hall_strong_D_fixed_owners ctx B C U done cc.le bf cf df ?_
    (small_bundle_head_le_favorite v ctx.nonnegative 0 x (ctx.favorites 0) B bc.le)
    (fun g hg => (value_erase_le v ctx.nonnegative 0 U g hg).trans aA)
    (fun g hg => (small_bundle_head_le_favorite v ctx.nonnegative 2 y (ctx.favorites 2) B bc.le g hg).trans cf)
    (fun g hg => (value_erase_le v ctx.nonnegative 2 U g hg).trans (cU.trans cf))
    (fun g hg => (small_bundle_head_le_favorite v ctx.nonnegative 3 z (ctx.favorites 3) B bc.le g hg).trans df)
    (fun g hg => (b3 _ ((Finset.erase_subset _ _).trans um)
      (by rw [Finset.card_erase_of_mem hg,uc])).trans bf)
  intro g hg
  rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hg) with he | he
  · subst g; exact ctx.pure_ceiling t tl
  · rcases Finset.mem_insert.mp he with h | h
    · subst g; exact ctx.anchor_order
    · rw [Finset.mem_singleton.mp h]; exact ctx.pure_ceiling q qL




set_option maxHeartbeats 3000000 in
theorem weak_local_legal_D_five_A_spend
    {v : Valuation} {x y z q t m n : Good}
    (ctx : OrientedThreeAnchors v x y z)
    (qL : q ∈ threeTails x y z) (ht : t ∈ (threeTails x y z).erase q)
    (b3 : ∀ H : Finset Good, H ⊆ (threeTails x y z).erase q →
      H.card = 3 → value v 1 H ≤ v 1 y)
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
    · exact (b3 _ ((Finset.erase_subset _ _).trans uM)
        (by rw [Finset.card_erase_of_mem hg,uc])).trans
        ((show v 1 y ≤ v 1 x from ctx.favorites 1 y).trans bf)
    · simpa [X,value] using (value_erase_le v ctx.nonnegative 2 U g hg).trans cU
    · exact (hi rfl).elim



theorem weak_local_legal_pad_mandatory_at_C
    {v : Valuation} {x y z p : Good} (ctx : OrientedThreeAnchors v x y z)
    (pad : LowerCapLegalPad v x y z p)
    (b3 : ∀ H : Finset Good, H ⊆ (threeTails x y z).erase p → H.card = 3 → value v 1 H ≤ v 1 y)
    (noHall : ∀ a b : Good, ¬ ShiftedHallPaid v x y z a b)
    (G : Finset Good) (gL : G ⊆ threeTails x y z) (gc : G.card ≤ 4)
    (paid : v 2 y ≤ value v 2 G) : p ∈ G := by
  by_contra pNot
  let F := (threeTails x y z).erase p
  have gf : G ⊆ F := by
    intro g hg
    exact Finset.mem_erase.mpr ⟨fun he => pNot (he ▸ hg),gL hg⟩
  have fc : F.card = 5 := by
    change ((threeTails x y z).erase p).card = 5
    rw [Finset.card_erase_of_mem pad.native,threeTails_card x y z ctx.xy ctx.xz ctx.yz]
  obtain ⟨T,gT,tf,tc⟩ := Finset.exists_subsuperset_card_eq gf gc (by omega : 4 ≤ F.card)
  obtain ⟨a,ha,eq⟩ := shifted_hall_pure_quartet_omission ctx pad.native T tf tc
  apply noHall a p
  refine ⟨pad.native,ha,?_,?_,?_⟩
  · rw [eq]
    exact paid.trans (value_subset_monotone ctx.nonnegative 2 gT)
  · intro g hg
    rw [eq] at hg ⊢
    have q := b3 (T.erase g) ((Finset.erase_subset _ _).trans tf)
      (by rw [Finset.card_erase_of_mem hg,tc])
    exact q.trans (le_add_of_nonneg_right (ctx.nonnegative 1 a))
  · intro g hg
    rw [eq] at hg ⊢
    exact pad.pays _ ((Finset.erase_subset _ _).trans tf)
      (by rw [Finset.card_erase_of_mem hg,tc])


set_option maxHeartbeats 3500000 in
theorem weak_local_legal_five_reduction
    {v : Valuation} {x y z q : Good} (ctx : OrientedThreeAnchors v x y z)
    (pad : LowerCapLegalPad v x y z q)
    (b3 : ∀ H : Finset Good, H ⊆ (threeTails x y z).erase q → H.card = 3 → value v 1 H ≤ v 1 y)
    (noHall : ∀ a p : Good, ¬ ShiftedHallPaid v x y z a p) :
    HasCompleteEFX v ∨ LowerCapLowFive v x y z q := by
  let L := threeTails x y z
  let M := L.erase q
  have qL := pad.native
  have pureD := pad.pays
  have cLow (H : Finset Good) (hf : H ⊆ M) (hc : H.card = 4) : value v 2 H < v 2 y := by
    by_contra! cPaid
    have mark := weak_local_legal_pad_mandatory_at_C ctx pad b3 noHall H
      (hf.trans (Finset.erase_subset _ _)) hc.le cPaid
    exact Finset.notMem_erase _ _ (hf mark)
  by_cases aPay : ∀ g ∈ M, value v 0 (M.erase g) ≤ v 0 x
  swap
  · left
    push Not at aPay
    obtain ⟨g,hg,fee⟩ := aPay
    exact weak_local_legal_A_four_head_spend ctx qL b3 cLow pureD hg fee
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
    exact weak_local_legal_D_five_C_spend ctx qL ht b3 cLow (aPay t ht) debt hr cd bank
  by_cases aQ : v 0 x < v 0 z + v 0 q
  · exact weak_local_legal_D_five_A_spend ctx qL ht b3 cLow (aPay t ht) debt
      (Or.inl ⟨rfl,rfl⟩) aQ bank
  by_cases aT : v 0 x < v 0 z + v 0 t
  · exact weak_local_legal_D_five_A_spend ctx qL ht b3 cLow (aPay t ht) debt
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


end EFXFourThird
