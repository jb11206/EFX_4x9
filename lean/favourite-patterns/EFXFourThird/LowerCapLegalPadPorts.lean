import EFXFourThird.LowerCapStrongBMandatory

/-! Exact literal recuts of the all-legal-pad strong-B wing. The fixed
four-head spending guards require B's pure-three tariff, not false
whole-four affordability at a nongreatest pad. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

set_option maxHeartbeats 2600000 in
theorem lower_cap_legal_A_four_head_spend
    {v : Valuation} {x y z q g : Good} (ctx : OrientedThreeAnchors v x y z)
    (qL : q ∈ threeTails x y z)
    (b3 : ∀ H : Finset Good, H ⊆ threeTails x y z →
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
    · exact (b3 _ ((Finset.erase_subset _ _).trans (uM.trans (Finset.erase_subset _ _)))
        (by rw [Finset.card_erase_of_mem ht,uc])).trans
        ((show v 1 y ≤ v 1 x from ctx.favorites 1 y).trans bF)
    · simpa [X,value] using (value_erase_le v ctx.nonnegative 2 U t ht).trans capC
    · change value v 3 (U.erase t) ≤ value v 3 D
      rw [dV]
      exact pureD _ ((Finset.erase_subset _ _).trans uM) (by rw [Finset.card_erase_of_mem ht,uc])


set_option maxHeartbeats 3900000 in
theorem lower_cap_legal_guarded_five
    {v : Valuation} {x y z q : Good} (ctx : OrientedThreeAnchors v x y z)
    (qL : q ∈ threeTails x y z)
    (cLow : ∀ T : Finset Good, T ⊆ (threeTails x y z).erase q →
      T.card = 4 → value v 2 T < v 2 y)
    (aPay : ∀ g ∈ (threeTails x y z).erase q,
      value v 0 (((threeTails x y z).erase q).erase g) ≤ v 0 x)
    (dPay : ∀ g ∈ (threeTails x y z).erase q,
      value v 3 (((threeTails x y z).erase q).erase g) ≤ v 3 z + v 3 q) :
    HasCompleteEFX v ∨ LowerCapLowFive v x y z q := by
  let L := threeTails x y z
  let M := L.erase q
  let P : Finset Good := {z,q}
  have nzq := (threeTails_avoids qL).2.2.symm
  have pc : P.card = 2 := by simp [P,Finset.card_insert_of_notMem,nzq]
  have pv (i : Agent) : value v i P = v i z + v i q := value_physical_pair v i nzq
  have mCard : M.card = 5 := by
    change ((threeTails x y z).erase q).card = 5
    rw [Finset.card_erase_of_mem qL,threeTails_card x y z ctx.xy ctx.xz ctx.yz]
  have noY : y ∉ M := fun h => (threeTails_avoids (Finset.mem_of_mem_erase h)).2.1 rfl
  have seed : ScalarStock (insert y M) M ({y} : Finset Good) :=
    ⟨Finset.disjoint_singleton_right.mpr noY,by simp [Finset.union_comm]⟩
  have inv := complete_padded_native_cut ctx.xy ctx.xz ctx.yz qL seed
  have bp (fb : ¬ max (v 1 z) (v 1 q) ≤ value v 1 M) (g : Good) (hg : g ∈ M) :
      value v 1 (M.erase g) ≤ v 1 y := by
    have h := (lt_of_not_ge fb).le.trans (max_le ctx.anchor_order (ctx.pure_ceiling q qL))
    exact (value_erase_le v ctx.nonnegative 1 M g hg).trans h
  have cp (g : Good) (hg : g ∈ M) : value v 2 (M.erase g) ≤ v 2 y := by
    exact (cLow _ (Finset.erase_subset _ _) (by rw [Finset.card_erase_of_mem hg,mCard])).le
  have abare (g : Good) (hg : g ∈ P) : v 0 g ≤ value v 0 ({x} : Finset Good) := by
    simpa [value] using (show v 0 g ≤ v 0 x from ctx.favorites 0 g)
  have bbare (g : Good) (hg : g ∈ P) : v 1 g ≤ value v 1 ({y} : Finset Good) := by
    simp only [value, Finset.sum_singleton]
    rcases Finset.mem_insert.mp hg with h | h
    · subst g; exact ctx.anchor_order
    · rw [Finset.mem_singleton.mp h]; exact ctx.pure_ceiling q qL
  have cbare (g : Good) (hg : g ∈ P) : v 2 g ≤ value v 2 ({y} : Finset Good) := by
    simpa [value] using (show v 2 g ≤ v 2 y from ctx.favorites 2 g)
  have affords (i : Agent) (h : max (v i z) (v i q) ≤ value v i M) (g : Good) (hg : g ∈ P) :
      v i g ≤ value v i M := by
    rcases Finset.mem_insert.mp hg with he | he
    · subst g; exact (le_max_left _ _).trans h
    · rw [Finset.mem_singleton.mp he]; exact (le_max_right _ _).trans h
  by_cases fb : max (v 1 z) (v 1 q) ≤ value v 1 M
  · left
    let X : Agent → Finset Good := ![{x},M,{y},P]
    refine finish_two_bare_one_pair_one_wide ctx.nonnegative X inv 1 3 pc.le ?_ ?_ ?_
    · intro j hj hk
      fin_cases j
      · simp [X]
      · exact (hj rfl).elim
      · simp [X]
      · exact (hk rfl).elim
    · intro i hi g hg
      fin_cases i
      · simpa [X,value] using aPay g hg
      · exact (hi rfl).elim
      · simpa [X,value] using cp g hg
      · exact (dPay g hg).trans (le_of_eq (pv 3).symm)
    · intro i hi g hg
      fin_cases i
      · exact abare g hg
      · exact affords 1 fb g hg
      · exact cbare g hg
      · exact (hi rfl).elim
  by_cases fc : max (v 2 z) (v 2 q) ≤ value v 2 M
  · left
    let X : Agent → Finset Good := ![{x},{y},M,P]
    have stock : Complete X := by
      refine shifted_hall_strong_D_permute inv (Equiv.swap (1 : Agent) 2) ?_
      intro j; fin_cases j <;> rfl
    refine finish_two_bare_one_pair_one_wide ctx.nonnegative X stock 2 3 pc.le ?_ ?_ ?_
    · intro j hj hk
      fin_cases j
      · simp [X]
      · simp [X]
      · exact (hj rfl).elim
      · exact (hk rfl).elim
    · intro i hi g hg
      fin_cases i
      · simpa [X,value] using aPay g hg
      · simpa [X,value] using bp fb g hg
      · exact (hi rfl).elim
      · exact (dPay g hg).trans (le_of_eq (pv 3).symm)
    · intro i hi g hg
      fin_cases i
      · exact abare g hg
      · exact bbare g hg
      · exact affords 2 fc g hg
      · exact (hi rfl).elim
  by_cases fd : v 3 z ≤ value v 3 M
  · left
    let X : Agent → Finset Good := ![{x},P,{y},M]
    have stock : Complete X := by
      refine shifted_hall_strong_D_permute inv (Equiv.swap (1 : Agent) 3) ?_
      intro j; fin_cases j <;> rfl
    have bv : value v 1 M < value v 1 P := by
      apply (lt_of_not_ge fb).trans_le
      rw [pv 1]
      exact max_le (le_add_of_nonneg_right (ctx.nonnegative 1 q))
        (le_add_of_nonneg_left (ctx.nonnegative 1 z))
    refine finish_two_bare_one_pair_one_wide ctx.nonnegative X stock 3 1 pc.le ?_ ?_ ?_
    · intro j hj hk
      fin_cases j
      · simp [X]
      · exact (hk rfl).elim
      · simp [X]
      · exact (hj rfl).elim
    · intro i hi g hg
      fin_cases i
      · simpa [X,value] using aPay g hg
      · exact (value_erase_le v ctx.nonnegative 1 M g hg).trans bv.le
      · simpa [X,value] using cp g hg
      · exact (hi rfl).elim
    · intro i hi g hg
      fin_cases i
      · exact abare g hg
      · exact (hi rfl).elim
      · exact cbare g hg
      · exact (show v 3 g ≤ v 3 z from ctx.favorites 3 g).trans fd
  by_cases fa : max (v 0 z) (v 0 q) ≤ value v 0 M
  · left
    let X : Agent → Finset Good := ![M,{x},{y},P]
    have stock : Complete X := by
      refine shifted_hall_strong_D_permute inv (Equiv.swap (0 : Agent) 1) ?_
      intro j; fin_cases j <;> rfl
    refine finish_two_bare_one_pair_one_wide ctx.nonnegative X stock 0 3 pc.le ?_ ?_ ?_
    · intro j hj hk
      fin_cases j
      · exact (hj rfl).elim
      · simp [X]
      · simp [X]
      · exact (hk rfl).elim
    · intro i hi g hg
      fin_cases i
      · exact (hi rfl).elim
      · simpa [X,value] using (bp fb g hg).trans (show v 1 y ≤ v 1 x from ctx.favorites 1 y)
      · simpa [X,value] using cp g hg
      · exact (dPay g hg).trans (le_of_eq (pv 3).symm)
    · intro i hi g hg
      fin_cases i
      · exact affords 0 fa g hg
      · simpa [X,value] using (show v 1 g ≤ v 1 x from ctx.favorites 1 g)
      · exact cbare g hg
      · exact (hi rfl).elim
  exact Or.inr ⟨aPay,dPay,lt_of_not_ge fa,lt_of_not_ge fb,lt_of_not_ge fc,lt_of_not_ge fd⟩


set_option maxHeartbeats 2400000 in
theorem lower_cap_legal_D_five_scalar
    {v : Valuation} {x y z q t : Good} (ctx : OrientedThreeAnchors v x y z)
    (qL : q ∈ threeTails x y z)
    (tLow : v 3 t ≤ v 3 q)
    (pureD : ∀ H : Finset Good, H ⊆ (threeTails x y z).erase q →
      H.card = 3 → value v 3 H ≤ v 3 z + v 3 q)
    (ht : t ∈ (threeTails x y z).erase q)
    (debt : v 3 z + v 3 q < value v 3 (((threeTails x y z).erase q).erase t)) :
    let U := ((threeTails x y z).erase q).erase t
    let Z := insert t ({z,q} : Finset Good)
    Complete (![({x} : Finset Good),{y},U,Z] : Agent → Finset Good) ∧
      ScalarIsEFX v 3 U Z := by
  let L := threeTails x y z
  let M := L.erase q
  let U := M.erase t
  let P : Finset Good := {z,q}
  let Z := insert t P
  have tl := Finset.mem_of_mem_erase ht
  have ntq := (Finset.mem_erase.mp ht).1
  have nto := (threeTails_avoids tl).2.2
  have nqz := (threeTails_avoids qL).2.2.symm
  have pC : P.card = 2 := by simp [P,Finset.card_insert_of_notMem,nqz]
  have tNot : t ∉ P := by simp [P,nto,ntq]
  have uC : U.card = 4 := by
    change ((threeTails x y z).erase q |>.erase t).card = 4
    rw [Finset.card_erase_of_mem ht,Finset.card_erase_of_mem qL,
      threeTails_card x y z ctx.xy ctx.xz ctx.yz]
  have Pval : value v 3 P = v 3 z + v 3 q := value_physical_pair v 3 nqz
  have PZ : value v 3 P ≤ value v 3 Z :=
    value_subset_monotone ctx.nonnegative 3 (Finset.subset_insert _ _)
  have yM : y ∉ M := fun h => (threeTails_avoids (Finset.mem_of_mem_erase h)).2.1 rfl
  have s0 : ScalarStock (insert y M) M ({y} : Finset Good) :=
    ⟨Finset.disjoint_singleton_right.mpr yM,by simp [Finset.union_comm]⟩
  have old := complete_padded_native_cut ctx.xy ctx.xz ctx.yz qL s0
  have before : Complete (![({x} : Finset Good),{y},M,P] : Agent → Finset Good) := by
    refine shifted_hall_strong_D_permute old (Equiv.swap (1 : Agent) 2) ?_
    intro i; fin_cases i <;> rfl
  have pDis : Disjoint P M := by
    apply Finset.disjoint_left.mpr
    intro g gp gm
    rcases Finset.mem_insert.mp gp with he | he
    · subst g; exact (threeTails_avoids (Finset.mem_of_mem_erase gm)).2.2 rfl
    · have heq := Finset.mem_singleton.mp he
      subst g
      exact (Finset.mem_erase.mp gm).1 rfl
  have s1 : ScalarStock (P ∪ M) P M := ⟨pDis,rfl⟩
  have new := complete_recut_last_two before s1.symm (s1.transfer ht).symm
  refine ⟨new,?_,?_⟩
  · intro g hg
    have hh := pureD (U.erase g) ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
      (by rw [Finset.card_erase_of_mem hg,uC])
    exact hh.trans (le_trans (le_of_eq Pval.symm) PZ)
  · refine literal_insert_pair_heads 3 P t (value v 3 U) pC tNot (Pval.le.trans debt.le) ?_
    intro g hg
    rcases Finset.mem_insert.mp hg with he | he
    · subst g
      exact (show v 3 t + v 3 z ≤ v 3 z + v 3 q by linarith [tLow]).trans debt.le
    · rw [Finset.mem_singleton.mp he]
      exact (add_le_add (show v 3 t ≤ v 3 z from ctx.favorites 3 t) le_rfl).trans debt.le


set_option maxHeartbeats 3100000 in
theorem lower_cap_legal_D_five_C_spend
    {v : Valuation} {x y z q t r : Good}
    (ctx : OrientedThreeAnchors v x y z)
    (qL : q ∈ threeTails x y z) (ht : t ∈ (threeTails x y z).erase q)
    (b3 : ∀ H : Finset Good, H ⊆ threeTails x y z →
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
    (fun g hg => (b3 _ ((Finset.erase_subset _ _).trans (um.trans (Finset.erase_subset _ _)))
      (by rw [Finset.card_erase_of_mem hg,uc])).trans bf)
  intro g hg
  rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hg) with he | he
  · subst g; exact ctx.pure_ceiling t tl
  · rcases Finset.mem_insert.mp he with h | h
    · subst g; exact ctx.anchor_order
    · rw [Finset.mem_singleton.mp h]; exact ctx.pure_ceiling q qL


set_option maxHeartbeats 3000000 in
theorem lower_cap_legal_D_five_A_spend
    {v : Valuation} {x y z q t m n : Good}
    (ctx : OrientedThreeAnchors v x y z)
    (qL : q ∈ threeTails x y z) (ht : t ∈ (threeTails x y z).erase q)
    (b3 : ∀ H : Finset Good, H ⊆ threeTails x y z →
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
    · exact (b3 _ ((Finset.erase_subset _ _).trans (uM.trans (Finset.erase_subset _ _)))
        (by rw [Finset.card_erase_of_mem hg,uc])).trans
        ((show v 1 y ≤ v 1 x from ctx.favorites 1 y).trans bf)
    · simpa [X,value] using (value_erase_le v ctx.nonnegative 2 U g hg).trans cU
    · exact (hi rfl).elim


end EFXFourThird
