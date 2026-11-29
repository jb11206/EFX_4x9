import EFXFourThird.LowerCapHighBDScalar

/-! High-B D-refusal pieces: the whole chooser with two genuinely bare
spectators, and C's actual charged pair spend. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

set_option maxHeartbeats 2400000 in
theorem lower_cap_high_B_two_bare_D_cut
    {v : Valuation} {x y z : Good} (ctx : OrientedThreeAnchors v x y z)
    (U V : Finset Good) (old : Complete (![({x} : Finset Good),{y},U,V] : Agent → Finset Good))
    (ds : ScalarIsEFX v 3 U V)
    (aU : ∀ g ∈ U, value v 0 (U.erase g) ≤ v 0 x)
    (aV : ∀ g ∈ V, value v 0 (V.erase g) ≤ v 0 x)
    (cU : ∀ g ∈ U, value v 2 (U.erase g) ≤ v 2 y)
    (cV : ∀ g ∈ V, value v 2 (V.erase g) ≤ v 2 y) :
    HasCompleteEFX v := by
  have finish (B D : Finset Good)
      (bank : Complete (![({x} : Finset Good),B,{y},D] : Agent → Finset Good))
      (choice : value v 1 D ≤ value v 1 B)
      (da : ∀ g ∈ B, value v 3 (B.erase g) ≤ value v 3 D)
      (aB : ∀ g ∈ B, value v 0 (B.erase g) ≤ v 0 x)
      (aD : ∀ g ∈ D, value v 0 (D.erase g) ≤ v 0 x)
      (cB : ∀ g ∈ B, value v 2 (B.erase g) ≤ v 2 y)
      (cD : ∀ g ∈ D, value v 2 (D.erase g) ≤ v 2 y) :
      HasCompleteEFX v := by
    let X : Agent → Finset Good := ![{x},B,{y},D]
    refine ⟨X,bank,?_⟩
    intro i j g hg
    fin_cases j
    · have he : g = x := by simpa [X] using hg
      subst g
      simpa [X,value] using value_nonnegative v ctx.nonnegative i (X i)
    · change g ∈ B at hg
      fin_cases i
      · simpa [X,value] using aB g hg
      · exact value_erase_le v ctx.nonnegative 1 B g hg
      · simpa [X,value] using cB g hg
      · exact da g hg
    · have he : g = y := by simpa [X] using hg
      subst g
      simpa [X,value] using value_nonnegative v ctx.nonnegative i (X i)
    · change g ∈ D at hg
      fin_cases i
      · simpa [X,value] using aD g hg
      · exact (value_erase_le v ctx.nonnegative 1 D g hg).trans choice
      · simpa [X,value] using cD g hg
      · exact value_erase_le v ctx.nonnegative 3 D g hg
  by_cases ch : value v 1 U ≤ value v 1 V
  · apply finish V U _ ch ds.2 aV aU cV cU
    let e := (Equiv.swap (1 : Agent) 3).trans (Equiv.swap (1 : Agent) 2)
    refine shifted_hall_strong_D_permute old e ?_
    intro j; fin_cases j <;> rfl
  · apply finish U V _ (le_of_lt (lt_of_not_ge ch)) ds.1 aU aV cU cV
    refine shifted_hall_strong_D_permute old (Equiv.swap (1 : Agent) 2) ?_
    intro j; fin_cases j <;> rfl

set_option maxHeartbeats 3100000 in
theorem lower_cap_high_B_D_five_C_spend
    {v : Valuation} {x y z q t r : Good}
    (ctx : OrientedThreeAnchors v x y z)
    (qL : q ∈ threeTails x y z) (ht : t ∈ (threeTails x y z).erase q)
    (bLow : ∀ H : Finset Good, H ⊆ (threeTails x y z).erase q →
      H.card = 4 → value v 1 H < v 1 y)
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
  have bU := (bLow U um uc).le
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
    (fun g hg => (value_erase_le v ctx.nonnegative 1 U g hg).trans (bU.trans bf))
  intro g hg
  rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hg) with he | he
  · subst g; exact ctx.pure_ceiling t tl
  · rcases Finset.mem_insert.mp he with h | h
    · subst g; exact ctx.anchor_order
    · rw [Finset.mem_singleton.mp h]; exact ctx.pure_ceiling q qL

end EFXFourThird
