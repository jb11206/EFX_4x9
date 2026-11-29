import EFXFourThird.LowerCapPureFourDSorted

/-! The pure-four cardinality proof's only-D endpoint. Two naked guards
accept the actual pure heads; a refusing mixed head is paid physically. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem lower_cap_D_pure_cut_stock
    {v : Valuation} {x y z : Good} (ctx : OrientedThreeAnchors v x y z)
    {U Z : Finset Good} (stock : ScalarStock (insert z (threeTails x y z)) U Z) :
    Complete (![({x} : Finset Good),{y},U,Z] : Agent → Finset Good) := by
  let L := threeTails x y z
  have nx : x ∉ insert z L := by
    have xp : x ∉ L := fun h => (threeTails_avoids h).1 rfl
    simp [ctx.xz,xp]
  have ny : y ∉ insert z L := by
    have yp : y ∉ L := fun h => (threeTails_avoids h).2.1 rfl
    simp [ctx.yz,yp]
  have nz : z ∉ L := fun h => (threeTails_avoids h).2.2 rfl
  have disXU := Finset.disjoint_singleton_left.mpr (fun h => nx (stock.left_subset h))
  have disXZ := Finset.disjoint_singleton_left.mpr (fun h => nx (stock.right_subset h))
  have disYU := Finset.disjoint_singleton_left.mpr (fun h => ny (stock.left_subset h))
  have disYZ := Finset.disjoint_singleton_left.mpr (fun h => ny (stock.right_subset h))
  have disXY : Disjoint ({x} : Finset Good) {y} := by simp [ctx.xy]
  have sum : U.card + Z.card = 7 := by
    rw [← Finset.card_union_of_disjoint stock.disjoint,stock.union_eq,Finset.card_insert_of_notMem nz,
      threeTails_card x y z ctx.xy ctx.xz ctx.yz]
  apply complete_of_disjoint_card
  · intro i j ne
    fin_cases i <;> fin_cases j
    all_goals
      first
      | contradiction
      | exact disXY
      | exact disXY.symm
      | exact disXU
      | exact disXU.symm
      | exact disXZ
      | exact disXZ.symm
      | exact disYU
      | exact disYU.symm
      | exact disYZ
      | exact disYZ.symm
      | exact stock.disjoint
      | exact stock.disjoint.symm
  · rw [Fin.sum_univ_four]
    change ({x} : Finset Good).card + ({y} : Finset Good).card + U.card + Z.card = 9
    simp only [Finset.card_singleton]
    omega

set_option maxHeartbeats 4300000 in
theorem lower_cap_pure_four_only_D_finish
    {v : Valuation} {x y z : Good} (ctx : OrientedThreeAnchors v x y z)
    {k : ℕ} (k4 : 4 ≤ k) {U Z : Finset Good}
    (cut : PureFourDActualCut v x y z k U Z)
    (caps : ∀ i, i ≠ 3 → ∀ W : Finset Good, W ⊆ threeTails x y z →
      W.card ≤ k → value v i W ≤ v i (lowerNativeTariffs x y z i)) :
    HasCompleteEFX v := by
  let L := threeTails x y z
  have bank := lower_cap_D_pure_cut_stock ctx cut.stock
  have pureGuard (i : Agent) (ni : i ≠ 3) (g : Good) (hg : g ∈ U) :
      value v i (U.erase g) ≤ v i (lowerNativeTariffs x y z i) := by
    apply caps i ni _ ((Finset.erase_subset _ _).trans cut.uPure)
    rw [Finset.card_erase_of_mem hg]
    have h := cut.uSize
    omega
  have no030 : (0 : Agent) ≠ 3 := by decide
  have no130 : (1 : Agent) ≠ 3 := by decide
  have no230 : (2 : Agent) ≠ 3 := by decide
  have b3 (W : Finset Good) (wL : W ⊆ L) (wc : W.card = 3) : value v 1 W ≤ v 1 y :=
    caps 1 no130 W wL (by omega)
  by_cases light : Z.card ≤ 2
  · exact lower_cap_high_B_two_bare_D_cut ctx U Z bank cut.scalar
      (pureGuard 0 no030)
      (small_bundle_head_le_favorite v ctx.nonnegative 0 x (ctx.favorites 0) Z light)
      (pureGuard 2 no230)
      (small_bundle_head_le_favorite v ctx.nonnegative 2 y (ctx.favorites 2) Z light)
  obtain ⟨uc,zc,q,hq,nqz,dDebt⟩ := cut.wideOnlyFour (by omega)
  have cutZ : (Z.erase z).card = 2 := by rw [Finset.card_erase_of_mem cut.zAnchor,zc]
  have qq : q ∈ Z.erase z := Finset.mem_erase.mpr ⟨nqz,hq⟩
  have one : ((Z.erase z).erase q).card = 1 := by rw [Finset.card_erase_of_mem qq,cutZ]
  obtain ⟨t,te⟩ := Finset.card_eq_one.mp one
  have tt : t ∈ (Z.erase z).erase q := by simp [te]
  have tq := (Finset.mem_erase.mp tt).1
  have t0 := Finset.mem_of_mem_erase tt
  have tz := (Finset.mem_erase.mp t0).1
  have qt : Z.erase z = {q,t} := by
    have he := Finset.insert_erase qq
    rw [te] at he
    exact he.symm
  have zEq : insert t ({z,q} : Finset Good) = Z := by
    rw [← Finset.insert_erase cut.zAnchor,qt]
    ext d
    simp [or_comm,or_left_comm,or_assoc]
  have qL : q ∈ L := (Finset.mem_insert.mp (cut.stock.right_subset hq)).resolve_left nqz
  have tL : t ∈ L := (Finset.mem_insert.mp (cut.stock.right_subset (Finset.mem_of_mem_erase t0))).resolve_left tz
  have tl : t ∈ L.erase q := Finset.mem_erase.mpr ⟨tq,tL⟩
  have uEq : ((L.erase q).erase t) = U := by
    symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro d hd
      have nq : d ≠ q := fun he => Finset.disjoint_left.mp cut.stock.disjoint hd (he.symm ▸ hq)
      have nt : d ≠ t := fun he => Finset.disjoint_left.mp cut.stock.disjoint hd
        (he.symm ▸ Finset.mem_of_mem_erase t0)
      exact Finset.mem_erase.mpr ⟨nt,Finset.mem_erase.mpr ⟨nq,cut.uPure hd⟩⟩
    · rw [Finset.card_erase_of_mem tl,Finset.card_erase_of_mem qL,
        show L.card = (threeTails x y z).card from rfl,threeTails_card x y z ctx.xy ctx.xz ctx.yz,uc]
  have bank0 : Complete (![({x} : Finset Good),{y},(L.erase q).erase t,insert t {z,q}] :
    Agent → Finset Good) := by rw [uEq,zEq]; exact bank
  have au : ∀ g ∈ ((L.erase q).erase t), value v 0 (((L.erase q).erase t).erase g) ≤ v 0 x := by
    rw [uEq]; exact pureGuard 0 no030
  have cu : ∀ g ∈ ((L.erase q).erase t), value v 2 (((L.erase q).erase t).erase g) ≤ v 2 y := by
    rw [uEq]; exact pureGuard 2 no230
  have df : v 3 z + v 3 q < value v 3 ((L.erase q).erase t) := by rw [uEq]; exact dDebt
  by_cases cZ : ∀ g ∈ Z, value v 2 (Z.erase g) ≤ v 2 y
  swap
  · push Not at cZ
    obtain ⟨r,hr,debt⟩ := cZ
    refine mandatory_D_mixed_C_head_spend (r := r) ctx qL tl b3 cu au df ?_ ?_ bank0
    · rwa [zEq]
    · rwa [zEq]
  by_cases aQ : v 0 x < v 0 z + v 0 q
  · exact mandatory_D_mixed_A_head_spend ctx qL tl b3 cu au df (Or.inl ⟨rfl,rfl⟩) aQ bank0
  by_cases aT : v 0 x < v 0 z + v 0 t
  · exact mandatory_D_mixed_A_head_spend ctx qL tl b3 cu au df (Or.inr ⟨rfl,rfl⟩) aT bank0
  have aZ : ∀ g ∈ Z, value v 0 (Z.erase g) ≤ v 0 x := by
    rw [← zEq]
    have pc : ({z,q} : Finset Good).card = 2 := by simp [Finset.card_insert_of_notMem,nqz.symm]
    have nt : t ∉ ({z,q} : Finset Good) := by simp [tz,tq]
    refine literal_insert_pair_heads 0 _ t _ pc nt ?_ ?_
    · rw [value_physical_pair v 0 nqz.symm]; exact le_of_not_gt aQ
    · intro r hr
      rcases Finset.mem_insert.mp hr with e | e
      · subst r; linarith [le_of_not_gt aT]
      · rw [Finset.mem_singleton.mp e]
        have h : value v 0 ({t,q} : Finset Good) ≤ v 0 x :=
          caps 0 no030 _ (Finset.insert_subset tL (Finset.singleton_subset_iff.mpr qL))
            (by simp [Finset.card_insert_of_notMem,tq]; omega)
        rwa [value_physical_pair v 0 tq] at h
  exact lower_cap_high_B_two_bare_D_cut ctx U Z bank cut.scalar
    (pureGuard 0 no030) aZ (pureGuard 2 no230) cZ

end EFXFourThird
