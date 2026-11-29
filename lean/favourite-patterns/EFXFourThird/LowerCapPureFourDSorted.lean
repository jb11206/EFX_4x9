import EFXFourThird.LowerCapPureFourNonDWinner

/-! The original ordered D append, with ties sent to the pure packet.
Its stock always has the whole seven-label market, including zero pads. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

structure PureFourDActualCut (v : Valuation) (x y z : Good) (k : ℕ) (U Z : Finset Good) : Prop where
  stock : ScalarStock (insert z (threeTails x y z)) U Z
  scalar : ScalarIsEFX v 3 U Z
  uPure : U ⊆ threeTails x y z
  zAnchor : z ∈ Z
  uSize : U.card ≤ k + 1
  uPaid : v 3 z < value v 3 U
  wideOnlyFour : 2 < Z.card → U.card = 4 ∧ Z.card = 3 ∧
    ∃ p ∈ Z, p ≠ z ∧ v 3 z + v 3 p < value v 3 U

set_option maxHeartbeats 4600000 in
theorem pure_four_D_actual_sorted_cut
    {v : Valuation} {x y z : Good} (ctx : OrientedThreeAnchors v x y z)
    {G R : Finset Good} (gs : MandatoryGStocks x y z G R)
    (top : ∀ r ∈ R, ∀ g ∈ G, v 3 r ≤ v 3 g)
    (dCap : NativePurePairCap v 3 z (threeTails x y z))
    (gLow : value v 3 G ≤ v 3 z)
    (k : ℕ) (k4 : 4 ≤ k)
    (T : Finset Good) (tL : T ⊆ threeTails x y z) (tc : T.card = k)
    (tPaid : v 3 z < value v 3 T) :
    ∃ U Z : Finset Good, PureFourDActualCut v x y z k U Z := by
  let L := threeTails x y z
  let Z0 : Finset Good := {z}
  have gR : G ∪ R = L := by
    refine Finset.eq_of_subset_of_card_le (Finset.union_subset gs.gSub gs.rSub) ?_
    rw [Finset.card_union_of_disjoint gs.dis,gs.gCard,gs.rCard,
      show L.card = (threeTails x y z).card from rfl,threeTails_card x y z ctx.xy ctx.xz ctx.yz]
  obtain ⟨a,b,c,r⟩ := exists_ranked_three v 3 R gs.rCard
  have aR := r.firstMem
  have bR := r.secondMem
  have cR := r.thirdMem
  have ag : a ∉ G := fun ha => Finset.disjoint_left.mp gs.dis ha aR
  have bg : b ∉ G := fun hb => Finset.disjoint_left.mp gs.dis hb bR
  have cg : c ∉ G := fun hc => Finset.disjoint_left.mp gs.dis hc cR
  have az := (threeTails_avoids (gs.rSub aR)).2.2
  have bz := (threeTails_avoids (gs.rSub bR)).2.2
  have cz := (threeTails_avoids (gs.rSub cR)).2.2
  have zg : z ∉ G := fun h => (threeTails_avoids (gs.gSub h)).2.2 rfl
  have native : Favorite v 3 z := ctx.favorites 3
  let U4 := insert a G
  let U5 := insert b U4
  let U6 := insert c U5
  let Z1 := insert b Z0
  have ncU4 : c ∉ U4 := by simp [U4,r.nac.symm,cg]
  have nbU4 : b ∉ U4 := by simp [U4,r.nab.symm,bg]
  have ncU5 : c ∉ U5 := by simp [U5,r.nbc.symm,ncU4]
  have u4c : U4.card = 4 := by
    change (insert a G).card = 4
    rw [Finset.card_insert_of_notMem ag,gs.gCard]
  have u5c : U5.card = 5 := by
    change (insert b U4).card = 5
    rw [Finset.card_insert_of_notMem nbU4,u4c]
  have u6c : U6.card = 6 := by
    change (insert c U5).card = 6
    rw [Finset.card_insert_of_notMem ncU5,u5c]
  have u4s : U4 ⊆ L := Finset.insert_subset (gs.rSub aR) gs.gSub
  have u5s : U5 ⊆ L := Finset.insert_subset (gs.rSub bR) u4s
  have u6s : U6 ⊆ L := Finset.insert_subset (gs.rSub cR) u5s
  have u6eq : U6 = L := by
    refine Finset.eq_of_subset_of_card_le u6s ?_
    rw [u6c,show L.card = (threeTails x y z).card from rfl,threeTails_card x y z ctx.xy ctx.xz ctx.yz]
  have sAll : insert c (insert b (insert a (insert z G))) = insert z L := by
    ext d
    rw [← gR]
    simp [r.covers,or_comm,or_left_comm,or_assoc]
  have newA : a ∉ insert z G := by simp [az,ag]
  have newB : b ∉ insert a (insert z G) := by simp [r.nab.symm,bz,bg]
  have newC : c ∉ insert b (insert a (insert z G)) := by simp [r.nbc.symm,r.nac.symm,cz,cg]
  have s0 : ScalarStock (insert z G) G Z0 :=
    ⟨Finset.disjoint_singleton_right.mpr zg,by simp [Z0,Finset.union_comm]⟩
  have d0 : ScalarIsEFX v 3 G Z0 := by
    constructor
    · intro g hg
      simpa [value,Z0] using dCap (G.erase g) ((Finset.erase_subset _ _).trans gs.gSub)
        (by rw [Finset.card_erase_of_mem hg,gs.gCard])
    · intro g hg
      have e : g = z := Finset.mem_singleton.mp hg
      subst g
      simpa [Z0,value] using value_nonnegative v ctx.nonnegative 3 G
  have z0Price : value v 3 Z0 = v 3 z := by simp [Z0,value]
  have d1 : ScalarIsEFX v 3 U4 Z0 :=
    d0.donate_cheapest_left ctx.nonnegative ag (by rwa [z0Price]) (top a aR)
  have s1 : ScalarStock (insert a (insert z G)) U4 Z0 := s0.donate_new_left newA
  have bmin (t : Good) (ht : t ∈ U4) : v 3 b ≤ v 3 t := by
    rcases Finset.mem_insert.mp ht with e | e
    · rw [e]; exact r.ab
    · exact top b bR t e
  have cmin4 (t : Good) (ht : t ∈ U4) : v 3 c ≤ v 3 t := r.bc.trans (bmin t ht)
  have cmin5 (t : Good) (ht : t ∈ U5) : v 3 c ≤ v 3 t := by
    rcases Finset.mem_insert.mp ht with e | e
    · rw [e]; exact r.bc
    · exact cmin4 t e
  have cminZ1 (t : Good) (ht : t ∈ Z1) : v 3 c ≤ v 3 t := by
    rcases Finset.mem_insert.mp ht with e | e
    · rw [e]; exact r.bc
    · rw [Finset.mem_singleton.mp e]; exact native c
  by_cases small4 : value v 3 U4 ≤ v 3 z
  · have s2 : ScalarStock (insert b (insert a (insert z G))) U5 Z0 := s1.donate_new_left newB
    have d2 : ScalarIsEFX v 3 U5 Z0 :=
      d1.donate_cheapest_left ctx.nonnegative nbU4 (by rwa [z0Price]) bmin
    by_cases small5 : value v 3 U5 ≤ v 3 z
    · have s3 := s2.donate_new_left newC
      rw [sAll] at s3
      have d3 := d2.donate_cheapest_left ctx.nonnegative ncU5 (by rwa [z0Price]) cmin5
      have k5 : 5 ≤ k := by
        by_contra hh
        have ek : k = 4 := by omega
        have max4 : value v 3 T ≤ value v 3 U4 := by
          refine pure_equal_card_exchange_bound 3 U4 T (by rw [u4c,tc,ek]) (v 3 a) ?_ ?_
          · intro d hd
            rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp hd).1 with e | e
            · rw [e]
            · exact top a aR d e
          · intro d hd
            obtain ⟨hT,hu⟩ := Finset.mem_sdiff.mp hd
            have role : d ∈ G ∪ R := by rw [gR]; exact tL hT
            have rr := (Finset.mem_union.mp role).resolve_left (fun h => hu (Finset.mem_insert_of_mem h))
            have na : d ≠ a := fun e => hu (e ▸ Finset.mem_insert_self a G)
            have rP := rr
            rw [r.covers] at rP
            simp only [Finset.mem_insert,Finset.mem_singleton] at rP
            rcases rP with e | e | e
            · exact (na e).elim
            · rw [e]; exact r.ab
            · rw [e]; exact r.bc.trans r.ab
        exact (not_lt_of_ge (max4.trans small4) tPaid)
      refine ⟨U6,Z0,⟨s3,d3,u6s,Finset.mem_singleton_self _,?_,?_,?_⟩⟩
      · omega
      · rw [u6eq]
        exact tPaid.trans_le (value_subset_monotone ctx.nonnegative 3 tL)
      · intro h
        simp [Z0] at h
    · have s3 := (s2.symm.donate_new_left newC).symm
      rw [sAll] at s3
      have d3 := (d2.symm.donate_cheapest_left ctx.nonnegative
        (show c ∉ Z0 by simp [Z0,cz]) (by rw [z0Price]; exact (lt_of_not_ge small5).le)
        (fun t ht => by rw [Finset.mem_singleton.mp ht]; exact native c)).symm
      refine ⟨U5,insert c Z0,⟨s3,d3,u5s,Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
        by omega,lt_of_not_ge small5,?_⟩⟩
      intro h
      simp [Z0,Finset.card_insert_of_notMem,cz] at h
  have s2 : ScalarStock (insert b (insert a (insert z G))) U4 Z1 :=
    (s1.symm.donate_new_left newB).symm
  have d2 : ScalarIsEFX v 3 U4 Z1 :=
    (d1.symm.donate_cheapest_left ctx.nonnegative
      (show b ∉ Z0 by simp [Z0,bz]) (by rw [z0Price]; exact (lt_of_not_ge small4).le)
      (fun t ht => by rw [Finset.mem_singleton.mp ht]; exact native b)).symm
  by_cases go : value v 3 U4 ≤ value v 3 Z1
  · have s3 := s2.donate_new_left newC
    rw [sAll] at s3
    have d3 := d2.donate_cheapest_left ctx.nonnegative ncU4 go cmin4
    have sz : (insert c U4).card = 5 := by rw [Finset.card_insert_of_notMem ncU4,u4c]
    refine ⟨insert c U4,Z1,⟨s3,d3,Finset.insert_subset (gs.rSub cR) u4s,
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _),by omega,
      (lt_of_not_ge small4).trans_le (value_subset_monotone ctx.nonnegative 3 (Finset.subset_insert _ _)),?_⟩⟩
    intro h
    simp [Z1,Z0,Finset.card_insert_of_notMem,bz] at h
  · have s3 := (s2.symm.donate_new_left newC).symm
    rw [sAll] at s3
    have noZ : c ∉ Z1 := by simp [Z1,Z0,r.nbc.symm,cz]
    have d3 := (d2.symm.donate_cheapest_left ctx.nonnegative noZ (lt_of_not_ge go).le cminZ1).symm
    have zc : Z1.card = 2 := by simp [Z1,Z0,Finset.card_insert_of_notMem,bz]
    have tZ : (insert c Z1).card = 3 := by rw [Finset.card_insert_of_notMem noZ,zc]
    refine ⟨U4,insert c Z1,⟨s3,d3,u4s,
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
      by omega,lt_of_not_ge small4,fun _ => ⟨u4c,tZ,b,?_ ,bz,?_⟩⟩⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · have h : value v 3 Z1 = v 3 b + v 3 z := value_physical_pair v 3 bz
      linarith [lt_of_not_ge go]

end EFXFourThird
