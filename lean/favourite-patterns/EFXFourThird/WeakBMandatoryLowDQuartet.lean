import EFXFourThird.WeakBMandatoryLocalLegal

/-! The low-D mandatory-native pure quartet: B buys from G, while
A, C, D pay the actual pure three-head from their individual G guards. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem mandatory_B_quartet_stock
    {v : Valuation} {x y z d u w : Good} (ctx : OrientedThreeAnchors v x y z)
    {G R : Finset Good} (gs : MandatoryGStocks x y z G R)
    (dR : d ∈ R) (uR : u ∈ R) (wR : w ∈ R)
    (ndu : d ≠ u) (ndw : d ≠ w) (nuw : u ≠ w) :
    Complete (![({x} : Finset Good),insert w G,{y,u},{z,d}] : Agent → Finset Good) := by
  let Y := ({y,u} : Finset Good)
  let V := insert z ({d,w} : Finset Good)
  have fit : ({d,w} : Finset Good) ⊆ R.erase u :=
    Finset.insert_subset (Finset.mem_erase.mpr ⟨ndu,dR⟩)
      (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨nuw.symm,wR⟩))
  have eq : R.erase u = ({d,w} : Finset Good) := by
    symm
    refine Finset.eq_of_subset_of_card_le fit ?_
    rw [Finset.card_erase_of_mem uR,gs.rCard]
    simp [Finset.card_insert_of_notMem,ndw]
  have cut : ScalarStock R ({u} : Finset Good) {d,w} := by
    rw [← eq]
    exact scalar_stock_single_erase uR
  have ny : y ∉ R := fun h => (threeTails_avoids (gs.rSub h)).2.1 rfl
  have nz : z ∉ R := fun h => (threeTails_avoids (gs.rSub h)).2.2 rfl
  have old : Complete (![({x} : Finset Good),Y,V,G] : Agent → Finset Good) :=
    mandatory_G_bare_x_stock ctx gs (mandatory_anchored_cut_stock ctx.yz ny nz cut)
  have old' : Complete (![({x} : Finset Good),Y,G,V] : Agent → Finset Good) := by
    refine shifted_hall_strong_D_permute old (Equiv.swap (2 : Agent) 3) ?_
    intro i; fin_cases i <;> rfl
  have gs0 : Disjoint G V := by
    have n1 : z ∉ G := fun h => (threeTails_avoids (gs.gSub h)).2.2 rfl
    have n2 : d ∉ G := fun h => Finset.disjoint_left.mp gs.dis h dR
    have n3 : w ∉ G := fun h => Finset.disjoint_left.mp gs.dis h wR
    simp [V,Finset.disjoint_insert_right,n1,n2,n3]
  have base : ScalarStock (G ∪ V) G V := ⟨gs0,rfl⟩
  have wV : w ∈ V := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have er : V.erase w = ({z,d} : Finset Good) := by
    have wz := (threeTails_avoids (gs.rSub wR)).2.2
    ext g
    by_cases he : g = w
    · subst g; simp [V,wz,ndw.symm]
    · simp [V,Finset.mem_erase,he]
  have next := base.transfer wV
  rw [er] at next
  have bank := complete_recut_last_two old' base next
  refine shifted_hall_strong_D_permute bank (Equiv.swap (1 : Agent) 2) ?_
  intro i; fin_cases i <;> rfl

set_option maxHeartbeats 2900000 in
theorem weak_mandatory_B_paid_pure_quartet
    {v : Valuation} {x y z q m n d u w : Good} (ctx : OrientedThreeAnchors v x y z)
    (gs : MandatoryGStocks x y z ({q,m,n} : Finset Good) (threeTails x y z \ {q,m,n}))
    (dR : d ∈ (threeTails x y z \ {q,m,n}))
    (uR : u ∈ (threeTails x y z \ {q,m,n}))
    (wR : w ∈ (threeTails x y z \ {q,m,n}))
    (ndu : d ≠ u) (ndw : d ≠ w) (nuw : u ≠ w)
    (below : ∀ (i : Agent) (H : Finset Good), H ⊆ threeTails x y z →
      (q ∉ H ∨ m ∉ H ∨ n ∉ H) → value v i H < v i z)
    (aG : value v 0 ({q,m,n} : Finset Good) ≤ v 0 x)
    (bG : v 1 y ≤ value v 1 ({q,m,n} : Finset Good))
    (cG : value v 2 ({q,m,n} : Finset Good) ≤ v 2 y + v 2 u)
    (dG : value v 3 ({q,m,n} : Finset Good) ≤ v 3 z + v 3 d) :
    HasCompleteEFX v := by
  let G : Finset Good := {q,m,n}
  let U := insert w G
  let Y := ({y,u} : Finset Good)
  let Z := ({z,d} : Finset Good)
  have uc : U.card = 4 := by
    change (insert w G).card = 4
    rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp wR).2,gs.gCard]
  have us : U ⊆ threeTails x y z := Finset.insert_subset (gs.rSub wR) gs.gSub
  have nyu := (threeTails_avoids (gs.rSub uR)).2.1.symm
  have nzd := (threeTails_avoids (gs.rSub dR)).2.2.symm
  have yc : Y.card = 2 := by simp [Y,Finset.card_insert_of_notMem,nyu]
  have zc : Z.card = 2 := by simp [Z,Finset.card_insert_of_notMem,nzd]
  have cy : v 2 y ≤ value v 2 Y :=
    atom_le_whole_of_member ctx.nonnegative 2 Y (Finset.mem_insert_self _ _)
  have dz : v 3 z ≤ value v 3 Z :=
    atom_le_whole_of_member ctx.nonnegative 3 Z (Finset.mem_insert_self _ _)
  have cyG : value v 2 G ≤ value v 2 Y := cG.trans (le_of_eq (value_physical_pair v 2 nyu).symm)
  have dzG : value v 3 G ≤ value v 3 Z := dG.trans (le_of_eq (value_physical_pair v 3 nzd).symm)
  have bu : v 1 y ≤ value v 1 U :=
    bG.trans (value_subset_monotone ctx.nonnegative 1 (Finset.subset_insert _ _))
  have aH := mandatory_all_three_caps_from_G gs.gCard below 0 (v 0 x) (ctx.favorites 0 z) aG
  have cH := mandatory_all_three_caps_from_G gs.gCard below 2 (value v 2 Y)
    ((show v 2 z ≤ v 2 y from ctx.favorites 2 z).trans cy) cyG
  have dH := mandatory_all_three_caps_from_G gs.gCard below 3 (value v 3 Z) dz dzG
  have cap (t : Good) (ht : t ∈ U) : (U.erase t).card = 3 := by rw [Finset.card_erase_of_mem ht,uc]
  have bank := mandatory_B_quartet_stock ctx gs dR uR wR ndu ndw nuw
  refine shifted_hall_strong_D_fixed_owners ctx U Y Z bank yc.le bu cy dz ?_
    (fun t ht => aH _ ((Finset.erase_subset _ _).trans us) (cap t ht))
    (small_bundle_head_le_favorite v ctx.nonnegative 0 x (ctx.favorites 0) Z zc.le)
    (fun t ht => cH _ ((Finset.erase_subset _ _).trans us) (cap t ht))
    (fun t ht => (small_bundle_head_le_favorite v ctx.nonnegative 2 y (ctx.favorites 2) Z zc.le t ht).trans cy)
    (fun t ht => dH _ ((Finset.erase_subset _ _).trans us) (cap t ht)) ?_
  · intro t ht
    rcases Finset.mem_insert.mp ht with e | e
    · rw [e]
    · rw [Finset.mem_singleton.mp e]; exact ctx.pure_ceiling u (gs.rSub uR)
  · apply literal_small_packet_head_from_atom_caps ctx.nonnegative 1 Z _ zc.le (value_nonnegative v ctx.nonnegative 1 U)
    intro t ht
    rcases Finset.mem_insert.mp ht with e | e
    · rw [e]; exact ctx.anchor_order.trans bu
    · rw [Finset.mem_singleton.mp e]; exact (ctx.pure_ceiling d (gs.rSub dR)).trans bu

end EFXFourThird
