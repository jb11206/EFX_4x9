import EFXFourThird.MandatoryDMarketCross

/-! Failed crosses and nonempty T-sets force the same physical greatest
R label. The reversed cut is then checked, with A's actual y-pair
charge spent when needed. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

set_option maxHeartbeats 4100000 in
theorem mandatory_D_strong_common_greatest_exit
    {v : Valuation} {x y z r : Good} (ctx : OrientedThreeAnchors v x y z)
    {G R : Finset Good} (gs : MandatoryGStocks x y z G R)
    (gCaps : ∀ i (h : Good), h ∈ G → value v i (G.erase h) ≤ v i z)
    (below : ∀ (i : Agent) (T : Finset Good), T ⊆ R → value v i T ≤ v i z)
    (dMargin : ∀ u ∈ R, v 3 z + v 3 u ≤ value v 3 G)
    (hr : r ∈ R)
    (gaps : ∀ t ∈ R.erase r, v 1 y + v 1 t < v 1 z + v 1 r ∧
      v 2 y + v 2 t < v 2 z + v 2 r) :
    HasCompleteEFX v := by
  let T := R.erase r
  let Y := insert y T
  let Z := ({z,r} : Finset Good)
  have tr : T ⊆ R := Finset.erase_subset _ _
  have tc : T.card = 2 := by change (R.erase r).card = 2; rw [Finset.card_erase_of_mem hr,gs.rCard]
  have tn : T.Nonempty := Finset.card_pos.mp (by rw [tc]; decide)
  have nsY : y ∉ R := fun h => (threeTails_avoids (gs.rSub h)).2.1 rfl
  have nsZ : z ∉ R := fun h => (threeTails_avoids (gs.rSub h)).2.2 rfl
  have ntY : y ∉ T := fun h => nsY (tr h)
  have zr := (threeTails_avoids (gs.rSub hr)).2.2.symm
  have zc : Z.card = 2 := by simp [Z,Finset.card_insert_of_notMem,zr]
  have zv (i : Agent) : value v i Z = v i z + v i r := value_physical_pair v i zr
  have cf : v 2 y ≤ value v 2 Z := by
    obtain ⟨t,ht⟩ := tn
    rw [zv 2]
    exact (le_add_of_nonneg_right (ctx.nonnegative 2 t)).trans (gaps t ht).2.le
  have df : v 3 z ≤ value v 3 G :=
    (le_add_of_nonneg_right (ctx.nonnegative 3 r)).trans (dMargin r hr)
  have cb : ∀ g ∈ Y, value v 2 (Y.erase g) ≤ value v 2 Z :=
    literal_insert_pair_heads 2 T y _ tc ntY
      ((below 2 T tr).trans ((show v 2 z ≤ v 2 y from ctx.favorites 2 z).trans cf))
      (fun t ht => (gaps t ht).2.le.trans (le_of_eq (zv 2).symm))
  have dY : ∀ g ∈ Y, value v 3 (Y.erase g) ≤ value v 3 G :=
    literal_insert_pair_heads 3 T y _ tc ntY ((below 3 T tr).trans df)
      (fun t ht => (add_le_add (show v 3 y ≤ v 3 z from ctx.favorites 3 y) le_rfl).trans (dMargin t (tr ht)))
  have dZ : ∀ g ∈ Z, value v 3 (Z.erase g) ≤ value v 3 G := fun g hg =>
    (small_bundle_head_le_favorite v ctx.nonnegative 3 z (ctx.favorites 3) Z zc.le g hg).trans df
  have bf : v 1 y ≤ value v 1 Y := atom_le_whole_of_member ctx.nonnegative 1 Y (Finset.mem_insert_self _ _)
  by_cases noA : ∀ t ∈ T, v 0 y + v 0 t ≤ v 0 x
  · have tails : ScalarStock R T ({r} : Finset Good) := (scalar_stock_single_erase hr).symm
    have inv : ScalarStock (insert y (insert z R)) Y Z :=
      mandatory_anchored_cut_stock ctx.yz nsY nsZ tails
    have aY := literal_insert_pair_heads 0 T y (v 0 x) tc ntY
      ((below 0 T tr).trans (show v 0 z ≤ v 0 x from ctx.favorites 0 z)) noA
    have aZ := small_bundle_head_le_favorite v ctx.nonnegative 0 x (ctx.favorites 0) Z zc.le
    have bz : ∀ g ∈ Z, value v 1 (Z.erase g) ≤ value v 1 Y := by
      apply literal_small_packet_head_from_atom_caps ctx.nonnegative 1 Z _ zc.le
        (value_nonnegative v ctx.nonnegative 1 Y)
      intro t ht
      rcases Finset.mem_insert.mp ht with h | h
      · rw [h]; exact ctx.anchor_order.trans bf
      · rw [Finset.mem_singleton.mp h]
        have br : v 1 r ≤ v 1 z := by
          simpa [value] using below 1 {r} (Finset.singleton_subset_iff.mpr hr)
        exact br.trans (ctx.anchor_order.trans bf)
    exact mandatory_bare_x_cut_literal_finish ctx gs inv (fun W e => by
      rcases e with e | e
      · rw [e]; exact aY
      · rw [e]; exact aZ) (fun W e => by
      rcases e with e | e
      · rw [e]; exact dY
      · rw [e]; exact dZ) gCaps (ctx.anchor_order.trans bf)
      ((show v 2 z ≤ v 2 y from ctx.favorites 2 z).trans cf) bz cb
  push Not at noA
  obtain ⟨u,hu,debt⟩ := noA
  have uc : (T.erase u).card = 1 := by rw [Finset.card_erase_of_mem hu,tc]
  obtain ⟨w,he⟩ := Finset.card_eq_one.mp uc
  have hwm : w ∈ T.erase u := by simp [he]
  have hw := Finset.mem_of_mem_erase hwm
  have nwU := (Finset.mem_erase.mp hwm).1
  have nwR := (Finset.mem_erase.mp hw).1
  have nuR := (Finset.mem_erase.mp hu).1
  let M : Finset Good := {y,u}
  let P : Finset Good := {x,w}
  have yy := (threeTails_avoids (gs.rSub (tr hu))).2.1.symm
  have xx := (threeTails_avoids (gs.rSub (tr hw))).1.symm
  have pc : P.card = 2 := by simp [P,Finset.card_insert_of_notMem,xx]
  have mc : M.card = 2 := by simp [M,Finset.card_insert_of_notMem,yy]
  have af : v 0 x ≤ value v 0 M := by rw [show value v 0 M = _ from value_physical_pair v 0 yy]; exact debt.le
  have bf : v 1 x ≤ value v 1 P := atom_le_whole_of_member ctx.nonnegative 1 P (Finset.mem_insert_self _ _)
  have old := mandatory_stock_of_three_distinct_pad_roles ctx gs (tr hw) (tr hu) hr nwU nwR nuR
  let X : Agent → Finset Good := ![M,P,Z,G]
  have full : Complete X := by
    let e := (Equiv.swap (0 : Agent) 2).trans (Equiv.swap (0 : Agent) 3)
    refine shifted_hall_strong_D_permute old e ?_
    intro i; fin_cases i <;> rfl
  refine finish_native_one_wide ctx.nonnegative ctx.favorites X full 3 ?_ ?_ ?_
  · intro j hj; fin_cases j
    · exact mc.le
    · exact pc.le
    · exact zc.le
    · exact (hj rfl).elim
  · intro i; fin_cases i
    · exact af
    · exact bf
    · exact cf
    · exact df
  · intro i ni g hg
    fin_cases i
    · exact (gCaps 0 g hg).trans ((show v 0 z ≤ v 0 x from ctx.favorites 0 z).trans af)
    · exact (gCaps 1 g hg).trans ((show v 1 z ≤ v 1 x from ctx.favorites 1 z).trans bf)
    · exact (gCaps 2 g hg).trans ((show v 2 z ≤ v 2 y from ctx.favorites 2 z).trans cf)
    · exact (ni rfl).elim

end EFXFourThird
