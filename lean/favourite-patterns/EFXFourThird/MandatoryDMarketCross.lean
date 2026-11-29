import EFXFourThird.MandatoryDOmissionMarket

/-! Each of the two physical S/T crossings gives the literal anchored
allocation, with the singleton x and original G owner fixed. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

set_option maxHeartbeats 2900000 in
theorem mandatory_D_strong_market_cross
    {v : Valuation} {x y z t : Good} (ctx : OrientedThreeAnchors v x y z)
    {G R : Finset Good} (gs : MandatoryGStocks x y z G R)
    (gCaps : ∀ i (h : Good), h ∈ G → value v i (G.erase h) ≤ v i z)
    (below : ∀ (i : Agent) (T : Finset Good), T ⊆ R → value v i T ≤ v i z)
    (dMargin : ∀ u ∈ R, v 3 z + v 3 u ≤ value v 3 G)
    (aZ : ∀ u ∈ R, v 0 z + v 0 u ≤ v 0 x)
    (ht : t ∈ R)
    (cross : (MandatoryS v 1 y z R t ∧ MandatoryT v 2 y z R t) ∨
      (MandatoryS v 2 y z R t ∧ MandatoryT v 1 y z R t)) :
    HasCompleteEFX v := by
  let Y : Finset Good := {y,t}
  let Q := R.erase t
  let Z := insert z Q
  have tails : ScalarStock R ({t} : Finset Good) Q := scalar_stock_single_erase ht
  have ny : y ∉ R := fun h => (threeTails_avoids (gs.rSub h)).2.1 rfl
  have nz : z ∉ R := fun h => (threeTails_avoids (gs.rSub h)).2.2 rfl
  have zQ : z ∉ Q := fun h => nz (Finset.mem_of_mem_erase h)
  have yz' := (threeTails_avoids (gs.rSub ht)).2.1.symm
  have yc : Y.card = 2 := by simp [Y,Finset.card_insert_of_notMem,yz']
  have qc : Q.card = 2 := by change (R.erase t).card = 2; rw [Finset.card_erase_of_mem ht,gs.rCard]
  have stock : ScalarStock (insert y (insert z R)) Y Z :=
    mandatory_anchored_cut_stock ctx.yz ny nz tails
  have aY := small_bundle_head_le_favorite v ctx.nonnegative 0 x (ctx.favorites 0) Y yc.le
  have dz : v 3 z ≤ value v 3 G :=
    (le_add_of_nonneg_right (ctx.nonnegative 3 t)).trans (dMargin t ht)
  have dY (u : Good) (hu : u ∈ Y) : value v 3 (Y.erase u) ≤ value v 3 G :=
    (small_bundle_head_le_favorite v ctx.nonnegative 3 z (ctx.favorites 3) Y yc.le u hu).trans dz
  have pm := mandatory_G_pays_anchored_head ctx gs tails.right_subset qc.le (Or.inr rfl) below aZ dMargin
  have fd (i : Agent) : v i y ≤ value v i Y :=
    atom_le_whole_of_member ctx.nonnegative i Y (Finset.mem_insert_self _ _)
  have fz (i : Agent) : v i z ≤ value v i Z :=
    atom_le_whole_of_member ctx.nonnegative i Z (Finset.mem_insert_self _ _)
  have sz (i : Agent) (order : v i z ≤ v i y) (s : MandatoryS v i y z R t) :
      ∀ g ∈ Z, value v i (Z.erase g) ≤ value v i Y := by
    have vf : value v i Y = v i y + v i t := value_physical_pair v i yz'
    apply literal_insert_pair_heads i Q z _ qc zQ
    · exact (below i Q tails.right_subset).trans (order.trans (fd i))
    · intro g hg
      rw [vf]
      exact s g hg
  have ty (i : Agent) (order : v i z ≤ v i y) (pay : MandatoryT v i y z R t) :
      ∀ g ∈ Y, value v i (Y.erase g) ≤ value v i Z := by
    have hz : v i y ≤ value v i Z := by
      change v i y ≤ value v i (insert z Q)
      rw [value_insert v i z _ zQ]
      exact pay
    apply literal_small_packet_head_from_atom_caps ctx.nonnegative i Y _ yc.le
      (value_nonnegative v ctx.nonnegative i Z)
    intro g hg
    rcases Finset.mem_insert.mp hg with e | e
    · rw [e]; exact hz
    · rw [Finset.mem_singleton.mp e]
      have tpay : v i t ≤ v i z := by
        simpa [value] using below i {t} (Finset.singleton_subset_iff.mpr ht)
      exact tpay.trans (order.trans hz)
  have zc : v 2 z ≤ v 2 y := ctx.favorites 2 z
  rcases cross with r | r
  · exact mandatory_bare_x_cut_literal_finish ctx gs stock
      (fun W e => by rcases e with e | e <;> rw [e]; exact aY; exact pm.1)
      (fun W e => by rcases e with e | e <;> rw [e]; exact dY; exact pm.2)
      gCaps (ctx.anchor_order.trans (fd 1)) (fz 2) (sz 1 ctx.anchor_order r.1) (ty 2 zc r.2)
  · exact mandatory_bare_x_cut_literal_finish ctx gs stock.symm
      (fun W e => by rcases e with e | e <;> rw [e]; exact pm.1; exact aY)
      (fun W e => by rcases e with e | e <;> rw [e]; exact pm.2; exact dY)
      gCaps (fz 1) (zc.trans (fd 2)) (ty 1 ctx.anchor_order r.2) (sz 2 zc r.1)

end EFXFourThird
