import EFXFourThird.WeakBQuartetMixedPromotion

/-! Last literal mixed-A wing of the second/third-pad proof. If the
physical C omission is too expensive for the old D bank, promote it
and put the released old pad into C's checked cut. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

set_option maxHeartbeats 4000000 in
theorem weak_B_quartet_last_mixed_C_extraction
    {v : Valuation} {x y z p d l : Good} {P K : Finset Good}
    (ctx : OrientedThreeAnchors v x y z) (cut : LowerCapYQuartet v x y z p P K)
    (pL : p ∈ threeTails x y z)
    (dCap : NativePurePairCap v 3 z (threeTails x y z))
    (pd : ∀ t ∈ K, v 3 t ≤ v 3 p)
    (promote : ∀ u ∈ (threeTails x y z).erase p, v 3 p < v 3 u →
      LowerCapLegalPad v x y z u ∧ (∀ T : Finset Good, T ⊆ (threeTails x y z).erase u →
        T.card = 3 → value v 1 T ≤ v 1 y))
    (hd : d ∈ K) (dMax : ∀ g ∈ K, v 2 g ≤ v 2 d)
    (high : value v 2 P < v 2 y + v 2 d)
    (hl : l ∈ ((threeTails x y z).erase p).erase d)
    (lMin : ∀ g ∈ ((threeTails x y z).erase p).erase d, v 2 l ≤ v 2 g)
    (cExp : v 2 y + v 2 d < value v 2 (((threeTails x y z).erase p).erase d |>.erase l)) :
    HasCompleteEFX v := by
  let L := threeTails x y z
  let F := L.erase p
  let W := F.erase d
  let V := W.erase l
  have dF := cut.kPure hd
  have dL := Finset.mem_of_mem_erase dF
  have lF := Finset.mem_of_mem_erase hl
  have lL := Finset.mem_of_mem_erase lF
  have lnd := (Finset.mem_erase.mp hl).1
  have lnp := (Finset.mem_erase.mp lF).1
  have dnp := (Finset.mem_erase.mp dF).1
  have wc : W.card = 4 := by
    change ((threeTails x y z).erase p |>.erase d).card = 4
    rw [Finset.card_erase_of_mem dF,Finset.card_erase_of_mem pL,
      threeTails_card x y z ctx.xy ctx.xz ctx.yz]
  have vc : V.card = 3 := by change (W.erase l).card = 3; rw [Finset.card_erase_of_mem hl,wc]
  have vw : V ⊆ W := Finset.erase_subset _ _
  have vf : V ⊆ F := vw.trans (Finset.erase_subset _ _)
  have vl : V ⊆ L := vf.trans (Finset.erase_subset _ _)
  have nd : d ∉ V := fun h => Finset.notMem_erase _ _ (vw h)
  have nl : l ∉ V := Finset.notMem_erase _ _
  have np : p ∉ V := fun h => Finset.notMem_erase _ _ (vf h)
  have guards := weak_B_from_paid_C_crop_shared_guards ctx cut pL dMax hd hl cExp
  have cPair (T : Finset Good) (ts : T ⊆ W) (tc : T.card = 2) : value v 2 T ≤ v 2 y + v 2 d :=
    lower_cap_y_quartet_C_greatest_pad_pair_guard ctx cut dMax high T ts tc
  have vPair (g : Good) (hg : g ∈ V) : value v 2 (V.erase g) ≤ v 2 y + v 2 d :=
    cPair _ ((Finset.erase_subset _ _).trans vw) (by rw [Finset.card_erase_of_mem hg,vc])
  by_cases cheap : v 3 l ≤ v 3 p
  · have leCD := lower_cap_y_quartet_C_omitted_is_below_greatest cut hd dMax lMin
    exact weak_B_mixed_C_paid_new_coupon ctx pL dCap dF lF lnd.symm V vf vc nd nl
      (guards d dL nd) (guards l lL nl) (pd d hd) cheap cExp.le
      ((add_le_add le_rfl leCD).trans cExp.le) vPair
  obtain ⟨legal,bp⟩ := promote l lF (lt_of_not_ge cheap)
  have dNew : d ∈ L.erase l := Finset.mem_erase.mpr ⟨lnd.symm,dL⟩
  have pNew : p ∈ L.erase l := Finset.mem_erase.mpr ⟨lnp.symm,pL⟩
  have vNew : V ⊆ L.erase l := fun g hg => Finset.mem_erase.mpr
    ⟨(Finset.mem_erase.mp hg).1,vl hg⟩
  have ds : v 3 p ≤ v 3 l := (lt_of_not_ge cheap).le
  by_cases cProm : v 2 y + v 2 p ≤ value v 2 V
  · exact weak_B_mixed_C_paid_new_coupon ctx lL dCap dNew pNew dnp V vNew vc nd np
      (guards d dL nd) (guards p pL np) ((pd d hd).trans ds) ds cExp.le cProm vPair
  let U := insert d V
  have Uc : U.card = 4 := by change (insert d V).card = 4; rw [Finset.card_insert_of_notMem nd,vc]
  have uNew : U ⊆ L.erase l := Finset.insert_subset dNew vNew
  have st := weak_B_mixed_C_recrop_stock ctx lL dNew pNew dnp V vNew vc nd np
  have dc : d ∈ insert y ({d,p} : Finset Good) := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have dy : y ≠ d := (threeTails_avoids dL).2.1.symm
  have ye : (insert y ({d,p} : Finset Good)).erase d = {y,p} := by
    rw [Finset.erase_insert_of_ne dy,Finset.erase_insert (by simp [dnp])]
  have new := (st.symm.transfer dc).symm
  rw [ye] at new
  have cf : v 2 y ≤ value v 2 U :=
    (le_add_of_nonneg_right (ctx.nonnegative 2 d)).trans
      (cExp.le.trans (value_subset_monotone ctx.nonnegative 2 (Finset.subset_insert _ _)))
  have dpC : v 2 d < v 2 p := by
    change v 2 y + v 2 d < value v 2 V at cExp
    linarith [lt_of_not_ge cProm]
  apply weak_B_promoted_pad_pure_quartet ctx lL pNew U uNew Uc new bp legal.pays cf
  intro T ts tc
  by_cases h : d ∈ T
  · have b := whole_at_most_one_le_favorite ctx.nonnegative (ctx.favorites 2) (T.erase d)
      (by rw [Finset.card_erase_of_mem h,tc])
    change value v 2 (T.erase d) ≤ v 2 y at b
    linarith [value_erase v 2 d T h]
  have tv : T ⊆ V := fun g hg => (Finset.mem_insert.mp (ts hg)).resolve_left (fun e => h (e ▸ hg))
  exact (cPair T (tv.trans vw) tc).trans (add_le_add le_rfl dpC.le)

end EFXFourThird
