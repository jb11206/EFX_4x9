import EFXFourThird.WeakBQuartetMixedGeometry

/-! The actual 3/3 recut at C, for either unchanged or promoted D pad. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

set_option maxHeartbeats 2900000 in
theorem weak_B_mixed_C_paid_new_coupon
    {v : Valuation} {x y z s d k : Good} (ctx : OrientedThreeAnchors v x y z)
    (sL : s ∈ threeTails x y z)
    (dCap : NativePurePairCap v 3 z (threeTails x y z))
    (dF : d ∈ (threeTails x y z).erase s) (kF : k ∈ (threeTails x y z).erase s)
    (dk : d ≠ k)
    (V : Finset Good) (vs : V ⊆ (threeTails x y z).erase s)
    (vc : V.card = 3) (nd : d ∉ V) (nk : k ∉ V)
    (aD : v 0 y + v 0 d ≤ v 0 x) (aK : v 0 y + v 0 k ≤ v 0 x)
    (dD : v 3 d ≤ v 3 s) (dK : v 3 k ≤ v 3 s)
    (cD : v 2 y + v 2 d ≤ value v 2 V) (cK : v 2 y + v 2 k ≤ value v 2 V)
    (cPair : ∀ g ∈ V, value v 2 (V.erase g) ≤ v 2 y + v 2 d) :
    HasCompleteEFX v := by
  let L := threeTails x y z
  let P : Finset Good := {d,k}
  let Y := insert y P
  have ps : P ⊆ L := Finset.insert_subset (Finset.mem_of_mem_erase dF)
    (Finset.singleton_subset_iff.mpr (Finset.mem_of_mem_erase kF))
  have ny : y ∉ P := fun h => (threeTails_avoids (ps h)).2.1 rfl
  have pc : P.card = 2 := by simp [P,Finset.card_insert_of_notMem,dk]
  have yc : Y.card = 3 := by change (insert y P).card = 3; rw [Finset.card_insert_of_notMem ny,pc]
  have vl := vs.trans (Finset.erase_subset _ _)
  have st := weak_B_mixed_C_recrop_stock ctx sL dF kF dk V vs vc nd nk
  have ap (T : Finset Good) (hT : T ⊆ L) (tc : T.card = 2) : value v 0 T ≤ v 0 x :=
    (three_anchors_shared_pure_pair_caps ctx.nonnegative x y z ctx.xy ctx.xz ctx.yz ctx.no_seed
      0 (Or.inl rfl) T hT tc).le
  have ay := literal_insert_pair_heads 0 P y (v 0 x) pc ny (ap P ps pc) (by
    intro t ht
    rcases Finset.mem_insert.mp ht with e | e
    · rw [e]; exact aD
    · rw [Finset.mem_singleton.mp e]; exact aK)
  have av (g : Good) (hg : g ∈ V) : value v 0 (V.erase g) ≤ v 0 x :=
    ap _ ((Finset.erase_subset _ _).trans vl) (by rw [Finset.card_erase_of_mem hg,vc])
  have dv (g : Good) (hg : g ∈ V) : value v 3 (V.erase g) ≤ v 3 z + v 3 s :=
    (dCap _ ((Finset.erase_subset _ _).trans vl) (by rw [Finset.card_erase_of_mem hg,vc])).trans
      (le_add_of_nonneg_right (ctx.nonnegative 3 s))
  have dy (g : Good) (hg : g ∈ Y) : value v 3 (Y.erase g) ≤ v 3 z + v 3 s := by
    apply weak_B_D_guard_y_head ctx sL dCap P ps _ _ (Finset.erase_subset _ _)
      (by rw [Finset.card_erase_of_mem hg,yc])
    intro t ht
    rcases Finset.mem_insert.mp ht with e | e
    · rw [e]; exact dD
    · rw [Finset.mem_singleton.mp e]; exact dK
  have cy : ∀ g ∈ Y, value v 2 (Y.erase g) ≤ value v 2 V := by
    have pfee : value v 2 P ≤ value v 2 V := by
      rw [show P = ({d,k} : Finset Good) from rfl,value_physical_pair v 2 dk]
      exact (add_le_add (show v 2 d ≤ v 2 y from ctx.favorites 2 d) le_rfl).trans cK
    refine literal_insert_pair_heads 2 P y _ pc ny pfee ?_
    intro t ht
    rcases Finset.mem_insert.mp ht with e | e
    · rw [e]; exact cD
    · rw [Finset.mem_singleton.mp e]; exact cK
  have cYD : v 2 y + v 2 d ≤ value v 2 Y := by
    have yd := (threeTails_avoids (Finset.mem_of_mem_erase dF)).2.1.symm
    rw [← value_physical_pair v 2 yd]
    apply value_subset_monotone ctx.nonnegative 2
    intro t ht
    rcases Finset.mem_insert.mp ht with e | e
    · rw [e]; exact Finset.mem_insert_self _ _
    · rw [Finset.mem_singleton.mp e]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have cf : v 2 y ≤ value v 2 V := (le_add_of_nonneg_right (ctx.nonnegative 2 d)).trans cD
  have yf : v 2 y ≤ value v 2 Y := (le_add_of_nonneg_right (ctx.nonnegative 2 d)).trans cYD
  exact lower_cap_scalar_C_guarded ctx sL Y V st ⟨cy,fun g hg => (cPair g hg).trans cYD⟩
    yf cf ay av dy dv

end EFXFourThird
