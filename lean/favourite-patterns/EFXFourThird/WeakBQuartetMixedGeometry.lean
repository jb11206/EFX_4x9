import EFXFourThird.WeakBQuartetMixedCrops

/-! The mixed C-veto geometry: every new y coupon lies outside a
physically paid C pure pair, so its literal shared pair invoice pays. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

set_option maxHeartbeats 2500000 in
theorem weak_B_from_paid_C_crop_shared_guards
    {v : Valuation} {x y z p d l : Good} {P K : Finset Good}
    (ctx : OrientedThreeAnchors v x y z) (cut : LowerCapYQuartet v x y z p P K)
    (pL : p ∈ threeTails x y z)
    (dMax : ∀ g ∈ K, v 2 g ≤ v 2 d)
    (hd : d ∈ K)
    (hl : l ∈ ((threeTails x y z).erase p).erase d)
    (cExp : v 2 y + v 2 d < value v 2 (((threeTails x y z).erase p).erase d |>.erase l)) :
    ∀ a ∈ threeTails x y z, a ∉ (((threeTails x y z).erase p).erase d |>.erase l) →
      v 0 y + v 0 a ≤ v 0 x := by
  let L := threeTails x y z
  let W := (L.erase p).erase d
  let V := W.erase l
  have wc : W.card = 4 := by
    change ((threeTails x y z).erase p |>.erase d).card = 4
    rw [Finset.card_erase_of_mem (cut.kPure hd),Finset.card_erase_of_mem pL,
      threeTails_card x y z ctx.xy ctx.xz ctx.yz]
  have vc : V.card = 3 := by change (W.erase l).card = 3; rw [Finset.card_erase_of_mem hl,wc]
  have vf : V ⊆ L.erase p := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have vl : V ⊆ L := vf.trans (Finset.erase_subset _ _)
  have enough : ¬ V ⊆ P := by
    intro ctr
    have he := Finset.card_le_card ctr
    rw [vc,cut.pCard] at he
    omega
  obtain ⟨r,hr,nr⟩ := Finset.not_subset.mp enough
  have rc : r ∈ P ∪ insert y K := by
    rw [cut.stock.union_eq]
    exact Finset.mem_insert_of_mem (vf hr)
  have rk : r ∈ K :=
    (Finset.mem_insert.mp ((Finset.mem_union.mp rc).resolve_left nr)).resolve_left
      (threeTails_avoids (vl hr)).2.1
  let Q := V.erase r
  have qcard : Q.card = 2 := by change (V.erase r).card = 2; rw [Finset.card_erase_of_mem hr,vc]
  have qpay : v 2 y ≤ value v 2 Q := by
    have h := value_erase v 2 r V hr
    change value v 2 V = v 2 r + value v 2 Q at h
    change v 2 y + v 2 d < value v 2 V at cExp
    linarith [dMax r rk]
  intro a aL anV
  by_contra! debt
  have must := three_anchors_paid_pair_contains_paid_pad ctx.nonnegative x y z ctx.xy ctx.xz ctx.yz
    ctx.no_seed (i := 0) (j := 2) (Or.inl rfl) (Or.inl rfl) aL debt.le
    Q ((Finset.erase_subset _ _).trans vl) qcard qpay
  exact anV (Finset.mem_of_mem_erase must)

theorem weak_B_mixed_C_recrop_stock
    {v : Valuation} {x y z s d k : Good} (ctx : OrientedThreeAnchors v x y z)
    (sL : s ∈ threeTails x y z)
    (dF : d ∈ (threeTails x y z).erase s) (kF : k ∈ (threeTails x y z).erase s)
    (dk : d ≠ k)
    (V : Finset Good) (vs : V ⊆ (threeTails x y z).erase s)
    (vc : V.card = 3) (nd : d ∉ V) (nk : k ∉ V) :
    ScalarStock (insert y ((threeTails x y z).erase s)) (insert y {d,k}) V := by
  let F := (threeTails x y z).erase s
  let P : Finset Good := {d,k}
  have ps : P ⊆ F := Finset.insert_subset dF (Finset.singleton_subset_iff.mpr kF)
  have pc : P.card = 2 := by simp [P,Finset.card_insert_of_notMem,dk]
  have dv : Disjoint P V := by simp [P,Finset.disjoint_insert_left,nd,nk]
  have eq : P ∪ V = F := by
    refine Finset.eq_of_subset_of_card_le (Finset.union_subset ps vs) ?_
    change ((threeTails x y z).erase s).card ≤ (P ∪ V).card
    rw [Finset.card_union_of_disjoint dv,pc,vc,Finset.card_erase_of_mem sL,
      threeTails_card x y z ctx.xy ctx.xz ctx.yz]
  have ny : y ∉ V := fun h => (threeTails_avoids (Finset.mem_of_mem_erase (vs h))).2.1 rfl
  change ScalarStock (insert y F) (insert y P) V
  refine ⟨Finset.disjoint_insert_left.mpr ⟨ny,dv⟩,?_⟩
  rw [Finset.insert_union,eq]

end EFXFourThird
