import EFXFourThird.LowerCapYQuartetCore

/-! The original C-cheapest crop of a scalar y-quartet. If the crop does
not already finish, the only unpaid physical head is the pure pair P. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

set_option maxHeartbeats 2400000 in
theorem lower_cap_y_quartet_C_cheapest_crop
    {v : Valuation} {x y z q : Good} {P K : Finset Good}
    (ctx : OrientedThreeAnchors v x y z) (cut : LowerCapYQuartet v x y z q P K)
    (qL : q ∈ threeTails x y z) (qMax : ∀ g ∈ threeTails x y z, v 3 g ≤ v 3 q)
    (dCap : NativePurePairCap v 3 z (threeTails x y z))
    (aPay : ∀ g ∈ insert y K, value v 0 ((insert y K).erase g) ≤ v 0 x) :
    HasCompleteEFX v ∨ ∃ t ∈ K, (∀ g ∈ K, v 2 t ≤ v 2 g) ∧
      value v 2 (insert y (K.erase t)) < value v 2 P := by
  let L := threeTails x y z
  have pL : P ⊆ L := cut.pPure.trans (Finset.erase_subset _ _)
  have kL : K ⊆ L := cut.kPure.trans (Finset.erase_subset _ _)
  have dis : Disjoint P K := cut.stock.disjoint.mono_right (Finset.subset_insert _ _)
  obtain ⟨t,ht,tMin⟩ := Finset.exists_min_image K (v 2) (Finset.card_pos.mp
    (by rw [cut.kCard]; decide : 0 < K.card))
  let B := insert t P
  let C := insert y (K.erase t)
  by_cases strong : value v 2 C < value v 2 P
  · exact Or.inr ⟨t,ht,tMin,strong⟩
  left
  have nPt := Finset.disjoint_left.mp dis.symm ht
  have nty : t ≠ y := fun h => cut.k_ne_y (h ▸ ht)
  have Bc : B.card = 3 := by
    change (insert t P).card = 3
    rw [Finset.card_insert_of_notMem nPt,cut.pCard]
  have kc : (K.erase t).card = 2 := by rw [Finset.card_erase_of_mem ht,cut.kCard]
  have nyE : y ∉ K.erase t := fun h => cut.k_ne_y (Finset.mem_of_mem_erase h)
  have Cc : C.card = 3 := by
    change (insert y (K.erase t)).card = 3
    rw [Finset.card_insert_of_notMem nyE,kc]
  have Bsub : B ⊆ L := Finset.insert_subset (kL ht) pL
  have Csub : C ⊆ insert y L := Finset.insert_subset_insert _ ((Finset.erase_subset _ _).trans kL)
  have full : C = (insert y K).erase t := by
    exact (Finset.erase_insert_of_ne nty.symm).symm
  have inv : ScalarStock (insert y (L.erase q)) B C := by
    rw [full]
    exact cut.stock.transfer (Finset.mem_insert_of_mem ht)
  have bf : v 1 y ≤ value v 1 B :=
    cut.bFloor.trans (value_subset_monotone ctx.nonnegative 1 (Finset.subset_insert _ _))
  have cf : v 2 y ≤ value v 2 C :=
    atom_le_whole_of_member ctx.nonnegative 2 C (Finset.mem_insert_self _ _)
  have aB : ∀ g ∈ B, value v 0 (B.erase g) ≤ v 0 x := by
    intro g hg
    exact (three_anchors_shared_pure_pair_caps ctx.nonnegative x y z ctx.xy ctx.xz ctx.yz
      ctx.no_seed 0 (Or.inl rfl) _ ((Finset.erase_subset _ _).trans Bsub)
      (by rw [Finset.card_erase_of_mem hg,Bc])).le
  have aC : ∀ g ∈ C, value v 0 (C.erase g) ≤ v 0 x := by
    intro g hg
    exact (value_erase_le v ctx.nonnegative 0 C g hg).trans
      (by rw [full]; exact aPay t (Finset.mem_insert_of_mem ht))
  have dB : ∀ g ∈ B, value v 3 (B.erase g) ≤ v 3 z + v 3 q := by
    intro g hg
    exact lower_cap_D_guard_small_active_head ctx qL qMax dCap _
      ((Finset.erase_subset _ _).trans (Bsub.trans (Finset.subset_insert _ _)))
      (by rw [Finset.card_erase_of_mem hg,Bc])
  have dC : ∀ g ∈ C, value v 3 (C.erase g) ≤ v 3 z + v 3 q := by
    intro g hg
    exact lower_cap_D_guard_small_active_head ctx qL qMax dCap _
      ((Finset.erase_subset _ _).trans Csub)
      (by rw [Finset.card_erase_of_mem hg,Cc])
  have bC : ∀ g ∈ C, value v 1 (C.erase g) ≤ value v 1 B := by
    intro g hg
    refine (value_erase_le v ctx.nonnegative 1 C g hg).trans ?_
    rw [full]
    exact (cut.bPay t (Finset.mem_insert_of_mem ht)).trans
      (value_subset_monotone ctx.nonnegative 1 (Finset.subset_insert _ _))
  have tRoom : ∃ r ∈ K.erase t, v 2 t ≤ v 2 r := by
    obtain ⟨r,hr⟩ := Finset.card_pos.mp (by rw [kc]; decide : 0 < (K.erase t).card)
    exact ⟨r,hr,tMin r (Finset.mem_of_mem_erase hr)⟩
  obtain ⟨r,hr,hrv⟩ := tRoom
  have nyr : y ≠ r := fun h => nyE (h.symm ▸ hr)
  have hYr : ({y,r} : Finset Good) ⊆ C := by
    intro a ha
    rcases Finset.mem_insert.mp ha with e | e
    · subst a; exact Finset.mem_insert_self _ _
    · rw [Finset.mem_singleton.mp e]; exact Finset.mem_insert_of_mem hr
  have room : v 2 y + v 2 r ≤ value v 2 C := by
    rw [← value_physical_pair v 2 nyr]
    exact value_subset_monotone ctx.nonnegative 2 hYr
  have cB : ∀ g ∈ B, value v 2 (B.erase g) ≤ value v 2 C :=
    literal_insert_pair_heads 2 P t _ cut.pCard nPt (le_of_not_gt strong)
      (fun a _ => by
        have h : v 2 a ≤ v 2 y := ctx.favorites 2 a
        linarith)
  exact shifted_hall_guarded_active_same_width ctx qL B C inv aB aC dB dC bf cf bC cB

end EFXFourThird
