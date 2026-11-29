import EFXFourThird.PaddedNativeMount

/-! The complete literal y-wide D veto in the pinned padded-native proof. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

set_option maxHeartbeats 1000000 in
theorem padded_native_y_wide_complete
    {v : Valuation} {x y z r : Good} (ctx : OrientedThreeAnchors v x y z)
    (P : Finset Good) (h : PaddedNative v (threeTails x y z) y z r P)
    (W : Finset Good) (hWc : W.card = 4) (hyW : y ∈ W)
    (refuse : PaddedWideRefusal v x y z r ((threeTails x y z).erase r) W P) :
    HasCompleteEFX v := by
  let K : Finset Good := {z,r}
  let R := (threeTails x y z).erase r
  have hr := h.pad_mem
  have hzr : z ≠ r := (threeTails_avoids hr).2.2.symm
  have hW' : (W.erase y).card = 3 := by rw [Finset.card_erase_of_mem hyW,hWc]
  obtain ⟨t,htE,htMin⟩ := Finset.exists_min_image (W.erase y) (v 1)
    (Finset.card_pos.mp (by rw [hW']; decide))
  obtain ⟨hty,ht⟩ := Finset.mem_erase.mp htE
  have hPure : t ∈ R := (Finset.mem_insert.mp (refuse.cut.stock.left_subset ht)).resolve_left hty
  have htP : t ∉ P := Finset.disjoint_left.mp refuse.cut.stock.disjoint ht
  have htD : v 3 t ≤ v 3 r := by
    obtain ⟨htr,hL⟩ := Finset.mem_erase.mp hPure
    exact h.d_atom_head t (Finset.mem_sdiff.mpr ⟨hL,fun ha => (Finset.mem_insert.mp ha).elim htr htP⟩)
  have htMin' : ∀ a ∈ W, a ≠ y → v 1 t ≤ v 1 a :=
    fun a ha hy => htMin a (Finset.mem_erase.mpr ⟨hy,ha⟩)
  have htMinAll : ∀ a ∈ W, v 1 t ≤ v 1 a := by
    intro a ha
    by_cases he : a = y
    · rw [he]; exact ctx.pure_ceiling t (Finset.mem_of_mem_erase hPure)
    · exact htMin' a ha he
  let B := W.erase t
  by_cases hPB : value v 1 P ≤ value v 1 B
  · exact padded_native_y_wide_under_B_invoice ctx P h W hWc hyW refuse.cut t ht hty htMin' hPB
  push Not at hPB
  have H_B := head_omitting_cheapest_is_greatest v 1 W t ht htMinAll
  have hyB : y ∈ B := Finset.mem_erase.mpr ⟨hty.symm,hyW⟩
  have bFloor := atom_le_whole_of_member ctx.nonnegative 1 B hyB
  by_cases hPK : value v 2 P < value v 2 K
  · exact padded_native_y_wide_D_take ctx P h W refuse P K (Or.inl ⟨rfl,rfl⟩)
      (fun a ha => (H_B a ha).trans hPB.le)
      (fun a ha => (refuse.cut.scalar.1 a ha).trans hPK.le)
      (bFloor.trans hPB.le) (h.c_paid.trans hPK.le)
  push Not at hPK
  have wide := padded_native_active_two_heads ctx P h W refuse.cut.stock.left_subset
    (fun _ => refuse.cut.stock.disjoint)
  by_cases hA : v 0 x < v 0 z + v 0 r
  · exact padded_native_A_native_pair_spend ctx hr W P refuse hWc h.pair_size wide hA
  push Not at hA
  by_cases hA' : v 0 x < v 0 z + v 0 t
  · exact padded_native_A_new_native_pair_spend ctx hr W P refuse hWc h.pair_size wide ht hPure htD hA'
  push Not at hA'
  by_cases hBK : value v 1 B < value v 1 K
  · exact padded_native_y_wide_D_take ctx P h W refuse K P (Or.inr ⟨rfl,rfl⟩)
      (fun a ha => (H_B a ha).trans hBK.le) refuse.cut.scalar.1
      (bFloor.trans hBK.le) h.c_paid
  push Not at hBK
  have hBcard : B.card = 3 := by rw [Finset.card_erase_of_mem ht,hWc]
  have hBycard : (B.erase y).card = 2 := by rw [Finset.card_erase_of_mem hyB,hBcard]
  obtain ⟨s,hs⟩ := Finset.card_pos.mp (show 0 < (B.erase y).card by rw [hBycard]; decide)
  obtain ⟨hsy,hsB⟩ := Finset.mem_erase.mp hs
  obtain ⟨hst,hsW⟩ := Finset.mem_erase.mp hsB
  have hys : ({y,s} : Finset Good) ⊆ B :=
    Finset.insert_subset_iff.mpr ⟨hyB,Finset.singleton_subset_iff.mpr hsB⟩
  have hyt : ({y,t} : Finset Good) ⊆ W.erase s := by
    exact Finset.insert_subset_iff.mpr
      ⟨Finset.mem_erase.mpr ⟨hsy.symm,hyW⟩,Finset.singleton_subset_iff.mpr
        (Finset.mem_erase.mpr ⟨hst.symm,ht⟩)⟩
  have hbPaid := value_subset_monotone ctx.nonnegative 1 hys
  have hcPaid := (value_subset_monotone ctx.nonnegative 2 hyt).trans (refuse.cut.scalar.1 s hsW)
  rw [value_physical_pair v 1 hsy.symm] at hbPaid
  rw [value_physical_pair v 2 hty.symm] at hcPaid
  have bfyt : v 1 y + v 1 t ≤ value v 1 B :=
    by linarith [htMin' s hsW hsy]
  rw [show K = ({z,r} : Finset Good) by rfl,value_physical_pair v 1 hzr] at hBK
  rw [show K = ({z,r} : Finset Good) by rfl,value_physical_pair v 2 hzr] at hPK
  exact padded_native_mount_finish ctx hr refuse.cut hWc h.pair_size wide ht hPure hA hA'
    hBK hPK bfyt hcPaid

end EFXFourThird
