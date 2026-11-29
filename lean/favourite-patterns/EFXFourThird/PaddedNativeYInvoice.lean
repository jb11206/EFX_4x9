import EFXFourThird.PaddedNativeReduce

/-! Literal checked balanced recut from the first y-wide D-veto tariff. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem padded_native_fixed_middle_3x3
    {v : Valuation} {x y z r : Good} (ctx : OrientedThreeAnchors v x y z)
    (hr : r ∈ threeTails x y z) (B C : Finset Good)
    (stock : ScalarStock (insert y ((threeTails x y z).erase r)) B C)
    (hBc : B.card = 3) (hCc : C.card = 3)
    (gB : PaddedActiveTwoHeads v x z r B) (gC : PaddedActiveTwoHeads v x z r C)
    (bf : v 1 y ≤ value v 1 B) (cf : v 2 y ≤ value v 2 C)
    (bC : ∀ t ∈ C, value v 1 (C.erase t) ≤ value v 1 B)
    (cB : ∀ t ∈ B, value v 2 (B.erase t) ≤ value v 2 C) : HasCompleteEFX v := by
  let K : Finset Good := {z,r}
  let X : Agent → Finset Good := ![{x},B,C,K]
  have hzr : z ≠ r := (threeTails_avoids hr).2.2.symm
  have hKc : K.card = 2 := by simp [K,Finset.card_insert_of_notMem,hzr]
  have hDK : value v 3 K = v 3 z + v 3 r := value_physical_pair v 3 hzr
  refine ⟨X,complete_padded_native_cut ctx.xy ctx.xz ctx.yz hr stock,?_⟩
  intro i j t ht
  fin_cases j
  · have hi : t = x := by simpa [X] using ht
    subst t
    simpa [X,value] using value_nonnegative v ctx.nonnegative i (X i)
  · change t ∈ B at ht
    have hhead : (B.erase t).card = 2 := by rw [Finset.card_erase_of_mem ht,hBc]
    fin_cases i
    · simpa [X,value] using gB.shared 0 (Or.inl rfl) (B.erase t) (Finset.erase_subset _ _) hhead
    · exact value_erase_le v ctx.nonnegative 1 B t ht
    · exact cB t ht
    · exact (gB.guardD (B.erase t) (Finset.erase_subset _ _) hhead).trans (le_of_eq hDK.symm)
  · change t ∈ C at ht
    have hhead : (C.erase t).card = 2 := by rw [Finset.card_erase_of_mem ht,hCc]
    fin_cases i
    · simpa [X,value] using gC.shared 0 (Or.inl rfl) (C.erase t) (Finset.erase_subset _ _) hhead
    · exact bC t ht
    · exact value_erase_le v ctx.nonnegative 2 C t ht
    · exact (gC.guardD (C.erase t) (Finset.erase_subset _ _) hhead).trans (le_of_eq hDK.symm)
  · change t ∈ K at ht
    fin_cases i
    · simpa [X,value] using small_bundle_head_le_favorite v ctx.nonnegative 0 x
        (ctx.favorites 0) K hKc.le t ht
    · have hh : (K.erase t).card = 1 := by rw [Finset.card_erase_of_mem ht,hKc]
      obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hh
      have hm : a ∈ K := Finset.mem_of_mem_erase (show a ∈ K.erase t by simp [ha])
      have bf' : v 1 a ≤ v 1 y := by
        rcases Finset.mem_insert.mp hm with h | h
        · rw [h]; exact ctx.anchor_order
        · rw [Finset.mem_singleton.mp h]; exact ctx.pure_ceiling r hr
      change value v 1 (K.erase t) ≤ value v 1 B
      rw [ha]
      simpa [value] using bf'.trans bf
    · exact (small_bundle_head_le_favorite v ctx.nonnegative 2 y
        (ctx.favorites 2) K hKc.le t ht).trans cf
    · exact value_erase_le v ctx.nonnegative 3 K t ht

/-- The first y-wide tariff: B can buy raw P from W minus the actual
cheapest outside label t, and C takes P+t. The strict D veto is not
needed for this direct balanced exit. -/
theorem padded_native_y_wide_under_B_invoice
    {v : Valuation} {x y z r : Good} (ctx : OrientedThreeAnchors v x y z)
    (P : Finset Good) (h : PaddedNative v (threeTails x y z) y z r P)
    (W : Finset Good) (hWc : W.card = 4) (hyW : y ∈ W)
    (hStock : GreedyPhysicalInvariant v 2 y (insert y ((threeTails x y z).erase r)) (W,P))
    (t : Good) (ht : t ∈ W) (hty : t ≠ y)
    (hMin : ∀ a ∈ W, a ≠ y → v 1 t ≤ v 1 a)
    (hInvoice : value v 1 P ≤ value v 1 (W.erase t)) : HasCompleteEFX v := by
  let B := W.erase t
  let C := insert t P
  have dWP := hStock.stock.disjoint
  have htn : t ∉ P := Finset.disjoint_left.mp dWP ht
  have hyP : y ∉ P := Finset.disjoint_left.mp dWP hyW
  have hBc : B.card = 3 := by rw [Finset.card_erase_of_mem ht,hWc]
  have hCc : C.card = 3 := by rw [Finset.card_insert_of_notMem htn,h.pair_size]
  have cStock : ScalarStock (insert y ((threeTails x y z).erase r)) B C :=
    (hStock.stock.symm.transfer ht).symm
  have Bguard := padded_native_active_two_heads ctx P h B cStock.left_subset
    (fun _ => dWP.mono_left (Finset.erase_subset _ _))
  have Cguard := padded_native_active_two_heads ctx P h C cStock.right_subset
    (fun e => False.elim ((Finset.mem_insert.mp e).elim hty.symm hyP))
  have yB : y ∈ B := Finset.mem_erase.mpr ⟨hty.symm,hyW⟩
  have bf := atom_le_whole_of_member ctx.nonnegative 1 B yB
  have cf : v 2 y ≤ value v 2 C :=
    h.c_paid.trans (value_subset_monotone ctx.nonnegative 2 (Finset.subset_insert _ _))
  have Bbudget : v 1 y + v 1 t ≤ value v 1 B := by
    have hc : (B.erase y).card = 2 := by rw [Finset.card_erase_of_mem yB,hBc]
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (by rw [hc]; decide)
    have hBy : a ∈ B := Finset.mem_of_mem_erase ha
    have hne := (Finset.mem_erase.mp ha).1
    have hBudget := hMin a (Finset.mem_of_mem_erase hBy) hne
    have hSub : ({y,a} : Finset Good) ⊆ B :=
      Finset.insert_subset_iff.mpr ⟨yB,Finset.singleton_subset_iff.mpr hBy⟩
    have hPaid := value_subset_monotone ctx.nonnegative 1 hSub
    rw [value_physical_pair v 1 hne.symm] at hPaid
    linarith
  refine padded_native_fixed_middle_3x3 ctx h.pad_mem B C cStock hBc hCc Bguard Cguard bf cf ?_ ?_
  · apply literal_insert_pair_heads 1 P t _ h.pair_size htn hInvoice
    intro a ha
    linarith [ctx.pure_ceiling a (Finset.mem_of_mem_erase (h.pair_sub ha))]
  · intro a ha
    have haW := Finset.mem_of_mem_erase ha
    have hBW : B.erase a ⊆ W.erase a := by
      intro g hg
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hg).1,Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg)⟩
    exact (value_subset_monotone ctx.nonnegative 2 hBW).trans
      ((hStock.scalar.1 a haW).trans (value_subset_monotone ctx.nonnegative 2 (Finset.subset_insert _ _)))

end EFXFourThird
