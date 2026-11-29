import EFXFourThird.PaddedNativePWidePrices

/-! The opposite balanced physical choice after B refuses the first P-wide layout. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem padded_native_p_wide_opposite_balanced
    {v : Valuation} {x y z r a f e : Good} (ctx : OrientedThreeAnchors v x y z)
    (P : Finset Good) (h : PaddedNative v (threeTails x y z) y z r P)
    (hfa : f ≠ a) (hfe : f ≠ e) (hae : a ≠ e)
    (spread : ({f,a,e} : Finset Good) = (threeTails x y z).erase r \ P)
    (W : Finset Good) (hw : W = insert e (insert f P))
    (cut : GreedyPhysicalInvariant v 2 y (insert y ((threeTails x y z).erase r))
      (W,({y,a} : Finset Good)))
    (bA : v 1 y + v 1 a ≤ value v 1 (insert f P))
    (bE : v 1 y + v 1 e ≤ value v 1 (insert f P)) : HasCompleteEFX v := by
  let B := insert f P
  let C := insert e (insert a ({y} : Finset Good))
  let N := (threeTails x y z).erase r
  have pure (t : Good) (ht : t ∈ ({f,a,e} : Finset Good)) : t ∈ N ∧ t ∉ P := by
    rw [spread] at ht
    exact Finset.mem_sdiff.mp ht
  obtain ⟨haN,haP⟩ := pure a (by simp)
  obtain ⟨heN,heP⟩ := pure e (by simp)
  have hay := (threeTails_avoids (Finset.mem_of_mem_erase haN)).2.1
  have hey := (threeTails_avoids (Finset.mem_of_mem_erase heN)).2.1
  have heW : e ∈ W := by rw [hw]; simp
  have heB : e ∉ B := by simp [B,hfe.symm,heP]
  have heCrop : W.erase e = B := by rw [hw,Finset.erase_insert heB]
  have hOld : value v 2 B ≤ value v 2 ({y,a} : Finset Good) := by
    rw [← heCrop]; exact cut.scalar.1 e heW
  have hOldC : value v 2 ({y,a} : Finset Good) ≤ value v 2 C := by
    apply value_subset_monotone ctx.nonnegative 2
    intro g hg
    simp only [C,Finset.mem_insert,Finset.mem_singleton] at hg ⊢
    tauto
  obtain ⟨stock,hBc,hCc,hyB,cP⟩ :=
    padded_native_balanced_stock h hfa hfe hae spread
  have bg := padded_native_active_two_heads ctx P h B stock.left_subset
    (fun hy => False.elim (hyB hy))
  have cg := padded_native_active_two_heads ctx P h C stock.right_subset (fun _ => cP)
  refine padded_native_fixed_middle_3x3 ctx h.pad_mem B C stock hBc hCc bg cg ?_ ?_ ?_ ?_
  · linarith [ctx.nonnegative 1 a]
  · exact cut.floorRight.trans hOldC
  · let T : Finset Good := {a,e}
    have hT : T.card = 2 := by simp [T,Finset.card_insert_of_notMem,hae]
    have hyT : y ∉ T := by simp [T,hay.symm,hey.symm]
    have hC : C = insert y T := by ext t; simp [C,T]; tauto
    have av := ctx.pure_ceiling a (Finset.mem_of_mem_erase haN)
    have hPay : value v 1 T ≤ value v 1 B := by
      rw [value_physical_pair v 1 hae]; linarith
    rw [hC]
    apply literal_insert_pair_heads 1 T y _ hT hyT hPay
    intro t ht
    rcases Finset.mem_insert.mp ht with he | he
    · rw [he]; exact bA
    · rw [Finset.mem_singleton.mp he]; exact bE
  · intro t ht
    have hs : B ⊆ N := by
      intro g hg
      exact (Finset.mem_insert.mp (stock.left_subset hg)).resolve_left
        (fun he => hyB (he ▸ hg))
    have head : (B.erase t).card = 2 := by rw [Finset.card_erase_of_mem ht,hBc]
    have pay := h.c_greatest_pair (B.erase t) ((Finset.erase_subset _ _).trans hs) head
    have hPB : value v 2 P ≤ value v 2 B :=
      value_subset_monotone ctx.nonnegative 2 (Finset.subset_insert _ _)
    exact pay.trans (hPB.trans (hOld.trans hOldC))

end EFXFourThird
