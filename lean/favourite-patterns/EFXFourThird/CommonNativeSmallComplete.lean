import EFXFourThird.CommonNativeWideC

/-! Complete small-C surplus envelope of the pinned common-native proof. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

/-- The entire eta ≤ a_C common-native envelope: preserve the literal
four-row result through balanced D, wide A-spend, wide C-spend, or the
unopposed wide whole-choice. -/
theorem common_native_small_c_complete
    {v : Valuation} {x y z : Good} (ctx : OrientedThreeAnchors v x y z)
    (hc : ¬ NativePurePairCap v 2 y (threeTails x y z))
    (d e : Good) (hop : CommonNativeLarge v (threeTails x y z) y z d e)
    (a : Good) (ha : a ∈ threeTails x y z \ ({d,e} : Finset Good))
    (haMax : ∀ g ∈ threeTails x y z \ ({d,e} : Finset Good), v 2 g ≤ v 2 a)
    (hPad : value v 2 ({d,e} : Finset Good) ≤ v 2 y + v 2 a) : HasCompleteEFX v := by
  classical
  let L := threeTails x y z
  let P : Finset Good := {d,e}
  let S := L \ P
  let R := S.erase a
  let Z := insert z R
  by_cases hBal : ∃ T : Finset Good, T ⊆ R ∧ T.card = 2 ∧
      value v 3 P ≤ v 3 z + value v 3 T
  · exact common_native_small_c_balanced_finish ctx hc d e hop a ha haMax hPad hBal
  have hAL : a ∈ L := (Finset.mem_sdiff.mp ha).1
  have hAN : a ∉ P := (Finset.mem_sdiff.mp ha).2
  have hPL : P ⊆ L := hop.d_top.pair_subset
  have hPc : P.card = 2 := hop.d_top.pair_size
  have hSc : S.card = 4 := by
    rw [Finset.card_sdiff_of_subset hPL,threeTails_card x y z ctx.xy ctx.xz ctx.yz,hPc]
  have hRc : R.card = 3 := by rw [Finset.card_erase_of_mem ha,hSc]
  have hRS : R ⊆ S := Finset.erase_subset _ _
  have hRL : R ⊆ L := fun _ hr => (Finset.mem_sdiff.mp (hRS hr)).1
  have hxZ : x ∉ Z := by
    intro h
    rcases Finset.mem_insert.mp h with he | he
    · exact ctx.xz he
    · exact (threeTails_avoids (hRL he)).1 rfl
  have hzR : z ∉ R := fun hh => (threeTails_avoids (hRL hh)).2.2 rfl
  have hParts : R ∪ P = L.erase a := by
    ext r
    constructor
    · intro hr
      rcases Finset.mem_union.mp hr with hh | hh
      · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hh).1,hRL hh⟩
      · exact Finset.mem_erase.mpr ⟨fun he => hAN (he ▸ hh),hPL hh⟩
    · intro hr
      by_cases hh : r ∈ P
      · exact Finset.mem_union_right _ hh
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr
           ⟨(Finset.mem_erase.mp hr).1,Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hr,hh⟩⟩)
  have hStock : Complete (![({x} : Finset Good),Z,{y,a},P] : Agent → Finset Good) := by
    apply complete_native_reserve_cut ctx.xy ctx.xz ctx.yz hAL
    constructor
    · apply Finset.disjoint_left.mpr
      intro t ht hp
      rcases Finset.mem_insert.mp ht with he | he
      · exact (threeTails_avoids (hPL (he ▸ hp))).2.2 rfl
      · exact (Finset.mem_sdiff.mp (hRS he)).2 hp
    · rw [← hParts]
      ext t
      simp [Z]
  have hBudget := common_native_actual_budgets ctx hc d e hop
  have hCB := common_native_small_c_pad_budgets ctx hBudget a ha haMax hPad
  by_cases hA : LiteralHeadCap v 0 Z (v 0 x)
  · by_cases hC : LiteralHeadCap v 2 Z (v 2 y + v 2 a)
    · have hfD : Favorite v 3 z := ctx.favorites 3
      obtain ⟨hDP,hDZ,hsc⟩ := common_native_wide_scalar
        ctx.nonnegative 3 z hfD P R hPc hzR hRc hop.d_above.le (fun T hT hTc => by
          by_contra! h
          exact hBal ⟨T,hT,hTc,h.le⟩)
      have fA : Favorite v 0 x := ctx.favorites 0
      have fC : Favorite v 2 y := ctx.favorites 2
      refine common_native_small_c_chooser ctx a hAL Z P hStock hsc.symm hDZ hDP hA ?_ hC ?_ ?_
      · exact small_bundle_head_le_favorite v ctx.nonnegative 0 x fA P hPc.le
      · intro t ht
        exact (small_bundle_head_le_favorite v ctx.nonnegative 2 y fC P hPc.le t ht).trans
          (le_add_of_nonneg_right (ctx.nonnegative 2 a))
      · exact Or.inr hBudget.c_native_strict.le
    · unfold LiteralHeadCap at hC
      push Not at hC
      obtain ⟨t,ht,hSpend⟩ := hC
      exact common_native_small_c_C_spend ctx hBudget hPL a ha haMax R hRS hRc
        (Finset.notMem_erase _ _) hPc hop.d_above.le hStock hCB t ht hSpend
  · unfold LiteralHeadCap at hA
    push Not at hA
    obtain ⟨t,ht,hSpend⟩ := hA
    exact common_native_small_c_A_spend ctx hBudget a hAL R hRS hRc hxZ hzR
      hPc hop.d_above.le hStock hCB t ht hSpend

end EFXFourThird
