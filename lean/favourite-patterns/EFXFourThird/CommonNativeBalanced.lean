import EFXFourThird.CommonNativeChooser

/-! The small-C, balanced-D 3/3 completion from the pinned unique
common-native large-surplus proof, with distinct physical custody. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

/-- Preserve the bare x and y+a while recutting the actual remaining six. -/
theorem complete_native_reserve_cut
    {x y z a : Good} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (ha : a ∈ threeTails x y z) {U V : Finset Good}
    (h : ScalarStock (insert z ((threeTails x y z).erase a)) U V) :
    Complete (![({x} : Finset Good),U,{y,a},V] : Agent → Finset Good) := by
  classical
  let A : Finset Good := {x}
  let C : Finset Good := {y,a}
  let S := insert z ((threeTails x y z).erase a)
  have hU : U ⊆ S := h.left_subset
  have hV : V ⊆ S := h.right_subset
  have hxS : x ∉ S := by
    intro he
    rcases Finset.mem_insert.mp he with he | he
    · exact hxz he
    · exact (threeTails_avoids (Finset.mem_of_mem_erase he)).1 rfl
  have hyS : y ∉ S := by
    intro he
    rcases Finset.mem_insert.mp he with he | he
    · exact hyz he
    · exact (threeTails_avoids (Finset.mem_of_mem_erase he)).2.1 rfl
  have haS : a ∉ S := by simp [S,(threeTails_avoids ha).2.2]
  have hAU : Disjoint A U := by
    simp only [A,Finset.disjoint_singleton_left]
    exact fun h => hxS (hU h)
  have hAV : Disjoint A V := by
    simp only [A,Finset.disjoint_singleton_left]
    exact fun h => hxS (hV h)
  have hAC : Disjoint A C := by simp [A,C,hxy,(threeTails_avoids ha).1.symm]
  have hCU : Disjoint C U := by
    simp only [C,Finset.disjoint_insert_left,Finset.disjoint_singleton_left]
    exact ⟨fun h => hyS (hU h), fun h => haS (hU h)⟩
  have hCV : Disjoint C V := by
    simp only [C,Finset.disjoint_insert_left,Finset.disjoint_singleton_left]
    exact ⟨fun h => hyS (hV h), fun h => haS (hV h)⟩
  have cardS : S.card = 6 := by
    unfold S
    rw [Finset.card_insert_of_notMem
      (fun h => (threeTails_avoids (Finset.mem_of_mem_erase h)).2.2 rfl),
       Finset.card_erase_of_mem ha, threeTails_card x y z hxy hxz hyz]
  have cardC : C.card = 2 := by
    simp [C,Finset.card_insert_of_notMem,(threeTails_avoids ha).2.1.symm]
  have cardUV : U.card + V.card = 6 := by
    rw [← Finset.card_union_of_disjoint h.disjoint,h.union_eq]
    exact cardS
  apply complete_of_disjoint_card
  · intro i j hne
    fin_cases i <;> fin_cases j
    all_goals
      first
      | contradiction
      | exact hAU
      | exact hAU.symm
      | exact hAC
      | exact hAC.symm
      | exact hAV
      | exact hAV.symm
      | exact hCU
      | exact hCU.symm
      | exact hCV
      | exact hCV.symm
      | exact h.disjoint
      | exact h.disjoint.symm
  · rw [Fin.sum_univ_four]
    change A.card + U.card + C.card + V.card = 9
    have hA : A.card = 1 := Finset.card_singleton _
    omega

/-- When the C pad pays the raw native pair and the D margin fits within
a residual two-set, the balanced 3/3 chooser completes all four rows. -/
theorem common_native_small_c_balanced_finish
    {v : Valuation} {x y z : Good} (ctx : OrientedThreeAnchors v x y z)
    (hc : ¬ NativePurePairCap v 2 y (threeTails x y z))
    (d e : Good) (h : CommonNativeLarge v (threeTails x y z) y z d e)
    (a : Good) (ha : a ∈ threeTails x y z \ ({d,e} : Finset Good))
    (haMax : ∀ r ∈ threeTails x y z \ ({d,e} : Finset Good), v 2 r ≤ v 2 a)
    (hCpad : value v 2 ({d,e} : Finset Good) ≤ v 2 y + v 2 a)
    (hUpper : ∃ T : Finset Good, T ⊆ (threeTails x y z \ ({d,e} : Finset Good)).erase a ∧
      T.card = 2 ∧ value v 3 ({d,e} : Finset Good) ≤ v 3 z + value v 3 T) :
    HasCompleteEFX v := by
  classical
  let L := threeTails x y z
  let P : Finset Good := {d,e}
  let S := L \ P
  let R := S.erase a
  have hAL : a ∈ L := (Finset.mem_sdiff.mp ha).1
  have hAN : a ∉ P := (Finset.mem_sdiff.mp ha).2
  have hPL : P ⊆ L := h.d_top.pair_subset
  have hPc : P.card = 2 := h.d_top.pair_size
  have hSc : S.card = 4 := by
    rw [Finset.card_sdiff_of_subset hPL,threeTails_card x y z ctx.xy ctx.xz ctx.yz,hPc]
  have hRc : R.card = 3 := by rw [Finset.card_erase_of_mem ha,hSc]
  have hRS : R ⊆ S := Finset.erase_subset _ _
  have hRL : R ⊆ L := fun _ hr => (Finset.mem_sdiff.mp (hRS hr)).1
  have hPR : Disjoint P R := Finset.disjoint_left.mpr
    (fun {_} hp hr => (Finset.mem_sdiff.mp (hRS hr)).2 hp)
  have hzP : z ∉ P := fun hh => (threeTails_avoids (hPL hh)).2.2 rfl
  have hzR : z ∉ R := fun hh => (threeTails_avoids (hRL hh)).2.2 rfl
  have hParts : P ∪ R = L.erase a := by
    ext r
    constructor
    · intro hr
      rcases Finset.mem_union.mp hr with hh | hh
      · exact Finset.mem_erase.mpr ⟨fun he => hAN (he ▸ hh),hPL hh⟩
      · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hh).1,hRL hh⟩
    · intro hr
      by_cases hh : r ∈ P
      · exact Finset.mem_union_left _ hh
      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr
           ⟨(Finset.mem_erase.mp hr).1,Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hr,hh⟩⟩)
  have hBudget := common_native_actual_budgets ctx hc d e h
  have hCB := common_native_small_c_pad_budgets ctx hBudget a ha haMax hCpad
  obtain ⟨k,hk,hStock,hXc,hYc,hXpay,hYpay,hs⟩ := common_native_balanced_scalar
    ctx.nonnegative 3 z (ctx.favorites 3) P R hPc hRc hPR hzP hzR h.d_above.le
    (fun t ht => (h.d_large t (hRS ht)).le) hUpper
  let Q := R.erase k
  let U := insert z Q
  let V := insert k P
  have hQS : Q ⊆ S := (Finset.erase_subset _ _).trans hRS
  have hQL : Q ⊆ L := (Finset.erase_subset _ _).trans hRL
  have hVS : V ⊆ L := Finset.insert_subset_iff.mpr ⟨hRL hk,hPL⟩
  have hQc : Q.card = 2 := by rw [Finset.card_erase_of_mem hk,hRc]
  have hzQ : z ∉ Q := fun he => hzR (Finset.mem_of_mem_erase he)
  have stock : Complete (![({x} : Finset Good),U,{y,a},V] : Agent → Finset Good) := by
    apply complete_native_reserve_cut ctx.xy ctx.xz ctx.yz hAL
    rw [← hParts]
    exact hStock
  apply common_native_small_c_chooser ctx a hAL U V stock hs hXpay hYpay
  · exact literal_insert_pair_heads 0 Q z _ hQc hzQ
      (hBudget.shared_pure 0 (Or.inl rfl) Q hQL hQc)
      (fun t ht => (hBudget.shared_z_tail 0 (Or.inl rfl) t (hQS ht)).le)
  · intro t ht
    apply hBudget.shared_pure 0 (Or.inl rfl) (V.erase t)
    · exact (Finset.erase_subset _ _).trans hVS
    · rw [Finset.card_erase_of_mem ht,hYc]
  · exact literal_insert_pair_heads 2 Q z _ hQc hzQ
      (hCB.1 Q hQL hQc) (fun t ht => hCB.2 t (hQS ht))
  · intro t ht
    apply hCB.1 (V.erase t)
    · exact (Finset.erase_subset _ _).trans hVS
    · rw [Finset.card_erase_of_mem ht,hYc]
  · right
    exact hBudget.c_native_strict.le.trans (value_subset_monotone ctx.nonnegative 2 (Finset.subset_insert _ _))

end EFXFourThird
