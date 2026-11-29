import EFXFourThird.PaddedNativeFinish

/-! The pinned padded-native front-end stops only at a literal D-wide
veto on one of the two exact greedy orientations. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

structure PaddedOrderedTails (v : Valuation) (N P : Finset Good) (a b c : Good) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  physical : ({a,b,c} : Finset Good) = N \ P
  price_ab : v 2 b ≤ v 2 a
  price_bc : v 2 c ≤ v 2 b

structure PaddedWideRefusal (v : Valuation) (x y z r : Good)
    (N W S : Finset Good) : Prop where
  cut : GreedyPhysicalInvariant v 2 y (insert y N) (W,S)
  a_cap : ∀ t ∈ W, value v 0 (W.erase t) ≤ v 0 x
  d_refusal : ∃ t ∈ W, v 3 z + v 3 r < value v 3 (W.erase t)

private theorem swapped_native_cut
    {v : Valuation} {x y z r : Good} {U V : Finset Good}
    (h : GreedyPhysicalInvariant v 2 y (insert y ((threeTails x y z).erase r)) (U,V)) :
    GreedyPhysicalInvariant v 2 y (insert y ((threeTails x y z).erase r)) (V,U) :=
  ⟨h.stock.symm,h.scalar.symm,h.floorRight,h.floorLeft⟩

set_option maxHeartbeats 1000000 in
/-- Complete the balanced and all currently guarded actual wide cuts.
The only required further proofs are the exact A-guarded D-veto cases. -/
theorem padded_native_reduce_to_two_wide_refusals
    {v : Valuation} {x y z r : Good} (ctx : OrientedThreeAnchors v x y z)
    (P : Finset Good) (h : PaddedNative v (threeTails x y z) y z r P)
    (finishY : ∀ a b c, PaddedOrderedTails v ((threeTails x y z).erase r) P a b c →
      PaddedWideRefusal v x y z r ((threeTails x y z).erase r)
        (insert c (insert b ({y,a} : Finset Good))) P → HasCompleteEFX v)
    (finishP : ∀ a b c, PaddedOrderedTails v ((threeTails x y z).erase r) P a b c →
      PaddedWideRefusal v x y z r ((threeTails x y z).erase r)
        (insert c (insert b P)) ({y,a} : Finset Good) → HasCompleteEFX v) :
    HasCompleteEFX v := by
  classical
  obtain ⟨a,b,c,U,V,hab,hac,hbc,hphysical,ab,bc,cut,shape⟩ := padded_native_actual_greedy ctx r P h
  let N := (threeTails x y z).erase r
  have old : PaddedOrderedTails v N P a b c := ⟨hab,hac,hbc,hphysical,ab,bc⟩
  have hbt (t : Good) (ht : t ∈ ({a,b,c} : Finset Good)) : t ∉ P ∧ t ≠ y := by
    rw [hphysical] at ht
    obtain ⟨hN,hNo⟩ := Finset.mem_sdiff.mp ht
    exact ⟨hNo,(threeTails_avoids (Finset.mem_of_mem_erase hN)).2.1⟩
  have haT := hbt a (by simp)
  have hbT := hbt b (by simp)
  have hcT := hbt c (by simp)
  have hyP : y ∉ P := fun ht => (threeTails_avoids (Finset.mem_of_mem_erase (h.pair_sub ht))).2.1 rfl
  have guard (W : Finset Good) (hW : W ⊆ insert y N) (hWP : y ∈ W → Disjoint W P) :=
    padded_native_active_two_heads ctx P h W hW hWP
  have oldU : y ∉ U := by
    cases shape <;> simp [hyP,hbT.2.symm,hcT.2.symm]
  have oldV : Disjoint V P := by
    cases shape <;> simp [Finset.disjoint_insert_left,hyP,haT.1,hbT.1,hcT.1]
  have gU := guard U cut.stock.left_subset (fun he => False.elim (oldU he))
  have gV := guard V cut.stock.right_subset (fun _ => oldV)
  have za : Favorite v 0 x := ctx.favorites 0
  have zd : Favorite v 3 z := ctx.favorites 3
  have wide (W S : Finset Good)
      (hCut : GreedyPhysicalInvariant v 2 y (insert y N) (W,S))
      (hWc : W.card = 4) (hSc : S.card = 2)
      (hW : PaddedActiveTwoHeads v x z r W)
      (remaining : PaddedWideRefusal v x y z r N W S → HasCompleteEFX v) :
      HasCompleteEFX v := by
    by_cases ha : ∀ t ∈ W, value v 0 (W.erase t) ≤ v 0 x
    · by_cases hd : ∀ t ∈ W, value v 3 (W.erase t) ≤ v 3 z + v 3 r
      · refine padded_native_guarded_chooser_finish ctx h.pad_mem W S hCut.stock hCut.scalar
          hCut.floorLeft hCut.floorRight ha ?_ hd ?_
        · exact small_bundle_head_le_favorite v ctx.nonnegative 0 x za S hSc.le
        · intro t ht
          exact (small_bundle_head_le_favorite v ctx.nonnegative 3 z zd S hSc.le t ht).trans
            (le_add_of_nonneg_right (ctx.nonnegative 3 r))
      · push Not at hd
        exact remaining ⟨hCut,ha,hd⟩
    · push Not at ha
      obtain ⟨t,ht,hv⟩ := ha
      exact padded_native_A_wide_spend ctx h.pad_mem W S hCut hWc hSc hW ht hv
  have ya : ({y,a} : Finset Good).card = 2 :=
    by simp [Finset.card_insert_of_notMem,haT.2.symm]
  cases shape
  · have wc : (insert c (insert b ({y,a} : Finset Good))).card = 4 := by
      simp [Finset.card_insert_of_notMem,hbc.symm,hac.symm,hab.symm,hbT.2,hcT.2,ya]
    exact wide _ _ (swapped_native_cut cut) wc h.pair_size gV (finishY a b c old)
  · have u3 : (insert b P).card = 3 := by rw [Finset.card_insert_of_notMem hbT.1,h.pair_size]
    have v3 : (insert c ({y,a} : Finset Good)).card = 3 := by
      simp [Finset.card_insert_of_notMem,hac.symm,hcT.2,ya]
    exact padded_native_actual_balanced_finish ctx h.pad_mem _ _ cut u3 v3 gU gV
  · have u3 : (insert c P).card = 3 := by rw [Finset.card_insert_of_notMem hcT.1,h.pair_size]
    have v3 : (insert b ({y,a} : Finset Good)).card = 3 := by
      simp [Finset.card_insert_of_notMem,hab.symm,hbT.2,ya]
    exact padded_native_actual_balanced_finish ctx h.pad_mem _ _ cut u3 v3 gU gV
  · have wc : (insert c (insert b P)).card = 4 := by
      simp [Finset.card_insert_of_notMem,hbc.symm,hbT.1,hcT.1,h.pair_size]
    exact wide _ _ cut wc ya gU (finishP a b c old)

end EFXFourThird
