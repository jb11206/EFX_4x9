import EFXFourThird.PaddedNativeGreedy

/-! Fixed literal outside guards of the actual padded-native scalar cut. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

structure PaddedActiveTwoHeads (v : Valuation) (x z r : Good) (W : Finset Good) : Prop where
  shared : ∀ i : Agent, i = 0 ∨ i = 1 → ∀ T : Finset Good,
    T ⊆ W → T.card = 2 → value v i T ≤ v i x
  guardD : ∀ T : Finset Good, T ⊆ W → T.card = 2 → value v 3 T ≤ v 3 z + v 3 r

private theorem padded_native_outside_mark_cap
    {v : Valuation} {x y z r : Good} (ctx : OrientedThreeAnchors v x y z)
    (P : Finset Good) (h : PaddedNative v (threeTails x y z) y z r P)
    {i : Agent} (hi : i = 0 ∨ i = 1)
    {t : Good} (ht : t ∈ (threeTails x y z).erase r \ P) :
    v i y + v i t ≤ v i x := by
  obtain ⟨hTl,hTP⟩ := Finset.mem_sdiff.mp ht
  by_contra! hp
  exact hTP (three_anchors_paid_pair_contains_paid_pad ctx.nonnegative x y z ctx.xy ctx.xz ctx.yz
    ctx.no_seed hi (Or.inl rfl) (Finset.mem_of_mem_erase hTl) hp.le
    P (h.pair_sub.trans (Finset.erase_subset _ _)) h.pair_size h.c_paid)

theorem padded_native_active_two_heads
    {v : Valuation} {x y z r : Good} (ctx : OrientedThreeAnchors v x y z)
    (P : Finset Good) (h : PaddedNative v (threeTails x y z) y z r P)
    (W : Finset Good) (hW : W ⊆ insert y ((threeTails x y z).erase r))
    (hWP : y ∈ W → Disjoint W P) :
    PaddedActiveTwoHeads v x z r W := by
  let L := threeTails x y z
  let R := L.erase r
  have splitPair (T : Finset Good) (hT : T ⊆ W) (hc : T.card = 2) :
      T ⊆ R ∨ ∃ t ∈ R \ P, T = {y,t} := by
    by_cases hyT : y ∈ T
    · right
      have hh : (T.erase y).card = 1 := by rw [Finset.card_erase_of_mem hyT,hc]
      obtain ⟨t,ht⟩ := Finset.card_eq_one.mp hh
      have htm : t ∈ T.erase y := by simp [ht]
      obtain ⟨htne,htT⟩ := Finset.mem_erase.mp htm
      have htW := hT htT
      have htR := (Finset.mem_insert.mp (hW htW)).resolve_left htne
      have htP := Finset.disjoint_left.mp (hWP (hT hyT)) htW
      exact ⟨t,Finset.mem_sdiff.mpr ⟨htR,htP⟩,by rw [← ht,Finset.insert_erase hyT]⟩
    · left
      intro t ht
      exact (Finset.mem_insert.mp (hW (hT ht))).resolve_left (fun h => hyT (h ▸ ht))
  constructor
  · intro i hi T hT hTc
    rcases splitPair T hT hTc with ht | ⟨t,ht,he⟩
    · exact (three_anchors_shared_pure_pair_caps ctx.nonnegative x y z ctx.xy ctx.xz ctx.yz
        ctx.no_seed i hi T (ht.trans (Finset.erase_subset _ _)) hTc).le
    · have hy : y ≠ t := (threeTails_avoids (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp ht).1)).2.1.symm
      rw [he,value_physical_pair v i hy]
      exact padded_native_outside_mark_cap ctx P h hi ht
  · intro T hT hTc
    rcases splitPair T hT hTc with ht | ⟨t,ht,he⟩
    · exact h.d_two_head T ht hTc
    · have hy : y ≠ t := (threeTails_avoids (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp ht).1)).2.1.symm
      rw [he,value_physical_pair v 3 hy]
      have hq : t ∈ L \ insert r P := by
        obtain ⟨htR,htNo⟩ := Finset.mem_sdiff.mp ht
        obtain ⟨hrn,htl⟩ := Finset.mem_erase.mp htR
        exact Finset.mem_sdiff.mpr ⟨htl,fun hm => (Finset.mem_insert.mp hm).elim hrn htNo⟩
      have favD : Favorite v 3 z := ctx.favorites 3
      exact add_le_add (favD y) (h.d_atom_head t hq)

theorem complete_padded_native_cut
    {x y z r : Good} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hr : r ∈ threeTails x y z) {U V : Finset Good}
    (hs : ScalarStock (insert y ((threeTails x y z).erase r)) U V) :
    Complete (![({x} : Finset Good),U,V,{z,r}] : Agent → Finset Good) := by
  classical
  let L := threeTails x y z
  let W := insert y (L.erase r)
  let A : Finset Good := {x}
  let K : Finset Good := {z,r}
  obtain ⟨hrx,hry,hrz⟩ := threeTails_avoids hr
  have hL : L.card = 6 := threeTails_card x y z hxy hxz hyz
  have hxW : x ∉ W := by
    intro hm
    rcases Finset.mem_insert.mp hm with he | he
    · exact hxy he
    · exact (threeTails_avoids (Finset.mem_of_mem_erase he)).1 rfl
  have hyL : y ∉ L := fun hm => (threeTails_avoids hm).2.1 rfl
  have hzW : z ∉ W := by
    intro hm
    rcases Finset.mem_insert.mp hm with he | he
    · exact hyz.symm he
    · exact (threeTails_avoids (Finset.mem_of_mem_erase he)).2.2 rfl
  have hrW : r ∉ W := by simp [W,hry]
  have haU : Disjoint A U := Finset.disjoint_singleton_left.mpr (fun hm => hxW (hs.left_subset hm))
  have haV : Disjoint A V := Finset.disjoint_singleton_left.mpr (fun hm => hxW (hs.right_subset hm))
  have haK : Disjoint A K := by simp [A,K,hxz,hrx.symm]
  have hUK : Disjoint U K := by
    simp only [K,Finset.disjoint_insert_right,Finset.disjoint_singleton_right]
    exact ⟨fun hm => hzW (hs.left_subset hm),fun hm => hrW (hs.left_subset hm)⟩
  have hVK : Disjoint V K := by
    simp only [K,Finset.disjoint_insert_right,Finset.disjoint_singleton_right]
    exact ⟨fun hm => hzW (hs.right_subset hm),fun hm => hrW (hs.right_subset hm)⟩
  have cardW : W.card = 6 := by
    unfold W
    rw [Finset.card_insert_of_notMem (fun hm => hyL (Finset.mem_of_mem_erase hm)),
      Finset.card_erase_of_mem hr,hL]
  have cardK : K.card = 2 := by simp [K,Finset.card_insert_of_notMem,hrz.symm]
  have cardUV : U.card + V.card = 6 := by
    rw [← Finset.card_union_of_disjoint hs.disjoint,hs.union_eq]
    exact cardW
  apply complete_of_disjoint_card
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals
      first
      | contradiction
      | exact haU
      | exact haU.symm
      | exact haV
      | exact haV.symm
      | exact haK
      | exact haK.symm
      | exact hs.disjoint
      | exact hs.disjoint.symm
      | exact hUK
      | exact hUK.symm
      | exact hVK
      | exact hVK.symm
  · rw [Fin.sum_univ_four]
    change A.card + U.card + V.card + K.card = 9
    have hA : A.card = 1 := Finset.card_singleton _
    omega

end EFXFourThird
