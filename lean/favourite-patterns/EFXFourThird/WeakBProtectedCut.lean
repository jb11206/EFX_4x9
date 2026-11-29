import EFXFourThird.ProtectedFloorScalar

/-! The physical protected cut in both original weak-B crossings. A
paid triple cannot leave q behind, and the third-pad case additionally
protects p against any at-most-three deletion reaching y. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

structure WeakBProtectedCut (v : Valuation) (x y z p : Good) (M P K : Finset Good) : Prop where
  stock : ScalarStock (insert y ((threeTails x y z).erase p)) P (insert y K)
  pTail : P ⊆ (threeTails x y z).erase p
  kTail : K ⊆ (threeTails x y z).erase p
  markers : M ⊆ P
  width : (P.card = 4 ∧ K.card = 1) ∨ (P.card = 3 ∧ K.card = 2) ∨ (P.card = 2 ∧ K.card = 3)
  pureFloor : v 1 y ≤ value v 1 P
  scalar : ScalarIsEFX v 1 P (insert y K)

set_option maxHeartbeats 3500000 in
theorem weak_B_protected_y_cut
    {v : Valuation} {x y z q p : Good} (ctx : OrientedThreeAnchors v x y z)
    (pL : p ∈ threeTails x y z)
    (marks : Finset Good) (hq : q ∈ marks)
    (low : value v 1 ((threeTails x y z).erase q) < v 1 y)
    (screen : ∀ m ∈ marks, m ≠ q → ∀ W : Finset Good, W ⊆ (threeTails x y z).erase m →
      W.card ≤ 3 → value v 1 W ≤ v 1 y)
    (H : Finset Good) (hf : H ⊆ (threeTails x y z).erase p) (hc : H.card = 3)
    (hm : marks ⊆ H) (hp : v 1 y ≤ value v 1 H) :
    ∃ P K, WeakBProtectedCut v x y z p marks P K := by
  let L := threeTails x y z
  let F := L.erase p
  let S := insert y F
  have fc : F.card = 5 := by
    change ((threeTails x y z).erase p).card = 5
    rw [Finset.card_erase_of_mem pL,threeTails_card x y z ctx.xy ctx.xz ctx.yz]
  have nY : y ∉ F := fun h => (threeTails_avoids (Finset.mem_of_mem_erase h)).2.1 rfl
  have sc : S.card = 6 := by change (insert y F).card = 6; rw [Finset.card_insert_of_notMem nY,fc]
  have ceiling (a : Good) (ha : a ∈ S) : v 1 a ≤ v 1 y := by
    rcases Finset.mem_insert.mp ha with he | he
    · rw [he]
    · exact ctx.pure_ceiling a (Finset.mem_of_mem_erase he)
  let Rem := F \ H
  let A0 := insert y Rem
  have cRem : Rem.card = 2 := by change (F \ H).card = 2; rw [Finset.card_sdiff_of_subset hf,fc,hc]
  have yRem : y ∉ Rem := fun h => nY (Finset.mem_sdiff.mp h).1
  have stock0 : ScalarStock S A0 H := by
    refine ⟨?_,?_⟩
    · apply Finset.disjoint_left.mpr
      intro a ha hh
      rcases Finset.mem_insert.mp ha with he | he
      · exact nY (he ▸ hf hh)
      · exact (Finset.mem_sdiff.mp he).2 hh
    · change insert y (F \ H) ∪ H = insert y F
      rw [Finset.insert_union,Finset.sdiff_union_of_subset hf]
  have init : ∃ A B : Finset Good, ScalarStock S A B ∧
      2 ≤ A.card ∧ 2 ≤ B.card ∧ ScalarKeepSeparate y marks A B ∧
      v 1 y ≤ value v 1 A ∧ v 1 y ≤ value v 1 B := by
    refine ⟨A0,H,stock0,?_,by omega,Or.inl ⟨Finset.mem_insert_self _ _,hm⟩,?_,hp⟩
    · change 2 ≤ (insert y Rem).card
      rw [Finset.card_insert_of_notMem yRem,cRem]; decide
    · exact atom_le_whole_of_member ctx.nonnegative 1 A0 (Finset.mem_insert_self _ _)
  have pureAbsent (A B : Finset Good) (st : ScalarStock S A B) (yA : y ∈ A) : B ⊆ F := by
    intro r hr
    exact (Finset.mem_insert.mp (st.right_subset hr)).resolve_left (fun e =>
      Finset.disjoint_left.mp st.disjoint yA (e ▸ hr))
  have imm (A B : Finset Good) (st : ScalarStock S A B) (ac : 2 ≤ A.card) (bc : 2 ≤ B.card)
      (sep : ScalarKeepSeparate y marks A B) (g : Good) (hg : g ∈ B) (keep : g = y ∨ g ∈ marks) :
      value v 1 (B.erase g) ≤ v 1 y := by
    have sum : A.card + B.card = 6 := by rw [← Finset.card_union_of_disjoint st.disjoint,st.union_eq,sc]
    have card : (B.erase g).card ≤ 3 := by rw [Finset.card_erase_of_mem hg]; omega
    rcases keep with eq | mark
    · subst g
      have inA : q ∈ A := by
        rcases sep with h | h
        · exact (Finset.disjoint_left.mp st.disjoint h.1 hg).elim
        · exact h.2 hq
      have hh : B.erase y ⊆ L.erase q := by
        intro t ht
        have tb := Finset.mem_of_mem_erase ht
        have out := (Finset.mem_erase.mp ht).1
        have tF := (Finset.mem_insert.mp (st.right_subset tb)).resolve_left out
        exact Finset.mem_erase.mpr ⟨fun e => Finset.disjoint_left.mp st.disjoint inA (e ▸ tb),
          Finset.mem_of_mem_erase tF⟩
      exact (value_subset_monotone ctx.nonnegative 1 hh).trans low.le
    have yA : y ∈ A := by
      rcases sep with h | h
      · exact h.1
      · exact (Finset.disjoint_left.mp st.disjoint (h.2 mark) hg).elim
    have bf : B ⊆ F := pureAbsent A B st yA
    have hs : B.erase g ⊆ L.erase g := by
      intro t ht
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ht).1,Finset.mem_of_mem_erase
        (bf (Finset.mem_of_mem_erase ht))⟩
    by_cases eq : g = q
    · subst g
      exact (value_subset_monotone ctx.nonnegative 1 hs).trans low.le
    · exact screen g mark eq _ hs card
  obtain ⟨A,P,st,ac,pc,yA,hP,af,pf,scal⟩ :=
    scalar_six_keep_physical_marks ctx.nonnegative 1 y S marks ceiling imm init
  let K := A.erase y
  have ka : insert y K = A := Finset.insert_erase yA
  have kp : K ⊆ F := fun r hr =>
    (Finset.mem_insert.mp (st.left_subset (Finset.mem_of_mem_erase hr))).resolve_left
      (Finset.mem_erase.mp hr).1
  have pp := pureAbsent A P st yA
  have sum : A.card + P.card = 6 := by rw [← Finset.card_union_of_disjoint st.disjoint,st.union_eq,sc]
  have kc : K.card = A.card - 1 := Finset.card_erase_of_mem yA
  refine ⟨P,K,?_,pp,kp,hP,by omega,pf,?_⟩
  · rw [ka]; exact st.symm
  · rw [ka]; exact scal.symm

end EFXFourThird
