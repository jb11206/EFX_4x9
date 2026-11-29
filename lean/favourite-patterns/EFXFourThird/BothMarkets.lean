import EFXFourThird.QuartetCut

/-! Both detached paid-pad markets meet the residual four pure tails.
This is the first exact market configuration of the pinned shared-pure-atom proof. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem complete_of_disjoint_card
    (X : Agent → Finset Good) (hdis : ∀ i j, i ≠ j → Disjoint (X i) (X j))
    (hcard : ∑ i : Agent, (X i).card = 9) : Complete X := by
  classical
  let S := (Finset.univ : Finset Agent).biUnion X
  have hS : S.card = Fintype.card Good := by
    unfold S
    rw [Finset.card_biUnion (fun i _ j _ hij => hdis i j hij),hcard]
    decide
  have hU := Finset.eq_univ_of_card S hS
  intro g
  have hg : g ∈ S := by rw [hU]; exact Finset.mem_univ _
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hg
  refine ⟨i,hi,?_⟩
  intro j hj
  by_contra h
  exact (Finset.disjoint_left.mp (hdis j i h)) hj hi

/-- Exact no-seed exit when both detached markets have a paid mark in the
four tails left after reserving B's greatest physical pair. -/
theorem three_anchors_both_markets
    {v : Valuation} (hn : Nonnegative v) (x y z : Good)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hp : ∀ i, Favorite v i (threeAnchors x y z i))
    (hno : ¬ ∃ X g, PairSeed v (threeAnchors x y z) X g)
    (P : Finset Good) (hP : P ⊆ threeTails x y z) (hPc : P.card = 2)
    {p : Good} (hpP : p ∈ P) (hpm : ∀ t ∈ threeTails x y z, v 1 t ≤ v 1 p)
    (hpY : v 1 y ≤ v 1 p) (hpZ : v 1 z ≤ v 1 p)
    {a b : Agent} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    {m n : Good} (hm : m ∈ threeTails x y z \ P) (hN : n ∈ threeTails x y z \ P)
    (hmarketC : v a x ≤ v a y + v a m)
    (hmarketD : v b x ≤ v b z + v b n) :
    HasCompleteEFX v := by
  classical
  let L := threeTails x y z
  let R := L \ P
  have hcR : R.card = 4 := by
    rw [Finset.card_sdiff_of_subset hP,threeTails_card x y z hxy hxz hyz,hPc]
  obtain ⟨r,hr,hCr⟩ := Finset.exists_max_image R (v 2)
    (Finset.card_pos.mp (by omega))
  let S := R.erase r
  have hcS : S.card = 3 := by rw [Finset.card_erase_of_mem hr,hcR]
  obtain ⟨s,hs,hDs⟩ := Finset.exists_max_image S (v 3)
    (Finset.card_pos.mp (by omega))
  let U := S.erase s
  have hcU : U.card = 2 := by rw [Finset.card_erase_of_mem hs,hcS]
  have hUR : U ⊆ R := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hUL : U ⊆ L := fun _ hu => (Finset.mem_sdiff.mp (hUR hu)).1
  have hPU : Disjoint P U := by
    apply Finset.disjoint_left.mpr
    intro t hp ht
    exact (Finset.mem_sdiff.mp (hUR ht)).2 hp
  let W := P ∪ U
  have hWL : W ⊆ L := Finset.union_subset hP hUL
  have hcW : W.card = 4 := by rw [Finset.card_union_of_disjoint hPU,hPc,hcU]
  have hsR : s ∈ R := Finset.mem_of_mem_erase hs
  have hrL := (Finset.mem_sdiff.mp hr).1
  have hsL := (Finset.mem_sdiff.mp hsR).1
  have hrs : r ≠ s := (Finset.mem_erase.mp hs).1.symm
  have atom (k : Good) (hk : k ∈ L) : k ≠ x ∧ k ≠ y ∧ k ≠ z := by
    simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using (Finset.mem_sdiff.mp hk).2
  have noR : r ∉ W := by
    simp only [W, Finset.mem_union, not_or]
    exact ⟨(Finset.mem_sdiff.mp hr).2,fun h => Finset.notMem_erase _ _ (Finset.mem_of_mem_erase h)⟩
  have noS : s ∉ W := by
    simp only [W, Finset.mem_union, not_or]
    exact ⟨(Finset.mem_sdiff.mp hsR).2,Finset.notMem_erase _ _⟩
  have noX : x ∉ W := fun h => (atom x (hWL h)).1 rfl
  have noY : y ∉ W := fun h => (atom y (hWL h)).2.1 rfl
  have noZ : z ∉ W := fun h => (atom z (hWL h)).2.2 rfl
  let C : Finset Good := {y,r}
  let D : Finset Good := {z,s}
  have hcC : C.card = 2 := by simp [C,Finset.card_insert_of_notMem,(atom r hrL).2.1.symm]
  have hcD : D.card = 2 := by simp [D,Finset.card_insert_of_notMem,(atom s hsL).2.2.symm]
  have dXW : Disjoint ({x} : Finset Good) W := by simp [noX]
  have dXC : Disjoint ({x} : Finset Good) C := by simp [C,hxy,(atom r hrL).1.symm]
  have dXD : Disjoint ({x} : Finset Good) D := by simp [D,hxz,(atom s hsL).1.symm]
  have dWC : Disjoint W C := by simp [C,Finset.disjoint_insert_right,noY,noR]
  have dWD : Disjoint W D := by simp [D,Finset.disjoint_insert_right,noZ,noS]
  have dCD : Disjoint C D := by
    simp [C,D,hyz.symm,(atom s hsL).2.1,(atom r hrL).2.2.symm,hrs.symm]
  have stocks : Complete (![({x} : Finset Good), W, C, D] : Agent → Finset Good) := by
    apply complete_of_disjoint_card
    · intro i j hij
      fin_cases i <;> fin_cases j
      all_goals
        first
        | contradiction
        | exact dXW
        | exact dXW.symm
        | exact dXC
        | exact dXC.symm
        | exact dXD
        | exact dXD.symm
        | exact dWC
        | exact dWC.symm
        | exact dWD
        | exact dWD.symm
        | exact dCD
        | exact dCD.symm
    · rw [Fin.sum_univ_four]
      simp [hcW,hcC,hcD]
  have Cprice : value v 2 C = v 2 y + v 2 r := by
    simp [C,value,(atom r hrL).2.1.symm]
  have Dprice : value v 3 D = v 3 z + v 3 s := by
    simp [D,value,(atom s hsL).2.2.symm]
  have inR (t : Good) (ht : t ∈ W) (hrt : t ∈ R) : t ∈ U := by
    rcases Finset.mem_union.mp ht with h | h
    · exact False.elim ((Finset.mem_sdiff.mp hrt).2 h)
    · exact h
  have threeInR (H : Finset Good) (hHW : H ⊆ W) (hH : H.card = 3) :
      ∃ t ∈ H, t ∈ R := by
    by_contra! h
    have he : H ⊆ P := by
      intro t ht
      rcases Finset.mem_union.mp (hHW ht) with hm | hm
      · exact hm
      · exact False.elim (h t ht (hUR hm))
    have hlo := Finset.card_le_card he
    omega
  apply shared_quartet_cut hn x y z hp W C D hcW hcC hcD stocks
  · intro H hHW hH
    exact (three_anchors_shared_pure_pair_caps hn x y z hxy hxz hyz hno 0 (Or.inl rfl)
      H (hHW.trans hWL) hH).le
  · intro t ht
    have hpW : p ∈ W := Finset.mem_union_left _ hpP
    have hpReceipt : v 1 p ≤ value v 1 W := by
      simpa [value] using value_subset_monotone hn 1 (Finset.singleton_subset_iff.mpr hpW)
    have hbPrice : v 1 t ≤ v 1 p := by
      simp only [C,D,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at ht
      rcases ht with (rfl | rfl) | (rfl | rfl)
      · exact hpY
      · exact hpm _ hrL
      · exact hpZ
      · exact hpm _ hsL
    exact hbPrice.trans hpReceipt
  · rw [Cprice]
    exact le_add_of_nonneg_right (hn 2 r)
  · rw [Dprice]
    exact le_add_of_nonneg_right (hn 3 s)
  · intro H hHW hH
    rw [Cprice]
    exact three_anchors_market_pad_guard hn x y z hxy hxz hyz hno ha
      (Or.inl rfl) (hp 2) r m (Finset.mem_sdiff.mp hm).1 hmarketC R H hm
      (hHW.trans hWL) hH (threeInR H hHW) (fun t _ ht => hCr t ht)
  · intro H hHW hH
    rw [Dprice]
    exact three_anchors_market_pad_guard hn x y z hxy hxz hyz hno hb
      (Or.inr rfl) (hp 3) s n (Finset.mem_sdiff.mp hN).1 hmarketD R H hN
      (hHW.trans hWL) hH (threeInR H hHW) (fun t ht htr =>
        hDs t (Finset.mem_of_mem_erase (inR t (hHW ht) htr)))

end EFXFourThird
