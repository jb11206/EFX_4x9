import Pro22TwoClans.DisjointStarSetupAstra

/-! Outside-three caps suffice in disjoint native stars: cap only the
complement of one actual paid leaf, then use the exact five-bag test. -/

namespace Pro22TwoClans
open EFXThirdMethod.Foundation EFXFourThird

namespace DisjointNativeStar
variable {v : Valuation} {x y r : Good}

private theorem disjoint_star_quad_opposite
    (h : DisjointNativeStar v x y r)
    (hcaps : PureCap v (twoClanAnchors x y) (starOutside x y r) 3)
    {i j : Agent} (hopp : twoClanAnchors x y i ≠ twoClanAnchors x y j)
    {T : Finset Good} {q : Good}
    (hT : T ⊆ starOutside x y r) (hTc : T.card = 4)
    (hTf : v i (twoClanAnchors x y i) ≤ value v i T)
    (hqf : q ∈ starLeaves v x y r j) (hqt : q ∉ T) :
    HasCompleteEFX v := by
  let E : Finset Good := {r,q}
  have hE := h.leaf_pair hqf
  have hTL : T ⊆ pureGoods x y := fun g hg => Finset.mem_of_mem_erase (hT hg)
  have hd : Disjoint T E := by
    apply Finset.disjoint_left.mpr
    intro g hg hge
    simp only [E,Finset.mem_insert,Finset.mem_singleton] at hge
    rcases hge with rfl | rfl
    · exact (Finset.mem_erase.mp (hT hg)).1 rfl
    · exact hqt hg
  have hstock := Finset.union_subset hTL hE.1
  obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := opposite_clan_roles hopp
  apply complete_two_funded_banks h.nonnegative h.favorite hab hac had hbc hbd hcd T E
    (by rw [hTc,hE.2.1]; decide) hd hTf hE.2.2
    (native_not_in_pure (clanMate i) hstock) (native_not_in_pure (clanMate j) hstock)
    (by simpa only [clanMate_native] using hopp)
  · intro k g hg
    exact hcaps k (T.erase g) ((Finset.erase_subset _ _).trans hT)
      (by rw [Finset.card_erase_of_mem hg,hTc])
  · intro k
    exact small_bundle_head_le_favorite v h.nonnegative k _ (h.favorite k) E
      (by change E.card ≤ 2; rw [hE.2.1])

private theorem disjoint_star_quad_mate
    (h : DisjointNativeStar v x y r)
    (hcaps : PureCap v (twoClanAnchors x y) (starOutside x y r) 3)
    (i : Agent) {T : Finset Good} {q : Good}
    (hT : T ⊆ starOutside x y r) (hTc : T.card = 4)
    (hTf : v i (twoClanAnchors x y i) ≤ value v i T)
    (hqf : q ∈ starLeaves v x y r (clanMate i)) (hqt : q ∉ T) :
    HasCompleteEFX v := by
  let E : Finset Good := {r,q}
  have hE := h.leaf_pair hqf
  have hTL : T ⊆ pureGoods x y := fun g hg => Finset.mem_of_mem_erase (hT hg)
  have hd : Disjoint T E := by
    apply Finset.disjoint_left.mpr
    intro g hg hge
    simp only [E,Finset.mem_insert,Finset.mem_singleton] at hge
    rcases hge with rfl | rfl
    · exact (Finset.mem_erase.mp (hT hg)).1 rfl
    · exact hqt hg
  apply same_clan_paid_four_pair_at h.nonnegative h.distinct h.favorite i T E hTL hE.1
    hTc hE.2.1 hd hTf hE.2.2
  intro k g hg
  exact hcaps k (T.erase g) ((Finset.erase_subset _ _).trans hT)
    (by rw [Finset.card_erase_of_mem hg,hTc])

theorem disjoint_star_four_cap_at_zero_leaf
    (h : DisjointNativeStar v x y r)
    (hcaps : PureCap v (twoClanAnchors x y) (starOutside x y r) 3)
    (hno : ¬ HasCompleteEFX v) {q : Good} (hq : q ∈ starLeaves v x y r 0) :
    CleanFourCap v x y {r,q} := by
  classical
  intro i T hT hc
  have hT' : T ⊆ starOutside x y r \ ({q} : Finset Good) := by
    rw [← LargeSharedStar.pair_pool]
    exact hT
  have hTV : T ⊆ starOutside x y r := hT'.trans Finset.sdiff_subset
  have hqT : q ∉ T := fun hh => (Finset.mem_sdiff.mp (hT' hh)).2 (by simp)
  by_cases h3 : T.card ≤ 3
  · exact hcaps i T hTV h3
  have hTc : T.card = 4 := by omega
  by_contra! hbad
  apply hno
  fin_cases i
  · by_cases hm : ∃ p, p ∈ starLeaves v x y r 1 ∧ p ∉ T
    · obtain ⟨p,hp,hpT⟩ := hm
      exact h.disjoint_star_quad_mate hcaps 0 hTV hTc hbad.le hp hpT
    · obtain ⟨p,hp⟩ := h.nonempty_one
      have hpT : p ∈ T := by
        by_contra hpT
        exact hm ⟨p,hp,hpT⟩
      have hnp : p ∉ starLeaves v x y r 0 :=
        fun hh => Finset.disjoint_left.mp h.disjoint hh hp
      have hprice : v 0 p < v 0 q := h.paid_leaf_strict 0 hq (h.leaves_subset 1 hp) hnp
      let U := insert q (T.erase p)
      have hqe : q ∉ T.erase p := fun hh => hqT (Finset.mem_of_mem_erase hh)
      have hUP : U ⊆ starOutside x y r := by
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact h.leaves_subset 0 hq
        · exact hTV (Finset.mem_of_mem_erase ha)
      have hUc : U.card = 4 := by
        rw [Finset.card_insert_of_notMem hqe,Finset.card_erase_of_mem hpT,hTc]
      have hpU : p ∉ U := by
        have hpq : p ≠ q := fun he => hqT (he ▸ hpT)
        simp only [U,Finset.mem_insert,Finset.mem_erase,not_or]
        exact ⟨hpq,by simp⟩
      have hUf : v 0 x ≤ value v 0 U := by
        have hh := value_erase v 0 p T hpT
        have hh' := value_insert v 0 q (T.erase p) hqe
        change v 0 x < value v 0 T at hbad
        change v 0 x ≤ value v 0 (insert q (T.erase p))
        linarith
      exact h.disjoint_star_quad_mate hcaps 0 hUP hUc hUf hp hpU
  · exact h.disjoint_star_quad_mate hcaps 1 hTV hTc hbad.le hq hqT
  · exact h.disjoint_star_quad_opposite hcaps (i := 2) (j := 0)
      h.distinct.symm hTV hTc hbad.le hq hqT
  · exact h.disjoint_star_quad_opposite hcaps (i := 3) (j := 0)
      h.distinct.symm hTV hTc hbad.le hq hqT

/-- This covers all disjoint leaf widths after a true outside-three cap,
including the equality case and the nominal uncapped union of four leaves. -/
theorem complete_or_dominant_after_outside_three
    (h : DisjointNativeStar v x y r)
    (hcaps : ¬ HasCompleteEFX v →
      PureCap v (twoClanAnchors x y) (starOutside x y r) 3) :
    HasCompleteEFX v ∨
      ∃ a b : Good, a ∈ pureGoods x y ∧ b ∈ pureGoods x y ∧ a ≠ b ∧
        ∀ i, value v i ((Finset.univ : Finset Good) \ {x,y,a,b}) <
          max (v i a) (v i b) := by
  classical
  by_cases hno : HasCompleteEFX v
  · exact Or.inl hno
  obtain ⟨q,hq⟩ := h.nonempty_zero
  exact paid_pair_clean_five_complete_or_dominant h.nonnegative h.distinct h.favorite
    {r,q} ⟨0,h.leaf_pair hq⟩ (h.disjoint_star_four_cap_at_zero_leaf (hcaps hno) hno hq)

end DisjointNativeStar
end Pro22TwoClans
