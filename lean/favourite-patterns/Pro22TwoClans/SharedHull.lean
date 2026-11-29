import Pro22TwoClans.SharedReserveComplete

/-! The full physical shared-edge triangle / three-mark-hull entrance.
All shared-reserve invoices are derived from actual paid support and
finite physical top subsets. UNCHECKED pending pinned Lean replay. -/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

theorem unpaid_row_pure_pair_cap
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (i : Agent)
    (hempty : ¬ ∃ P, NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i P) :
    ∀ P : Finset Good, P ⊆ pureGoods x y → P.card ≤ 2 →
      value v i P ≤ v i (twoClanAnchors x y i) := by
  intro P hP hc
  obtain ⟨Q,hPQ,hQL,hQc⟩ := Finset.exists_subsuperset_card_eq hP hc
    (by rw [pureGoods_card hxy]; decide : 2 ≤ (pureGoods x y).card)
  by_contra! hbad
  exact hempty ⟨Q,hQL,hQc,hbad.le.trans (value_subset_monotone hn i hPQ)⟩

/-- A true outsider cannot be as dear as either endpoint of an actually
paid edge in a three-mark paid hull: physical replacement would create
another paid edge outside that hull. -/
theorem paid_hull_endpoint_dominates_outsider
    {v : Valuation} {x y : Good} {K E : Finset Good} {i : Agent}
    (hHull : ∀ P ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y), P ⊆ K)
    (hE : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i E)
    {a t : Good} (ha : a ∈ E) (ht : t ∈ pureGoods x y) (htK : t ∉ K) :
    v i t < v i a := by
  classical
  have hEK : E ⊆ K := hHull E (mem_paidSupport.mpr ⟨i,hE⟩)
  have htE : t ∉ E := fun he => htK (hEK he)
  have htErase : t ∉ E.erase a := fun he => htE (Finset.mem_of_mem_erase he)
  by_contra! hprice
  let P := insert t (E.erase a)
  have hP : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i P := by
    refine ⟨?_,?_,?_⟩
    · intro g hg
      rcases Finset.mem_insert.mp hg with rfl | hg
      · exact ht
      · exact hE.1 (Finset.mem_of_mem_erase hg)
    · rw [Finset.card_insert_of_notMem htErase,Finset.card_erase_of_mem ha,hE.2.1]
    · have hOld := value_erase v i a E ha
      have hNew := value_insert v i t (E.erase a) htErase
      change v i (twoClanAnchors x y i) ≤ value v i (insert t (E.erase a))
      linarith [hE.2.2]
  exact htK (hHull P (mem_paidSupport.mpr ⟨i,hP⟩) (Finset.mem_insert_self _ _))

/-- A top-three clean set contains a true outsider, and every omitted
physical label is no dearer than that outsider. Thus every padded-reserve
head is bought by the raw paid pair at the cutter. -/
theorem hull_three_top_padding
    {v : Valuation} {x y : Good} {K E : Finset Good} {i : Agent}
    (hK : K.card = 3)
    (hHull : ∀ P ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y), P ⊆ K)
    (hE : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i E)
    (T : Finset Good) (hT : TopPhysicalSubset v i (pureGoods x y \ E) 3 T)
    (s : Good) (hs : s ∈ (pureGoods x y \ E) \ T) :
    HeadBound v i (insert s E) (value v i E) := by
  classical
  have hEK : E ⊆ K := hHull E (mem_paidSupport.mpr ⟨i,hE⟩)
  have hdis : Disjoint E T := Finset.disjoint_left.mpr
    (fun g hgE hgT => (Finset.mem_sdiff.mp (hT.subset hgT)).2 hgE)
  have htOut : ∃ t, t ∈ T ∧ t ∉ K := by
    by_contra! hall
    have hcard := Finset.card_le_card (Finset.union_subset hEK hall)
    rw [Finset.card_union_of_disjoint hdis,hE.2.1,hT.card,hK] at hcard
    omega
  obtain ⟨t,htT,htK⟩ := htOut
  have htL : t ∈ pureGoods x y := (Finset.mem_sdiff.mp (hT.subset htT)).1
  have hsM := (Finset.mem_sdiff.mp hs).1
  have hsT := (Finset.mem_sdiff.mp hs).2
  have hsE : s ∉ E := (Finset.mem_sdiff.mp hsM).2
  have hsmall (a : Good) (ha : a ∈ E) : v i s ≤ v i a :=
    (hT.rank htT hsM hsT).trans
      (paid_hull_endpoint_dominates_outsider hHull hE ha htL htK).le
  apply head_insert_pair_le i hE.2.1 s hsE _ le_rfl
  obtain ⟨a,b,hab,hEq⟩ := Finset.card_eq_two.mp hE.2.1
  have ha : a ∈ E := by simp [hEq]
  have hb : b ∈ E := by simp [hEq]
  have hsa := hsmall a ha
  have hsb := hsmall b hb
  intro q hq
  rw [hEq] at hq ⊢
  simp only [value,Finset.sum_pair hab]
  rcases Finset.mem_insert.mp hq with rfl | hq
  · linarith
  · have he : q = b := Finset.mem_singleton.mp hq
    subst q
    linarith

/-- Entire one-empty-clan shared-edge three-mark-hull route, including
all three/four/five clean recuts and the fixed-pair dominance alternative.
No shared-reserve market is passed as an unfinished theorem parameter. -/
theorem shared_hull_complete_or_dominant
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    (hinter : ∀ P ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y),
      ∀ Q ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y), ∃ g, g ∈ P ∧ g ∈ Q)
    (hY : ∀ i : Agent, i = 2 ∨ i = 3 →
      ¬ ∃ P, NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i P)
    (K E : Finset Good) (hK : K.card = 3)
    (hHull : ∀ P ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y), P ⊆ K)
    (hE0 : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 0 E)
    (hE1 : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 1 E) :
    HasCompleteEFX v ∨
      ∃ a b : Good, a ∈ pureGoods x y ∧ b ∈ pureGoods x y ∧ a ≠ b ∧
        ∀ i, value v i ((Finset.univ : Finset Good) \ {x,y,a,b}) <
          max (v i a) (v i b) := by
  have h : SharedReserveContext v x y E := by
    refine ⟨hn,hxy,hp,?_,hinter,?_,?_⟩
    · intro i hi
      rcases hi with rfl | rfl
      · exact hE0
      · exact hE1
    · intro i hi P hP hc
      have hnat : twoClanAnchors x y i = y := by rcases hi with rfl | rfl <;> rfl
      simpa only [hnat] using unpaid_row_pure_pair_cap hn hxy i (hY i hi) P hP hc
    · intro i hi T hT s hs
      rcases hi with rfl | rfl
      · exact hull_three_top_padding hK hHull hE0 T hT s hs
      · exact hull_three_top_padding hK hHull hE1 T hT s hs
  exact h.complete_or_dominant

end Pro22TwoClans

