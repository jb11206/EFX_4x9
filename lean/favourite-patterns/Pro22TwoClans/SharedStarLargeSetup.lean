import Pro22TwoClans.SharedStarSmall

/-! Common-hub outside stock for the large shared-star route.
All cardinalities and heads refer to physical labels. UNCHECKED. -/

namespace Pro22TwoClans
open EFXThirdMethod.Foundation EFXFourThird

def starOutside (x y r : Good) : Finset Good := (pureGoods x y).erase r

structure LargeSharedStar (v : Valuation) (x y r : Good) : Prop where
  nonnegative : Nonnegative v
  distinct : x ≠ y
  favorite : ∀ i, Favorite v i (twoClanAnchors x y i)
  hub_pure : r ∈ pureGoods x y
  star : ∀ P ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y), r ∈ P
  foreign_pairs : ∀ i : Agent, i = 2 ∨ i = 3 →
    ∀ P : Finset Good, P ⊆ pureGoods x y → P.card ≤ 2 → value v i P ≤ v i y
  many : ∀ i : Agent, i = 0 ∨ i = 1 → 5 ≤ (starLeaves v x y r i).card

namespace LargeSharedStar
variable {v : Valuation} {x y r : Good}

theorem outside_card (h : LargeSharedStar v x y r) :
    (starOutside x y r).card = 6 := by
  rw [starOutside,Finset.card_erase_of_mem h.hub_pure,pureGoods_card h.distinct]

theorem intersect (h : LargeSharedStar v x y r) :
    ∀ P ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y),
    ∀ Q ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y), ∃ g, g ∈ P ∧ g ∈ Q :=
  fun P hP Q hQ => ⟨r,h.star P hP,h.star Q hQ⟩

theorem leaves_subset (h : LargeSharedStar v x y r) (i : Agent) :
    starLeaves v x y r i ⊆ starOutside x y r := by
  intro a ha
  obtain ⟨haL,har,_⟩ := mem_starLeaves.mp ha
  exact Finset.mem_erase.mpr ⟨har,haL⟩

theorem leaf_outside (h : LargeSharedStar v x y r)
    (i : Agent) (hi : i = 0 ∨ i = 1) (T : Finset Good) (hc : T.card ≤ 4) :
    ∃ q, q ∈ starLeaves v x y r i ∧ q ∉ T := by
  by_contra! hn
  have hh := Finset.card_le_card hn
  have hm := h.many i hi
  omega

theorem outside_pairs (h : LargeSharedStar v x y r) :
    PureCap v (twoClanAnchors x y) (starOutside x y r) 2 := by
  intro i P hP hc
  apply small_unpaid_pure_value h.nonnegative h.favorite i P
    (fun g hg => Finset.mem_of_mem_erase (hP hg)) hc
  intro hp
  have hrP := h.star P (mem_paidSupport.mpr ⟨i,hp⟩)
  exact (Finset.mem_erase.mp (hP hrP)).1 rfl

theorem pair_pool {q : Good} :
    pureGoods x y \ ({r,q} : Finset Good) = starOutside x y r \ {q} := by
  ext g
  simp only [starOutside,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,
    Finset.mem_erase]
  tauto

theorem top_pool {q : Good} {T : Finset Good}
    (hT : TopPhysicalSubset v 0 (starOutside x y r) 3 T) (hq : q ∉ T) :
    TopPhysicalSubset v 0 (pureGoods x y \ ({r,q} : Finset Good)) 3 T := by
  rw [pair_pool]
  refine ⟨?_,hT.card,?_⟩
  · intro a ha
    exact Finset.mem_sdiff.mpr ⟨hT.subset ha,by
      intro hh
      exact hq ((Finset.mem_singleton.mp hh) ▸ ha)⟩
  · intro U hU hc
    exact hT.greatest U (fun a ha => (Finset.mem_sdiff.mp (hU ha)).1) hc

theorem reserve (h : LargeSharedStar v x y r) {q : Good}
    (h0 : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 0 {r,q})
    (h1 : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 1 {r,q}) :
    SharedReserveCore v x y {r,q} := by
  refine ⟨h.nonnegative,h.distinct,h.favorite,?_,h.intersect,h.foreign_pairs⟩
  intro i hi
  rcases hi with rfl | rfl
  · exact h0
  · exact h1

theorem foreign_three (h : LargeSharedStar v x y r) (hno : ¬ HasCompleteEFX v) :
    ∀ i : Agent, i = 2 ∨ i = 3 → ∀ T : Finset Good,
      T ⊆ starOutside x y r → T.card ≤ 3 → value v i T ≤ v i y := by
  intro i hi T hT hc
  by_cases hs : T.card ≤ 2
  · have hh := h.outside_pairs i T hT hs
    rcases hi with rfl | rfl <;> exact hh
  by_contra! hbad
  obtain ⟨q,hq,hqT⟩ := h.leaf_outside 0 (by simp) T (by omega)
  obtain ⟨hqL,hqr,hpaid⟩ := mem_starLeaves.mp hq
  have hclean : T ⊆ pureGoods x y \ ({r,q} : Finset Good) := by
    intro a ha
    have hh := Finset.mem_erase.mp (hT ha)
    refine Finset.mem_sdiff.mpr ⟨hh.2,?_⟩
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro (he | he)
    · exact hh.1 he
    · exact hqT (he ▸ ha)
  have hnat : twoClanAnchors x y i = y := by rcases hi with rfl | rfl <;> rfl
  apply hno (opposite_paid_clean_triple_complete h.nonnegative h.distinct h.favorite
    (i := i) h.intersect ?_ hpaid ?_ hclean (by omega))
  · simpa only [hnat] using hbad.le
  · rw [hnat]
    change y ≠ x
    exact h.distinct.symm

theorem swap (h : LargeSharedStar v x y r) :
    LargeSharedStar (swapNativeVal v) x y r := by
  let e : Equiv.Perm Agent := Equiv.swap 0 1
  have hn (i : Agent) : twoClanAnchors x y (e i) = twoClanAnchors x y i := by
    fin_cases i <;> simp [e,twoClanAnchors,Equiv.swap_apply_def]
  have paid (i : Agent) (P : Finset Good) :
      NativePaidPair (swapNativeVal v) (twoClanAnchors x y) (pureGoods x y) i P ↔
      NativePaidPair v (twoClanAnchors x y) (pureGoods x y) (e i) P := by
    change (P ⊆ pureGoods x y ∧ P.card = 2 ∧
      v (e i) (twoClanAnchors x y i) ≤ value v (e i) P) ↔ _
    rw [← hn i]
    rfl
  refine ⟨fun i g => h.nonnegative (e i) g,h.distinct,?_,h.hub_pure,?_,?_,?_⟩
  · intro i g
    change v (e i) g ≤ v (e i) (twoClanAnchors x y i)
    rw [← hn i]
    exact h.favorite (e i) g
  · intro P hP
    obtain ⟨i,hi⟩ := mem_paidSupport.mp hP
    exact h.star P (mem_paidSupport.mpr ⟨e i,(paid i P).mp hi⟩)
  · intro i hi P hP hc
    rcases hi with rfl | rfl
    · simpa [swapNativeVal,value,Equiv.swap_apply_def] using h.foreign_pairs 2 (by simp) P hP hc
    · simpa [swapNativeVal,value,Equiv.swap_apply_def] using h.foreign_pairs 3 (by simp) P hP hc
  · intro i hi
    have he : e i = 0 ∨ e i = 1 := by rcases hi with rfl | rfl <;> simp [e]
    have hl : starLeaves (swapNativeVal v) x y r i = starLeaves v x y r (e i) := by
      ext a
      rw [mem_starLeaves,mem_starLeaves,paid]
    simpa only [hl] using h.many (e i) he

/-- A greatest outside triple consists of actual paid leaves whenever
five paid leaves are available. The strict comparison is between a paid
and an unpaid physical pair, so no price tie is removed. -/
theorem top_leaves (h : LargeSharedStar v x y r) (i : Agent)
    (hi : i = 0 ∨ i = 1) {T : Finset Good}
    (hT : TopPhysicalSubset v i (starOutside x y r) 3 T) :
    T ⊆ starLeaves v x y r i := by
  intro a ha
  have haV := hT.subset ha
  have haL := Finset.mem_of_mem_erase haV
  have har := (Finset.mem_erase.mp haV).1
  by_contra hn
  obtain ⟨q,hq,hqT⟩ := h.leaf_outside i hi T (by rw [hT.card]; decide)
  obtain ⟨hqL,hqr,hqpaid⟩ := mem_starLeaves.mp hq
  have hnotpaid : ¬ NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i {r,a} :=
    fun hp => hn (mem_starLeaves.mpr ⟨haL,har,hp⟩)
  have hlt : value v i ({r,a} : Finset Good) < v i (twoClanAnchors x y i) := by
    by_contra! hge
    apply hnotpaid
    refine ⟨?_,by simp [har.symm],hge⟩
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hg
    · exact h.hub_pure
    · exact (Finset.mem_singleton.mp hg).symm ▸ haL
  have hrank := hT.rank ha (h.leaves_subset i hq) hqT
  have hprice := hqpaid.2.2
  simp only [value,Finset.sum_pair har.symm] at hlt
  simp only [value,Finset.sum_pair hqr.symm] at hprice
  linarith

end LargeSharedStar
end Pro22TwoClans
