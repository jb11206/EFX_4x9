import Pro22TwoClans.SharedStarLargeSetup

/-! Large shared-star outside triples: weak shared inlets, the actual
thin-width test, and the two-way raw-hub coverage. UNCHECKED. -/

namespace Pro22TwoClans
open EFXThirdMethod.Foundation EFXFourThird
namespace LargeSharedStar
variable {v : Valuation} {x y r : Good}

/-- A global top triple below an exterior mate-paid hub pair immediately
enters the proved weak shared reserve selector. -/
theorem weak_shared_top (h : LargeSharedStar v x y r)
    (hno : ¬ HasCompleteEFX v) {T : Finset Good} {q : Good}
    (hT : TopPhysicalSubset v 0 (starOutside x y r) 3 T)
    (hpay : v 0 x ≤ value v 0 T)
    (hq : q ∈ starLeaves v x y r 1) (hqT : q ∉ T)
    (hraw : value v 0 T ≤ value v 0 ({r,q} : Finset Good)) :
    HasCompleteEFX v := by
  obtain ⟨hqL,hqr,hqpaid⟩ := mem_starLeaves.mp hq
  have hqpaid0 : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 0 {r,q} :=
    ⟨hqpaid.1,hqpaid.2.1,hpay.trans hraw⟩
  have hc := h.reserve hqpaid0 hqpaid
  have hTM := top_pool hT hqT
  obtain ⟨S,hS⟩ := exists_top_physical_subset v 1
    (pureGoods x y \ ({r,q} : Finset Good)) 3 (by rw [hc.pool_card]; decide)
  by_cases hSlarge : value v 1 ({r,q} : Finset Good) < value v 1 S
  · have hno' : ¬ HasCompleteEFX (swapNativeVal v) :=
      fun hh => hno (unpermute_rows_complete_efx (Equiv.swap (0 : Agent) 1) hh)
    have hS' : TopPhysicalSubset (swapNativeVal v) 0
        (pureGoods x y \ ({r,q} : Finset Good)) 3 S := by
      refine ⟨hS.subset,hS.card,?_⟩
      intro U hU hu
      simpa [swapNativeVal,value] using hS.greatest U hU hu
    apply unpermute_rows_complete_efx (Equiv.swap (0 : Agent) 1)
    apply hc.swap.large_top_with_capped_mate hno' hS'
    · simpa [swapNativeVal,value] using hSlarge.le
    · intro U hU hu
      have hh := (hTM.greatest U hU hu).trans hraw
      simpa [swapNativeVal,value] using hh
  · apply hc.funded_top_complete hno hTM hpay
    · intro _ U hU hu
      exact (hS.greatest U hU hu).trans (le_of_not_gt hSlarge)
    · intro hh
      exact False.elim ((not_lt_of_ge hraw) hh)

theorem exterior_greatest_leaf (h : LargeSharedStar v x y r)
    {T : Finset Good} (hTc : T.card = 3) :
    ∃ q, q ∈ starLeaves v x y r 1 ∧ q ∉ T ∧
      ∀ a ∈ starOutside x y r \ T, v 1 a ≤ v 1 q := by
  classical
  obtain ⟨a,ha,haT⟩ := h.leaf_outside 1 (by simp) T (by omega)
  have haR : a ∈ starOutside x y r \ T :=
    Finset.mem_sdiff.mpr ⟨h.leaves_subset 1 ha,haT⟩
  obtain ⟨q,hq,hmax⟩ := Finset.exists_max_image (starOutside x y r \ T) (v 1) ⟨a,haR⟩
  have hqV := (Finset.mem_sdiff.mp hq).1
  have hqr := (Finset.mem_erase.mp hqV).1
  have hqL := Finset.mem_of_mem_erase hqV
  obtain ⟨haL,har,hapaid⟩ := mem_starLeaves.mp ha
  have hqa := hmax a haR
  have hpay : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 1 {r,q} := by
    refine ⟨?_,by simp [hqr.symm],?_⟩
    · intro g hg
      rcases Finset.mem_insert.mp hg with rfl | hg
      · exact h.hub_pure
      · exact (Finset.mem_singleton.mp hg).symm ▸ hqL
    · have hp := hapaid.2.2
      simp only [value,Finset.sum_pair har.symm] at hp
      simp only [value,Finset.sum_pair hqr.symm]
      linarith
  exact ⟨q,mem_starLeaves.mpr ⟨hqL,hqr,hpay⟩,(Finset.mem_sdiff.mp hq).2,hmax⟩

theorem stock_spare_outside {T : Finset Good} {q u w : Good}
    (s : FundedTripleStock v x y T {r,q} u w) :
    u ∈ starOutside x y r \ T ∧ w ∈ starOutside x y r \ T := by
  have hu := (SharedReserveCore.spare_in_pool s).1
  have hw := (SharedReserveCore.spare_in_pool s).2
  rw [pair_pool] at hu hw
  exact ⟨Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu).1).1,(Finset.mem_sdiff.mp hu).2⟩,
    Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1).1,(Finset.mem_sdiff.mp hw).2⟩⟩

/-- Failure of the actual high-funding and thin-width markets forces the
opposite global top triple above the physical reserved pair. -/
theorem opposite_top_above_reserve (h : LargeSharedStar v x y r)
    (hno : ¬ HasCompleteEFX v) {T S : Finset Good} {q : Good}
    (hT : TopPhysicalSubset v 0 (starOutside x y r) 3 T)
    (hS : TopPhysicalSubset v 1 (starOutside x y r) 3 S)
    (hpay : v 0 x ≤ value v 0 T)
    (hq : q ∈ starLeaves v x y r 1) (hqT : q ∉ T) :
    value v 1 ({r,q} : Finset Good) < value v 1 S := by
  classical
  have hraw : value v 0 ({r,q} : Finset Good) ≤ value v 0 T := by
    by_contra! hh
    exact hno (h.weak_shared_top hno hT hpay hq hqT hh.le)
  have hTM := top_pool hT hqT
  have hpairs : PureCap v (twoClanAnchors x y)
      (pureGoods x y \ ({r,q} : Finset Good)) 2 := by
    intro i P hP hc
    apply h.outside_pairs i P ?_ hc
    intro a ha
    rw [pair_pool] at hP
    exact (Finset.mem_sdiff.mp (hP ha)).1
  obtain ⟨u,w,s⟩ := exists_funded_triple_stock h.nonnegative h.distinct h.favorite
    hTM.subset hTM.card (mem_starLeaves.mp hq).2.2 hpay hpairs
  have hu := (stock_spare_outside s).1
  have hw := (stock_spare_outside s).2
  have h3wide (a : Good) (ha : a ∈ starOutside x y r \ T) :
      HeadBound v 3 (insert a T) (v 3 y) := by
    intro g hg
    apply h.foreign_three hno 3 (by simp) ((insert a T).erase g)
    · intro b hb
      rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hb) with rfl | hb
      · exact (Finset.mem_sdiff.mp ha).1
      · exact hT.subset hb
    · rw [Finset.card_erase_of_mem hg,
        Finset.card_insert_of_notMem (Finset.mem_sdiff.mp ha).2,hT.card]
  have h3pad (a : Good) (ha : a ∈ ({u,w} : Finset Good)) :
      HeadBound v 3 (insert a ({r,q} : Finset Good)) (v 3 y) := by
    have haL : a ∈ pureGoods x y := by
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact s.left_pure
      · exact (Finset.mem_singleton.mp ha).symm ▸ s.right_pure
    have haE : a ∉ ({r,q} : Finset Good) := by
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact s.left_free
      · exact (Finset.mem_singleton.mp ha).symm ▸ s.right_free
    intro g hg
    apply h.foreign_pairs 3 (by simp) ((insert a ({r,q} : Finset Good)).erase g)
    · intro b hb
      rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hb) with rfl | hb
      · exact haL
      · exact (mem_starLeaves.mp hq).2.2.1 hb
    · rw [Finset.card_erase_of_mem hg,Finset.card_insert_of_notMem haE,s.pair_card]
  by_contra! hlow
  have h1wide (a : Good) (ha : a ∈ starOutside x y r \ T) :
      HeadBound v 1 (insert a T) (value v 1 ({r,q} : Finset Good)) := by
    intro g hg
    apply (hS.greatest ((insert a T).erase g) ?_ ?_).trans hlow
    · intro b hb
      rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hb) with rfl | hb
      · exact (Finset.mem_sdiff.mp ha).1
      · exact hT.subset hb
    · rw [Finset.card_erase_of_mem hg,
        Finset.card_insert_of_notMem (Finset.mem_sdiff.mp ha).2,hT.card]
  apply hno
  by_cases hup : v 0 x + v 0 u ≤ value v 0 T
  · by_cases hwp : v 0 x + v 0 w ≤ value v 0 T
    · apply s.high_funding_complete hraw ?_ h3pad
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hup
      · exact (Finset.mem_singleton.mp ha).symm ▸ hwp
    · exact s.swapPads.thin_complete (lt_of_not_ge hwp).le
        (hT.wide_heads (Finset.mem_sdiff.mp hu).1 (Finset.mem_sdiff.mp hu).2)
        (h1wide u hu) (h3wide u hu)
  · exact s.thin_complete (lt_of_not_ge hup).le
      (hT.wide_heads (Finset.mem_sdiff.mp hw).1 (Finset.mem_sdiff.mp hw).2)
      (h1wide w hw) (h3wide w hw)

/-- All actual exterior hub pairs are bought by the opposite global
top triple. The overlap side uses the weak shared inlet, not a new cap. -/
theorem opposite_top_raw_coverage (h : LargeSharedStar v x y r)
    (hno : ¬ HasCompleteEFX v) {T S : Finset Good}
    (hT : TopPhysicalSubset v 0 (starOutside x y r) 3 T)
    (hS : TopPhysicalSubset v 1 (starOutside x y r) 3 S)
    (hpay : v 0 x ≤ value v 0 T) :
    v 1 x ≤ value v 1 S ∧
      ∀ a ∈ starOutside x y r \ S,
        value v 1 ({r,a} : Finset Good) ≤ value v 1 S := by
  obtain ⟨q,hq,hqT,hqmax⟩ := h.exterior_greatest_leaf hT.card
  have hlarge := h.opposite_top_above_reserve hno hT hS hpay hq hqT
  have hfund : v 1 x ≤ value v 1 S :=
    (mem_starLeaves.mp hq).2.2.2.2.trans hlarge.le
  refine ⟨hfund,?_⟩
  intro a ha
  have haV := (Finset.mem_sdiff.mp ha).1
  have har := (Finset.mem_erase.mp haV).1
  have hqr := (mem_starLeaves.mp hq).2.1
  by_cases haT : a ∈ T
  · have haPaid := h.top_leaves 0 (by simp) hT haT
    have hno' : ¬ HasCompleteEFX (swapNativeVal v) :=
      fun hh => hno (unpermute_rows_complete_efx (Equiv.swap (0 : Agent) 1) hh)
    have hS' : TopPhysicalSubset (swapNativeVal v) 0 (starOutside x y r) 3 S := by
      refine ⟨hS.subset,hS.card,?_⟩
      intro U hU hc
      simpa [swapNativeVal,value] using hS.greatest U hU hc
    have haPaid' : a ∈ starLeaves (swapNativeVal v) x y r 1 := by
      rw [mem_starLeaves] at haPaid ⊢
      simpa [swapNativeVal,value,twoClanAnchors,NativePaidPair,Equiv.swap_apply_def] using haPaid
    by_contra! hbad
    apply hno'
    apply h.swap.weak_shared_top hno' hS'
    · simpa [swapNativeVal,value] using hfund
    · exact haPaid'
    · exact (Finset.mem_sdiff.mp ha).2
    · simpa [swapNativeVal,value] using hbad.le
  · have horder := hqmax a (Finset.mem_sdiff.mpr ⟨haV,haT⟩)
    simp only [value,Finset.sum_pair har.symm]
    simp only [value,Finset.sum_pair hqr.symm] at hlarge
    linarith

end LargeSharedStar
end Pro22TwoClans
