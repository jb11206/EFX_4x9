import Pro22TwoClans.DisjointStarFourCapAstra
import Pro22TwoClans.SharedStarLargeQuotes

/-! Actual top-triple prices for both disjoint native leaf markets of size
at least two. The thin-width and high-funding modules are the same
physical recuts used by the pinned shared-star proof. -/

namespace Pro22TwoClans
open EFXThirdMethod.Foundation EFXFourThird
namespace DisjointNativeStar
variable {v : Valuation} {x y r : Good}

theorem swap (h : DisjointNativeStar v x y r) :
    DisjointNativeStar (swapNativeVal v) x y r := by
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
  refine ⟨fun i g => h.nonnegative (e i) g,h.distinct,?_,h.hub_pure,?_,?_,?_,?_,?_⟩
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
  · have eq : starLeaves (swapNativeVal v) x y r 0 = starLeaves v x y r 1 := by
      ext a
      rw [mem_starLeaves,mem_starLeaves,paid]
      simp [e]
    exact eq.symm ▸ h.nonempty_one
  · have eq : starLeaves (swapNativeVal v) x y r 1 = starLeaves v x y r 0 := by
      ext a
      rw [mem_starLeaves,mem_starLeaves,paid]
      simp [e]
    exact eq.symm ▸ h.nonempty_zero
  · have eq (i : Agent) : starLeaves (swapNativeVal v) x y r i = starLeaves v x y r (e i) := by
      ext a
      rw [mem_starLeaves,mem_starLeaves,paid]
    rw [eq 0,eq 1]
    simpa [e] using h.disjoint.symm

theorem foreign_three (h : DisjointNativeStar v x y r)
    (h0 : 2 ≤ (starLeaves v x y r 0).card) (h1 : 2 ≤ (starLeaves v x y r 1).card)
    (hno : ¬ HasCompleteEFX v) :
    ∀ i : Agent, i = 2 ∨ i = 3 → ∀ T : Finset Good,
      T ⊆ starOutside x y r → T.card ≤ 3 → value v i T ≤ v i y := by
  intro i hi T hT hc
  by_cases hs : T.card ≤ 2
  · have hh := h.outside_pairs i T hT hs
    rcases hi with rfl | rfl <;> exact hh
  by_contra! hbad
  have hmiss : ∃ q ∈ starLeaves v x y r 0 ∪ starLeaves v x y r 1, q ∉ T := by
    by_contra! hall
    have hcard := Finset.card_le_card hall
    rw [Finset.card_union_of_disjoint h.disjoint] at hcard
    omega
  obtain ⟨q,hq,hqT⟩ := hmiss
  obtain ⟨j,hj,hpaid⟩ : ∃ j : Agent,
      (j = 0 ∨ j = 1) ∧ NativePaidPair v (twoClanAnchors x y) (pureGoods x y) j {r,q} := by
    rcases Finset.mem_union.mp hq with hq0 | hq1
    · exact ⟨0,Or.inl rfl,h.leaf_pair hq0⟩
    · exact ⟨1,Or.inr rfl,h.leaf_pair hq1⟩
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
  · have hjx : twoClanAnchors x y j = x := by rcases hj with rfl | rfl <;> rfl
    simpa only [hnat,hjx] using h.distinct.symm


theorem exterior_greatest_leaf (h : DisjointNativeStar v x y r)
    {T : Finset Good} (hmiss : 1 ≤ (starLeaves v x y r 1 \ T).card) :
    ∃ q, q ∈ starLeaves v x y r 1 ∧ q ∉ T ∧
      ∀ a ∈ starOutside x y r \ T, v 1 a ≤ v 1 q := by
  classical
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (by omega : 0 < (starLeaves v x y r 1 \ T).card)
  obtain ⟨ha,haT⟩ := Finset.mem_sdiff.mp ha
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
  rw [LargeSharedStar.pair_pool] at hu hw
  exact ⟨Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu).1).1,(Finset.mem_sdiff.mp hu).2⟩,
    Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1).1,(Finset.mem_sdiff.mp hw).2⟩⟩


theorem opposite_top_above_reserve (h : DisjointNativeStar v x y r)
    
    (hm0 : 2 ≤ (starLeaves v x y r 0).card) (hm1 : 2 ≤ (starLeaves v x y r 1).card)
    (hno : ¬ HasCompleteEFX v) {T S : Finset Good} {q : Good}
    (hT : TopPhysicalSubset v 0 (starOutside x y r) 3 T)
    (hS : TopPhysicalSubset v 1 (starOutside x y r) 3 S)
    (hpay : v 0 x ≤ value v 0 T)
    (hq : q ∈ starLeaves v x y r 1) (hqT : q ∉ T) :
    value v 1 ({r,q} : Finset Good) < value v 1 S := by
  classical
  have hq0 : q ∉ starLeaves v x y r 0 :=
    fun hh => Finset.disjoint_left.mp h.disjoint hh hq
  have hraw : value v 0 ({r,q} : Finset Good) ≤ value v 0 T :=
    (h.unpaid_leaf_strict 0 (h.leaves_subset 1 hq) hq0).le.trans hpay
  have hTM := LargeSharedStar.top_pool hT hqT
  have hpairs : PureCap v (twoClanAnchors x y)
      (pureGoods x y \ ({r,q} : Finset Good)) 2 := by
    intro i P hP hc
    apply h.outside_pairs i P ?_ hc
    intro a ha
    rw [LargeSharedStar.pair_pool] at hP
    exact (Finset.mem_sdiff.mp (hP ha)).1
  obtain ⟨u,w,s⟩ := exists_funded_triple_stock h.nonnegative h.distinct h.favorite
    hTM.subset hTM.card (mem_starLeaves.mp hq).2.2 hpay hpairs
  have hu := (stock_spare_outside s).1
  have hw := (stock_spare_outside s).2
  have h3wide (a : Good) (ha : a ∈ starOutside x y r \ T) :
      HeadBound v 3 (insert a T) (v 3 y) := by
    intro g hg
    apply h.foreign_three hm0 hm1 hno 3 (by simp) ((insert a T).erase g)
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


theorem opposite_top_raw_coverage (h : DisjointNativeStar v x y r)
    (hm0 : 2 ≤ (starLeaves v x y r 0).card) (hm1 : 2 ≤ (starLeaves v x y r 1).card)
    (hno : ¬ HasCompleteEFX v) {T S : Finset Good}
    (hT : TopPhysicalSubset v 0 (starOutside x y r) 3 T)
    (hS : TopPhysicalSubset v 1 (starOutside x y r) 3 S)
    (hpay : v 0 x ≤ value v 0 T) :
    v 1 x ≤ value v 1 S ∧
      ∀ a ∈ starOutside x y r \ S,
        value v 1 ({r,a} : Finset Good) ≤ value v 1 S := by
  have hmiss := (h.omitted_mate_leaf_budget hm0 hm1 h.disjoint hT).1
  obtain ⟨q,hq,hqT,hqmax⟩ := h.exterior_greatest_leaf hmiss
  have hlarge := h.opposite_top_above_reserve hm0 hm1 hno hT hS hpay hq hqT
  have hfund : v 1 x ≤ value v 1 S := (h.leaf_pair hq).2.2.trans hlarge.le
  refine ⟨hfund,?_⟩
  intro a ha
  have haV := (Finset.mem_sdiff.mp ha).1
  have haS := (Finset.mem_sdiff.mp ha).2
  have har := (Finset.mem_erase.mp haV).1
  have hqr := (mem_starLeaves.mp hq).2.1
  have hcmp : v 1 a ≤ v 1 q ∨ value v 1 ({r,a} : Finset Good) ≤ v 1 x := by
    by_cases haT : a ∈ T
    · by_cases haP : a ∈ starLeaves v x y r 1
      · have hSF : S ⊆ starLeaves v x y r 1 :=
          (h.top_market_comparable hS).resolve_left (fun hc => haS (hc haP))
        have hwitness : ∃ b ∈ T, b ∈ starLeaves v x y r 0 := by
          rcases h.top_market_comparable hT with hsub | hsub
          · obtain ⟨b,hb⟩ := h.nonempty_zero
            exact ⟨b,hsub hb,hb⟩
          · obtain ⟨b,hb⟩ := Finset.card_pos.mp (by rw [hT.card]; decide)
            exact ⟨b,hb,hsub hb⟩
        obtain ⟨b,hbT,hbP⟩ := hwitness
        have hbS : b ∉ S :=
          fun hh => Finset.disjoint_left.mp h.disjoint hbP (hSF hh)
        obtain ⟨c,hcS,hcT⟩ : ∃ c ∈ S, c ∉ T := by
          by_contra! hsub
          have he : S = T := Finset.eq_of_subset_of_card_le hsub (by rw [hT.card,hS.card])
          exact hbS (he.symm ▸ hbT)
        exact Or.inl ((hS.rank hcS haV haS).trans
          (hqmax c (Finset.mem_sdiff.mpr ⟨hS.subset hcS,hcT⟩)))
      · exact Or.inr (h.unpaid_leaf_strict 1 haV haP).le
    · exact Or.inl (hqmax a (Finset.mem_sdiff.mpr ⟨haV,haT⟩))
  rcases hcmp with hcmp | hlow
  · simp only [value,Finset.sum_pair har.symm]
    simp only [value,Finset.sum_pair hqr.symm] at hlarge
    linarith
  · exact hlow.trans hfund

/-- Failure of the exact high and thin inlets forces an actual head
in the width made with the cheaper of the two physical spares. -/
theorem failed_literal_thin_astra (h : DisjointNativeStar v x y r)
    (hm0 : 2 ≤ (starLeaves v x y r 0).card) (hm1 : 2 ≤ (starLeaves v x y r 1).card)
    (hno : ¬ HasCompleteEFX v)
    {T : Finset Good} {q u w : Good}
    (hT : TopPhysicalSubset v 0 (starOutside x y r) 3 T)
    (hq : q ∈ starLeaves v x y r 1)
    (s : FundedTripleStock v x y T {r,q} u w)
    (horder : v 0 w ≤ v 0 u) :
    ¬ HeadBound v 1 (insert w T) (value v 1 ({r,q} : Finset Good)) := by
  intro hh
  have hq0 : q ∉ starLeaves v x y r 0 :=
    fun hp => Finset.disjoint_left.mp h.disjoint hp hq
  have hraw : value v 0 ({r,q} : Finset Good) ≤ value v 0 T :=
    (h.unpaid_leaf_strict 0 (h.leaves_subset 1 hq) hq0).le.trans s.triple_funded
  have hwV := (stock_spare_outside s).2
  have hf : HeadBound v 3 (insert w T) (v 3 y) := by
    intro g hg
    apply h.foreign_three hm0 hm1 hno 3 (Or.inr rfl) ((insert w T).erase g)
    · intro a ha
      rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase ha) with rfl | ha
      · exact (Finset.mem_sdiff.mp hwV).1
      · exact hT.subset ha
    · rw [Finset.card_erase_of_mem hg,Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hwV).2,hT.card]
  apply hno
  by_cases hn : value v 0 T ≤ v 0 x + v 0 u
  · exact s.thin_complete hn
      (hT.wide_heads (Finset.mem_sdiff.mp hwV).1 (Finset.mem_sdiff.mp hwV).2) hh hf
  · have hmargin (a : Good) (ha : a ∈ ({u,w} : Finset Good)) :
        v 0 x + v 0 a ≤ value v 0 T := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact (lt_of_not_ge hn).le
      · linarith [lt_of_not_ge hn]
    apply s.high_funding_complete hraw hmargin
    intro a ha g hg
    have haPure : a ∈ pureGoods x y := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact s.left_pure
      · exact s.right_pure
    have haE : a ∉ ({r,q} : Finset Good) := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact s.left_free
      · exact s.right_free
    apply h.foreign_pairs 3 (Or.inr rfl) ((insert a ({r,q} : Finset Good)).erase g)
    · intro b hb
      rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hb) with rfl | hb
      · exact haPure
      · exact (h.leaf_pair hq).1 hb
    · rw [Finset.card_erase_of_mem hg,Finset.card_insert_of_notMem haE,s.pair_card]

end DisjointNativeStar
end Pro22TwoClans
