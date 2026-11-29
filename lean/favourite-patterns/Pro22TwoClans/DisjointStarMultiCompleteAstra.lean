import Pro22TwoClans.DisjointStarCrossGeometryAstra

/-! Full mathematical completion of the two nonempty disjoint native
markets when both have at least two physical leaves. This source still
requires the pinned Lean replay. -/

namespace Pro22TwoClans
open EFXThirdMethod.Foundation EFXFourThird
namespace DisjointNativeStar
variable {v : Valuation} {x y r : Good}

theorem named_funded_stock_astra
    (h : DisjointNativeStar v x y r)
    {T : Finset Good} {q z w : Good}
    (hT : TopPhysicalSubset v 0 (starOutside x y r) 3 T)
    (hpay : v 0 x ≤ value v 0 T)
    (hq : q ∈ starLeaves v x y r 1) (hqT : q ∉ T)
    (hz : z ∈ starOutside x y r) (hw : w ∈ starOutside x y r)
    (hzT : z ∉ T) (hwT : w ∉ T) (hzq : z ≠ q) (hwq : w ≠ q)
    (hzw : z ≠ w) :
    FundedTripleStock v x y T {r,q} z w := by
  classical
  have hTM := LargeSharedStar.top_pool hT hqT
  have hpairs : PureCap v (twoClanAnchors x y)
      (pureGoods x y \ ({r,q} : Finset Good)) 2 := by
    intro i P hP hc
    rw [LargeSharedStar.pair_pool] at hP
    exact h.outside_pairs i P (hP.trans Finset.sdiff_subset) hc
  obtain ⟨u,t,s⟩ := exists_funded_triple_stock h.nonnegative h.distinct h.favorite
    hTM.subset hTM.card (h.leaf_pair hq) hpay hpairs
  have hE : ({z,w} : Finset Good) ⊆ (pureGoods x y \ ({r,q} : Finset Good)) \ T := by
    rw [LargeSharedStar.pair_pool]
    intro g hg
    simp only [Finset.mem_insert,Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hz,by simp [hzq]⟩,hzT⟩
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hw,by simp [hwq]⟩,hwT⟩
  rw [SharedReserveCore.pool_omission_pair s] at hE
  have heq : ({z,w} : Finset Good) = {u,t} :=
    Finset.eq_of_subset_of_card_le hE (by simp [hzw,s.pads_ne])
  have hz' : z ∈ ({u,t} : Finset Good) := hE (by simp)
  have hw' : w ∈ ({u,t} : Finset Good) := hE (by simp)
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz' hw'
  rcases hz' with hz' | hz'
  · have hw' := hw'.resolve_left (fun he => hzw (hz'.trans he.symm))
    simpa only [hz',hw'] using s
  · have hw' := hw'.resolve_right (fun he => hzw (hz'.trans he.symm))
    simpa only [hz',hw'] using s.swapPads

private theorem crossed_both_top_complete
    (h : DisjointNativeStar v x y r)
    (hm0 : (starLeaves v x y r 0).card = 2) (hm1 : (starLeaves v x y r 1).card = 2)
    (hno : ¬ HasCompleteEFX v) {T S : Finset Good}
    (hT : TopPhysicalSubset v 0 (starOutside x y r) 3 T)
    (hS : TopPhysicalSubset v 1 (starOutside x y r) 3 S)
    (hpay : v 0 x ≤ value v 0 T) (hpayS : v 1 x ≤ value v 1 S)
    (hTs : ¬ 2 ≤ (starLeaves v x y r 1 \ T).card)
    (hSs : ¬ 2 ≤ (starLeaves v x y r 0 \ S).card) :
    HasCompleteEFX v := by
  obtain ⟨a,b,p,q,z,w,g⟩ := h.crossed_leaf_geometry_astra hm0 hm1 hT hS hTs hSs
  rw [g.topZero] at hT hpay
  rw [g.topOne] at hS hpayS
  let F : Good → Good := ![x,y,r,a,b,p,q,z,w]
  have ne (i j : Good) (hh : i ≠ j) : F i ≠ F j := fun he => hh (g.labels he)
  have hp : p ∈ starLeaves v x y r 0 := by rw [g.leafZero]; simp
  have hq : q ∈ starLeaves v x y r 1 := by rw [g.leafOne]; simp
  have hzq : z ≠ q := ne 7 6 (by decide)
  have hwq : w ≠ q := ne 8 6 (by decide)
  have hzp : z ≠ p := ne 7 5 (by decide)
  have hwp : w ≠ p := ne 8 5 (by decide)
  have hzw : z ≠ w := ne 7 8 (by decide)
  have hqa : q ≠ a := ne 6 3 (by decide)
  have hqb : q ≠ b := ne 6 4 (by decide)
  have hqp : q ≠ p := ne 6 5 (by decide)
  have hza : z ≠ a := ne 7 3 (by decide)
  have hzb : z ≠ b := ne 7 4 (by decide)
  have hwa : w ≠ a := ne 8 3 (by decide)
  have hwb : w ≠ b := ne 8 4 (by decide)
  have hpa : p ≠ a := ne 5 3 (by decide)
  have hpb : p ≠ b := ne 5 4 (by decide)
  have hpq : p ≠ q := ne 5 6 (by decide)
  have hs0 : FundedTripleStock v x y ({a,b,p} : Finset Good) {r,q} z w :=
    h.named_funded_stock_astra hT hpay hq
      (by simp [hqa,hqb,hqp])
      g.spareZ g.spareW
      (by simp [hza,hzb,hzp])
      (by simp [hwa,hwb,hwp])
      hzq hwq hzw
  have hS' : TopPhysicalSubset (swapNativeVal v) 0 (starOutside x y r) 3
      ({a,b,q} : Finset Good) := by
    refine ⟨hS.subset,hS.card,?_⟩
    intro U hU hc
    simpa [swapNativeVal,value,Equiv.swap_apply_def] using hS.greatest U hU hc
  have hpayS' : swapNativeVal v 0 x ≤ value (swapNativeVal v) 0 ({a,b,q} : Finset Good) := by
    simpa [swapNativeVal,value,Equiv.swap_apply_def] using hpayS
  have hp' : p ∈ starLeaves (swapNativeVal v) x y r 1 := by
    rw [star_leaves_swap_one]
    exact hp
  have hs1 : FundedTripleStock (swapNativeVal v) x y ({a,b,q} : Finset Good) {r,p} z w :=
    h.swap.named_funded_stock_astra hS' hpayS' hp'
      (by simp [hpa,hpb,hpq])
      g.spareZ g.spareW
      (by simp [hza,hzb,hzq])
      (by simp [hwa,hwb,hwq])
      hzp hwp hzw
  have hno' : ¬ HasCompleteEFX (swapNativeVal v) :=
    fun hh => hno (unpermute_rows_complete_efx (Equiv.swap (0 : Agent) 1) hh)
  have hm0' : 2 ≤ (starLeaves (swapNativeVal v) x y r 0).card := by
    rw [star_leaves_swap_zero]
    exact hm1.ge
  have hm1' : 2 ≤ (starLeaves (swapNativeVal v) x y r 1).card := by
    rw [star_leaves_swap_one]
    exact hm0.ge
  have reorder (u : Good) :
      insert u ({a,b,p} : Finset Good) = ({a,b,p,u} : Finset Good) := by
    ext k
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto
  have reorder' (u : Good) :
      insert u ({a,b,q} : Finset Good) = ({a,b,q,u} : Finset Good) := by
    ext k
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto
  have hf0 : ¬ HeadBound v 1 ({a,b,p,w} : Finset Good) (value v 1 ({r,q} : Finset Good)) := by
    rw [← reorder w]
    exact h.failed_literal_thin_astra hm0.ge hm1.ge hno hT hq hs0 g.cheapZero
  have hf1Z (hc : v 1 z ≤ v 1 w) :
      ¬ HeadBound v 0 ({a,b,q,z} : Finset Good) (value v 0 ({r,p} : Finset Good)) := by
    rw [← reorder' z]
    have hh := h.swap.failed_literal_thin_astra hm0' hm1' hno' hS' hp' hs1.swapPads
      (by simpa [swapNativeVal,Equiv.swap_apply_def] using hc)
    simpa [HeadBound,swapNativeVal,value,Equiv.swap_apply_def] using hh
  have hf1W (hc : v 1 w ≤ v 1 z) :
      ¬ HeadBound v 0 ({a,b,q,w} : Finset Good) (value v 0 ({r,p} : Finset Good)) := by
    rw [← reorder' w]
    have hh := h.swap.failed_literal_thin_astra hm0' hm1' hno' hS' hp' hs1
      (by simpa [swapNativeVal,Equiv.swap_apply_def] using hc)
    simpa [HeadBound,swapNativeVal,value,Equiv.swap_apply_def] using hh
  exact h.complete_repaired_crossed_literals_astra g.labels hp hq
    g.spareZ g.spareW g.outsideZ0 g.outsideW0 g.outsideZ1 g.outsideW1
    hT hS hpay hpayS hf0 hf1Z hf1W

theorem native_top_finish_multi_astra
    (h : DisjointNativeStar v x y r)
    (hm0 : 2 ≤ (starLeaves v x y r 0).card) (hm1 : 2 ≤ (starLeaves v x y r 1).card)
    (hno : ¬ HasCompleteEFX v)
    {T : Finset Good} (hT : TopPhysicalSubset v 0 (starOutside x y r) 3 T)
    (hpay : v 0 x ≤ value v 0 T) :
    HasCompleteEFX v := by
  by_cases hTwo : 2 ≤ (starLeaves v x y r 1 \ T).card
  · exact h.native_top_finish_two_mate_omissions hm0 hm1 hno hT hpay hTwo
  obtain ⟨S,hS⟩ := exists_top_physical_subset v 1 (starOutside x y r) 3
    (by rw [h.outside_card]; decide)
  have hSfund := (h.opposite_top_raw_coverage hm0 hm1 hno hT hS hpay).1
  have hno' : ¬ HasCompleteEFX (swapNativeVal v) :=
    fun hh => hno (unpermute_rows_complete_efx (Equiv.swap (0 : Agent) 1) hh)
  by_cases hOther : 2 ≤ (starLeaves v x y r 0 \ S).card
  · have hS' : TopPhysicalSubset (swapNativeVal v) 0 (starOutside x y r) 3 S := by
      refine ⟨hS.subset,hS.card,?_⟩
      intro U hU hc
      simpa [swapNativeVal,value,Equiv.swap_apply_def] using hS.greatest U hU hc
    apply unpermute_rows_complete_efx (Equiv.swap (0 : Agent) 1)
    apply h.swap.native_top_finish_two_mate_omissions
      (by simpa only [star_leaves_swap_zero] using hm1)
      (by simpa only [star_leaves_swap_one] using hm0) hno' hS'
    · simpa [swapNativeVal,value,Equiv.swap_apply_def] using hSfund
    · simpa only [star_leaves_swap_one] using hOther
  have hsmall : ¬ (3 ≤ (starLeaves v x y r 0).card ∨ 3 ≤ (starLeaves v x y r 1).card) :=
    fun hbig => hTwo ((h.omitted_mate_leaf_budget hm0 hm1 h.disjoint hT).2 hbig)
  exact h.crossed_both_top_complete (by omega) (by omega) hno hT hS hpay hSfund hTwo hOther

theorem outside_three_multi_astra (h : DisjointNativeStar v x y r)
    (hm0 : 2 ≤ (starLeaves v x y r 0).card) (hm1 : 2 ≤ (starLeaves v x y r 1).card)
    (hno : ¬ HasCompleteEFX v) :
    PureCap v (twoClanAnchors x y) (starOutside x y r) 3 := by
  intro i T hT hc
  by_cases hsmall : T.card ≤ 2
  · exact h.outside_pairs i T hT hsmall
  have hTc : T.card = 3 := by omega
  by_cases hi : i = 0 ∨ i = 1
  · rcases hi with rfl | rfl
    · by_contra! hbad
      obtain ⟨U,hU⟩ := exists_top_physical_subset v 0 (starOutside x y r) 3
        (by rw [h.outside_card]; decide)
      exact hno (h.native_top_finish_multi_astra hm0 hm1 hno hU
        (hbad.le.trans (hU.greatest T hT hTc)))
    · by_contra! hbad
      have hno' : ¬ HasCompleteEFX (swapNativeVal v) :=
        fun hh => hno (unpermute_rows_complete_efx (Equiv.swap (0 : Agent) 1) hh)
      obtain ⟨U,hU⟩ := exists_top_physical_subset (swapNativeVal v) 0 (starOutside x y r) 3
        (by rw [h.outside_card]; decide)
      apply hno'
      apply h.swap.native_top_finish_multi_astra
        (by simpa only [star_leaves_swap_zero] using hm1)
        (by simpa only [star_leaves_swap_one] using hm0)
        hno' hU
      apply le_trans ?_ (hU.greatest T hT hTc)
      simpa [swapNativeVal,value,Equiv.swap_apply_def] using hbad.le
  · have hiy : i = 2 ∨ i = 3 := by fin_cases i <;> simp_all
    have hnative : twoClanAnchors x y i = y := by rcases hiy with rfl | rfl <;> rfl
    simpa only [hnative] using h.foreign_three hm0 hm1 hno i hiy T hT hc

/-- Exact named multi-leaf theorem, with no completion callback. -/
theorem complete_or_dominant_multi_astra
    (h : DisjointNativeStar v x y r)
    (hm0 : 2 ≤ (starLeaves v x y r 0).card) (hm1 : 2 ≤ (starLeaves v x y r 1).card) :
    HasCompleteEFX v ∨
      ∃ a b : Good, a ∈ pureGoods x y ∧ b ∈ pureGoods x y ∧ a ≠ b ∧
        ∀ i, value v i ((Finset.univ : Finset Good) \ {x,y,a,b}) <
          max (v i a) (v i b) :=
  h.complete_or_dominant_after_outside_three (fun hn => h.outside_three_multi_astra hm0 hm1 hn)

end DisjointNativeStar
end Pro22TwoClans
