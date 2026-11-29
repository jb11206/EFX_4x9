import Pro22TwoClans.DisjointStarCutterAstra

/-! Complete large multi-leaf branch after the true native outside-three
normalization, requiring both markets of size at least two and at least one
of size at least three. No crossed-two-by-two completion is imported. -/

namespace Pro22TwoClans
open EFXThirdMethod.Foundation EFXFourThird
namespace DisjointNativeStar
variable {v : Valuation} {x y r : Good}

theorem star_leaves_swap_zero (v : Valuation) (x y r : Good) :
    starLeaves (swapNativeVal v) x y r 0 = starLeaves v x y r 1 := by
  ext g
  simp [mem_starLeaves,NativePaidPair,swapNativeVal,value,twoClanAnchors]

theorem star_leaves_swap_one (v : Valuation) (x y r : Good) :
    starLeaves (swapNativeVal v) x y r 1 = starLeaves v x y r 0 := by
  ext g
  simp [mem_starLeaves,NativePaidPair,swapNativeVal,value,twoClanAnchors]

theorem native_top_finish_two_mate_omissions
    (h : DisjointNativeStar v x y r)
    (hm0 : 2 ≤ (starLeaves v x y r 0).card) (hm1 : 2 ≤ (starLeaves v x y r 1).card)
    (hno : ¬ HasCompleteEFX v) {T : Finset Good}
    (hT : TopPhysicalSubset v 0 (starOutside x y r) 3 T)
    (hpay : v 0 x ≤ value v 0 T)
    (hTwo : 2 ≤ (starLeaves v x y r 1 \ T).card) :
    HasCompleteEFX v := by
  obtain ⟨S,hS⟩ := exists_top_physical_subset v 1 (starOutside x y r) 3
    (by rw [h.outside_card]; decide)
  have hSfund := (h.opposite_top_raw_coverage hm0 hm1 hno hT hS hpay).1
  have hno' : ¬ HasCompleteEFX (swapNativeVal v) :=
    fun hh => hno (unpermute_rows_complete_efx (Equiv.swap (0 : Agent) 1) hh)
  have hS' : TopPhysicalSubset (swapNativeVal v) 0 (starOutside x y r) 3 S := by
    refine ⟨hS.subset,hS.card,?_⟩
    intro U hU hc
    simpa [swapNativeVal,value] using hS.greatest U hU hc
  have hT' : TopPhysicalSubset (swapNativeVal v) 1 (starOutside x y r) 3 T := by
    refine ⟨hT.subset,hT.card,?_⟩
    intro U hU hc
    simpa [swapNativeVal,value] using hT.greatest U hU hc
  have hpay' : swapNativeVal v 0 x ≤ value (swapNativeVal v) 0 S := by
    simpa [swapNativeVal,value] using hSfund
  have hm0' : 2 ≤ (starLeaves (swapNativeVal v) x y r 0).card := by
    rw [star_leaves_swap_zero]
    exact hm1
  have hm1' : 2 ≤ (starLeaves (swapNativeVal v) x y r 1).card := by
    rw [star_leaves_swap_one]
    exact hm0
  have hcoverage := (h.swap.opposite_top_raw_coverage hm0' hm1' hno' hS' hT' hpay').2
  apply h.ordinary_cutter hT.subset hT.card hpay hTwo
  intro a ha
  simpa [swapNativeVal,value] using hcoverage a ha

theorem outside_three_large_astra (h : DisjointNativeStar v x y r)
    (hm0 : 2 ≤ (starLeaves v x y r 0).card) (hm1 : 2 ≤ (starLeaves v x y r 1).card)
    (hmbig : 3 ≤ (starLeaves v x y r 0).card ∨ 3 ≤ (starLeaves v x y r 1).card)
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
      exact hno (h.native_top_finish_two_mate_omissions hm0 hm1 hno hU
        (hbad.le.trans (hU.greatest T hT hTc))
        ((h.omitted_mate_leaf_budget hm0 hm1 h.disjoint hU).2 hmbig))
    · by_contra! hbad
      have hno' : ¬ HasCompleteEFX (swapNativeVal v) :=
        fun hh => hno (unpermute_rows_complete_efx (Equiv.swap (0 : Agent) 1) hh)
      obtain ⟨U,hU⟩ := exists_top_physical_subset (swapNativeVal v) 0
        (starOutside x y r) 3 (by rw [h.outside_card]; decide)
      have hm0' : 2 ≤ (starLeaves (swapNativeVal v) x y r 0).card := by
        rw [star_leaves_swap_zero]
        exact hm1
      have hm1' : 2 ≤ (starLeaves (swapNativeVal v) x y r 1).card := by
        rw [star_leaves_swap_one]
        exact hm0
      have hmb' : 3 ≤ (starLeaves (swapNativeVal v) x y r 0).card ∨
          3 ≤ (starLeaves (swapNativeVal v) x y r 1).card := by
        rw [star_leaves_swap_zero,star_leaves_swap_one,or_comm]
        exact hmbig
      apply hno'
      apply h.swap.native_top_finish_two_mate_omissions hm0' hm1' hno' hU ?_
        ((h.swap.omitted_mate_leaf_budget hm0' hm1' h.swap.disjoint hU).2 hmb')
      apply le_trans ?_ (hU.greatest T hT hTc)
      simpa [swapNativeVal,value] using hbad.le
  · have hiy : i = 2 ∨ i = 3 := by fin_cases i <;> simp_all
    have hnative : twoClanAnchors x y i = y := by rcases hiy with rfl | rfl <;> rfl
    simpa only [hnative] using h.foreign_three hm0 hm1 hno i hiy T hT hc

theorem complete_or_dominant_with_a_large_market_astra
    (h : DisjointNativeStar v x y r)
    (hm0 : 2 ≤ (starLeaves v x y r 0).card)
    (hm1 : 2 ≤ (starLeaves v x y r 1).card)
    (hmbig : 3 ≤ (starLeaves v x y r 0).card ∨ 3 ≤ (starLeaves v x y r 1).card) :
    HasCompleteEFX v ∨
      ∃ a b : Good, a ∈ pureGoods x y ∧ b ∈ pureGoods x y ∧ a ≠ b ∧
        ∀ i, value v i ((Finset.univ : Finset Good) \ {x,y,a,b}) <
          max (v i a) (v i b) :=
  h.complete_or_dominant_after_outside_three
    (fun hno => h.outside_three_large_astra hm0 hm1 hmbig hno)

end DisjointNativeStar
end Pro22TwoClans
