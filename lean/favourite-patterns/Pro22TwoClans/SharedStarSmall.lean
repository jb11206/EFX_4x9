import Pro22TwoClans.SharedReserveSigns
import Pro22TwoClans.Triangle21Prices

/-! Shared-leaf stars when one native market has at most four physical
paid leaves. This is the complete generalized short selector from the
pinned shared-star proof, with the raw-sign choice made explicitly.
                                      -/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

noncomputable def starLeaves (v : Valuation) (x y r : Good) (i : Agent) : Finset Good := by
  classical
  exact (pureGoods x y).filter (fun a => a ≠ r ∧
    NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i {r,a})

theorem mem_starLeaves {v : Valuation} {x y r a : Good} {i : Agent} :
    a ∈ starLeaves v x y r i ↔ a ∈ pureGoods x y ∧ a ≠ r ∧
      NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i {r,a} := by
  classical
  simp only [starLeaves,Finset.mem_filter]

/-- Five distinct actual paid leaves would be e, the dearer omitted
label, and all three top labels. This proves the exact padding invoice
without a price-sorting or tie-breaking assumption about the two endpoints. -/
theorem small_star_top_padding
    {v : Valuation} (hn : Nonnegative v) {x y r e : Good}
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    (hr : r ∈ pureGoods x y) (he : e ∈ pureGoods x y) (hre : r ≠ e)
    (hstar : ∀ P ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y), r ∈ P)
    (i : Agent) (hpaid : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i {r,e})
    (hsmall : (starLeaves v x y r i).card ≤ 4)
    (T : Finset Good) (hT : TopPhysicalSubset v i (pureGoods x y \ ({r,e} : Finset Good)) 3 T)
    (a : Good) (ha : a ∈ (pureGoods x y \ ({r,e} : Finset Good)) \ T) :
    HeadBound v i (insert a ({r,e} : Finset Good)) (value v i ({r,e} : Finset Good)) := by
  classical
  have haM := (Finset.mem_sdiff.mp ha).1
  have haT := (Finset.mem_sdiff.mp ha).2
  have haL := (Finset.mem_sdiff.mp haM).1
  have haE := (Finset.mem_sdiff.mp haM).2
  have har : a ≠ r := fun heq => haE (by simp [heq])
  have hae : a ≠ e := fun heq => haE (by simp [heq])
  have heT : e ∉ T := fun ht => (Finset.mem_sdiff.mp (hT.subset ht)).2 (by simp)
  have hprice : v i a ≤ v i e := by
    by_contra! hbad
    have hraw : v i (twoClanAnchors x y i) ≤ v i r + v i e := by
      simpa only [value,Finset.sum_pair hre] using hpaid.2.2
    have funded (b : Good) (hbL : b ∈ pureGoods x y) (hbr : b ≠ r)
        (hvalue : v i e ≤ v i b) :
        b ∈ starLeaves v x y r i := by
      apply mem_starLeaves.mpr
      refine ⟨hbL,hbr,?_,?_,?_⟩
      · intro g hg
        rcases Finset.mem_insert.mp hg with rfl | hg
        · exact hr
        · exact (Finset.mem_singleton.mp hg).symm ▸ hbL
      · simp [hbr.symm]
      · simp only [value,Finset.sum_pair hbr.symm]
        linarith
    have hsub : insert e (insert a T) ⊆ starLeaves v x y r i := by
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact mem_starLeaves.mpr ⟨he,hre.symm,hpaid⟩
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact funded _ haL har hbad.le
      have hbM := hT.subset hb
      have hbr : b ≠ r := fun heq => (Finset.mem_sdiff.mp hbM).2 (by simp [heq])
      exact funded b (Finset.mem_sdiff.mp hbM).1 hbr
        (hbad.le.trans (hT.rank hb haM haT))
    have heIns : e ∉ insert a T := by simp [hae.symm,heT]
    have hc : (insert e (insert a T)).card = 5 := by
      rw [Finset.card_insert_of_notMem heIns,Finset.card_insert_of_notMem haT,hT.card]
    have hh := Finset.card_le_card hsub
    rw [hc] at hh
    omega
  have mixed : v i e + v i a ≤ value v i ({r,e} : Finset Good) := by
    have hP : ({e,a} : Finset Good) ⊆ pureGoods x y := by
      intro g hg
      rcases Finset.mem_insert.mp hg with rfl | hg
      · exact he
      · exact (Finset.mem_singleton.mp hg).symm ▸ haL
    have hrP : r ∉ ({e,a} : Finset Good) := by simp [hre,har.symm]
    have hcap := small_unpaid_pure_value hn hp i {e,a} hP (by simp [hae.symm])
      (fun hf => hrP (hstar {e,a} (mem_paidSupport.mpr ⟨i,hf⟩)))
    have hh := hcap.trans hpaid.2.2
    simpa only [value,Finset.sum_pair hae.symm] using hh
  apply head_insert_pair_le i hpaid.2.1 a haE _ le_rfl
  intro b hb
  rcases Finset.mem_insert.mp hb with rfl | hb
  · simp only [value,Finset.sum_pair hre]
    linarith
  · have hbE : b = e := Finset.mem_singleton.mp hb
    subst b
    linarith

structure SharedStarSmallContext (v : Valuation) (x y r e : Good) : Prop where
  reserve : SharedReserveCore v x y {r,e}
  hub_pure : r ∈ pureGoods x y
  leaf_pure : e ∈ pureGoods x y
  distinct : r ≠ e
  star : ∀ P ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y), r ∈ P
  small : (starLeaves v x y r 0).card ≤ 4

namespace SharedStarSmallContext

variable {v : Valuation} {x y r e : Good}

theorem native_funded_triple_complete (h : SharedStarSmallContext v x y r e)
    (hno : ¬ HasCompleteEFX v) (i : Agent) (hi : i = 0 ∨ i = 1)
    {U : Finset Good} (hU : U ⊆ pureGoods x y \ ({r,e} : Finset Good)) (hUc : U.card = 3)
    (hpay : v i x ≤ value v i U) : HasCompleteEFX v := by
  classical
  let E : Finset Good := {r,e}
  have hcore := h.reserve
  obtain ⟨T,hT⟩ := exists_top_physical_subset v 0 (pureGoods x y \ E) 3
    (by rw [hcore.pool_card]; decide)
  obtain ⟨S,hS⟩ := exists_top_physical_subset v 1 (pureGoods x y \ E) 3
    (by rw [hcore.pool_card]; decide)
  have hno' : ¬ HasCompleteEFX (swapNativeVal v) := by
    intro hc
    exact hno (unpermute_rows_complete_efx (Equiv.swap (0 : Agent) 1) hc)
  have hS' : TopPhysicalSubset (swapNativeVal v) 0 (pureGoods x y \ E) 3 S := by
    refine ⟨hS.subset,hS.card,?_⟩
    intro P hP hc
    simpa [swapNativeVal,value] using hS.greatest P hP hc
  by_cases hTlarge : value v 0 E < value v 0 T
  · by_cases hSlarge : value v 1 E < value v 1 S
    · apply hcore.funded_top_complete hno hT
        ((hcore.paid 0 (by simp)).2.2.trans hTlarge.le)
      · intro hb
        exact False.elim ((not_lt_of_ge hb) hTlarge)
      · intro _ a ha
        exact small_star_top_padding hcore.nonnegative hcore.favorite
          h.hub_pure h.leaf_pure h.distinct h.star 0 (hcore.paid 0 (by simp))
          h.small T hT a ha
    · apply hcore.large_top_with_capped_mate hno hT hTlarge.le
      intro P hP hc
      exact (hS.greatest P hP hc).trans (le_of_not_gt hSlarge)
  · by_cases hSlarge : value v 1 E < value v 1 S
    · apply unpermute_rows_complete_efx (Equiv.swap (0 : Agent) 1)
      apply hcore.swap.large_top_with_capped_mate hno' hS'
      · simpa [swapNativeVal,value] using hSlarge.le
      · intro P hP hc
        have hh := (hT.greatest P hP hc).trans (le_of_not_gt hTlarge)
        simpa [swapNativeVal,value] using hh
    · rcases hi with rfl | rfl
      · apply hcore.funded_top_complete hno hT (hpay.trans (hT.greatest U hU hUc))
        · intro _ P hP hc
          exact (hS.greatest P hP hc).trans (le_of_not_gt hSlarge)
        · intro hh
          exact False.elim (hTlarge hh)
      · apply unpermute_rows_complete_efx (Equiv.swap (0 : Agent) 1)
        have hSpay : swapNativeVal v 0 x ≤ value (swapNativeVal v) 0 S := by
          simpa [swapNativeVal,value] using hpay.trans (hS.greatest U hU hUc)
        apply hcore.swap.funded_top_complete hno' hS' hSpay
        · intro _ P hP hc
          have hh := (hT.greatest P hP hc).trans (le_of_not_gt hTlarge)
          simpa [swapNativeVal,value] using hh
        · intro hh
          apply False.elim
          apply hSlarge
          simpa [swapNativeVal,value] using hh

theorem all_three_caps (h : SharedStarSmallContext v x y r e)
    (hno : ¬ HasCompleteEFX v) :
    PureCap v (twoClanAnchors x y) (pureGoods x y \ ({r,e} : Finset Good)) 3 := by
  intro i T hT hc
  by_cases hsmall : T.card ≤ 2
  · exact h.reserve.pair_caps i T hT hsmall
  fin_cases i
  · by_contra! hbad
    exact hno (h.native_funded_triple_complete hno 0 (by simp) hT (by omega) hbad.le)
  · by_contra! hbad
    exact hno (h.native_funded_triple_complete hno 1 (by simp) hT (by omega) hbad.le)
  · exact h.reserve.foreign_three_caps hno 2 (by simp) T hT hc
  · exact h.reserve.foreign_three_caps hno 3 (by simp) T hT hc

theorem complete_or_dominant (h : SharedStarSmallContext v x y r e) :
    HasCompleteEFX v ∨
      ∃ a b : Good, a ∈ pureGoods x y ∧ b ∈ pureGoods x y ∧ a ≠ b ∧
        ∀ i, value v i ((Finset.univ : Finset Good) \ {x,y,a,b}) <
          max (v i a) (v i b) :=
  h.reserve.complete_or_dominant_of_three h.all_three_caps

end SharedStarSmallContext
end Pro22TwoClans

