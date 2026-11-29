import Pro22TwoClans.DisjointStarCrossBillsAstra

/-! The corrected exact crossed-two-by-two prices and all four literal
chooser exits, with physical stock and failed-thin observations exposed. -/

namespace Pro22TwoClans
open EFXThirdMethod.Foundation EFXFourThird

namespace DisjointNativeStar
variable {v : Valuation} {x y r : Good}

theorem quick_named_cross_astra (h : DisjointNativeStar v x y r)
    {T : Finset Good} {q e f : Good}
    (hs : Complete (![T,({r,q,e} : Finset Good),{x,f},{y}] : Agent → Finset Good))
    (hT : T ⊆ starOutside x y r) (hTc : T.card ≤ 3)
    (hq : q ∈ starLeaves v x y r 1) (he : e ∈ starOutside x y r)
    (he0 : e ∉ starLeaves v x y r 0) (he1 : e ∉ starLeaves v x y r 1)
    (hfund : v 0 x ≤ value v 0 T)
    (hcross : value v 1 ({r,q} : Finset Good) ≤ value v 1 T) :
    HasCompleteEFX v := by
  have hqV := h.leaves_subset 1 hq
  have hqe : q ≠ e := fun hh => he1 (hh ▸ hq)
  have hq0 : q ∉ starLeaves v x y r 0 :=
    fun hh => Finset.disjoint_left.mp h.disjoint hh hq
  have hQ : ({r,q,e} : Finset Good) ⊆ pureGoods x y := by
    intro g hg
    simp only [Finset.mem_insert,Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl
    · exact h.hub_pure
    · exact Finset.mem_of_mem_erase hqV
    · exact Finset.mem_of_mem_erase he
  have hQf : v 1 x ≤ value v 1 ({r,q,e} : Finset Good) := by
    apply (h.leaf_pair hq).2.2.trans
    apply value_subset_monotone h.nonnegative 1
    intro g hg
    simp only [Finset.mem_insert,Finset.mem_singleton] at hg ⊢
    rcases hg with rfl | rfl <;> simp
  apply h.crossed_quick_actual_head T {r,q,e} {x,f} hs hT hTc hQ Finset.card_le_three
    Finset.card_le_two (by simp) hfund hQf ((h.leaf_pair hq).2.2.trans hcross)
    (h.padded_unpaid_hub_cap_astra 0 hqV he hqe hq0 he0)
  intro g hg
  exact (h.padded_paid_hub_bound_astra 1 hqV he hqe
    (h.hub_gt_unpaid_astra 1 hq he he1).le
    (h.paid_leaf_strict 1 hq he he1).le g hg).trans hcross

private theorem star_swapLeaves_astra (v : Valuation) (x y r : Good) :
    starLeaves (swapNativeVal v) x y r 0 = starLeaves v x y r 1 ∧
    starLeaves (swapNativeVal v) x y r 1 = starLeaves v x y r 0 := by
  constructor <;> ext g <;>
    simp [mem_starLeaves,NativePaidPair,swapNativeVal,value,twoClanAnchors]

theorem complete_repaired_crossed_literals_astra (h : DisjointNativeStar v x y r)
    {a b p q z w : Good}
    (hinj : Function.Injective (![x,y,r,a,b,p,q,z,w] : Good → Good))
    (hp : p ∈ starLeaves v x y r 0) (hq : q ∈ starLeaves v x y r 1)
    (hz : z ∈ starOutside x y r) (hw : w ∈ starOutside x y r)
    (hz0 : z ∉ starLeaves v x y r 0) (hw0 : w ∉ starLeaves v x y r 0)
    (hz1 : z ∉ starLeaves v x y r 1) (hw1 : w ∉ starLeaves v x y r 1)
    (haTop : TopPhysicalSubset v 0 (starOutside x y r) 3 ({a,b,p} : Finset Good))
    (hbTop : TopPhysicalSubset v 1 (starOutside x y r) 3 ({a,b,q} : Finset Good))
    (haPay : v 0 x ≤ value v 0 ({a,b,p} : Finset Good))
    (hbPay : v 1 x ≤ value v 1 ({a,b,q} : Finset Good))
    (hthinA : ¬ HeadBound v 1 ({a,b,p,w} : Finset Good) (value v 1 ({r,q} : Finset Good)))
    (hthinBz : v 1 z ≤ v 1 w →
      ¬ HeadBound v 0 ({a,b,q,z} : Finset Good) (value v 0 ({r,p} : Finset Good)))
    (hthinBw : v 1 w ≤ v 1 z →
      ¬ HeadBound v 0 ({a,b,q,w} : Finset Good) (value v 0 ({r,p} : Finset Good))) :
    HasCompleteEFX v := by
  classical
  let F : Good → Good := ![x,y,r,a,b,p,q,z,w]
  have ne (i j : Good) (hh : i ≠ j) : F i ≠ F j := fun he => hh (hinj he)
  have hab : a ≠ b := ne 3 4 (by decide)
  have hap : a ≠ p := ne 3 5 (by decide)
  have haq : a ≠ q := ne 3 6 (by decide)
  have haz : a ≠ z := ne 3 7 (by decide)
  have haw : a ≠ w := ne 3 8 (by decide)
  have hbp : b ≠ p := ne 4 5 (by decide)
  have hbq : b ≠ q := ne 4 6 (by decide)
  have hbz : b ≠ z := ne 4 7 (by decide)
  have hbw : b ≠ w := ne 4 8 (by decide)
  have hpq : p ≠ q := ne 5 6 (by decide)
  have hzp : z ≠ p := ne 7 5 (by decide)
  have hpw : p ≠ w := ne 5 8 (by decide)
  have hqz : q ≠ z := ne 6 7 (by decide)
  have hqw : q ≠ w := ne 6 8 (by decide)
  have ha : a ∈ starOutside x y r := haTop.subset (by simp)
  have hb : b ∈ starOutside x y r := haTop.subset (by simp)
  have injective_stock (σ : Good → Good) (hs : Function.Injective σ) :
      Function.Injective (F ∘ σ) := hinj.comp hs
  have hStockZA : Complete (![({a,b,z} : Finset Good),{r,q,w},{x,p},{y}] : Agent → Finset Good) :=
    complete_crossed_named_astra hinj
  have hStockWA : Complete (![({a,b,w} : Finset Good),{r,q,z},{x,p},{y}] : Agent → Finset Good) := by
    apply complete_crossed_named_astra
    have hh := injective_stock (![0,1,2,3,4,5,6,8,7] : Good → Good) (by decide)
    convert hh using 1
    funext j
    fin_cases j <;> rfl
  have hStockA : Complete (![({a,b,p} : Finset Good),{r,q,z},{x,w},{y}] : Agent → Finset Good) := by
    apply complete_crossed_named_astra
    have hh := injective_stock (![0,1,2,3,4,8,6,5,7] : Good → Good) (by decide)
    convert hh using 1
    funext j
    fin_cases j <;> rfl
  have hStockB : Complete (![({a,b,q} : Finset Good),{r,p,w},{x,z},{y}] : Agent → Finset Good) := by
    apply complete_crossed_named_astra
    have hh := injective_stock (![0,1,2,3,4,7,5,6,8] : Good → Good) (by decide)
    convert hh using 1
    funext j
    fin_cases j <;> rfl
  have hStockMZ : Complete (![({b,a,w} : Finset Good),{r,p,z},{x,q},{y}] : Agent → Finset Good) := by
    apply complete_crossed_named_astra
    have hh := injective_stock (![0,1,2,4,3,6,5,8,7] : Good → Good) (by decide)
    convert hh using 1
    funext j
    fin_cases j <;> rfl
  have hStockMW : Complete (![({b,a,z} : Finset Good),{r,p,w},{x,q},{y}] : Agent → Finset Good) := by
    apply complete_crossed_named_astra
    have hh := injective_stock (![0,1,2,4,3,6,5,7,8] : Good → Good) (by decide)
    convert hh using 1
    funext j
    fin_cases j <;> rfl
  by_cases hgateA : value v 1 ({r,q} : Finset Good) ≤ value v 1 ({a,b,p} : Finset Good)
  · exact h.quick_named_cross_astra hStockA haTop.subset haTop.card.le hq hz hz0 hz1 haPay hgateA
  by_cases hgateB : value v 0 ({r,p} : Finset Good) ≤ value v 0 ({a,b,q} : Finset Good)
  · apply unpermute_rows_complete_efx (Equiv.swap (0 : Agent) 1)
    apply h.swap.quick_named_cross_astra hStockB hbTop.subset hbTop.card.le
    · rw [(star_swapLeaves_astra v x y r).2]
      exact hp
    · exact hw
    · rw [(star_swapLeaves_astra v x y r).1]
      exact hw1
    · rw [(star_swapLeaves_astra v x y r).2]
      exact hw0
    · simpa [swapNativeVal,value] using hbPay
    · simpa [swapNativeVal,value] using hgateB
  have val3 (i : Agent) (u : Good) (hau : a ≠ u) (hbu : b ≠ u) :
      value v i ({a,b,u} : Finset Good) = v i a + v i b + v i u := by
    rw [value_insert v i a {b,u} (by simp [hab,hau])]
    simp only [value,Finset.sum_pair hbu]
    ring
  have h3A : v 1 a + v 1 b + v 1 p < value v 1 ({r,q} : Finset Good) := by
    simpa only [val3 1 p hap hbp] using (lt_of_not_ge hgateA)
  have h3B : v 0 a + v 0 b + v 0 q < value v 0 ({r,p} : Finset Good) := by
    simpa only [val3 0 q haq hbq] using (lt_of_not_ge hgateB)
  have wPaid : value v 1 ({r,q} : Finset Good) ≤ value v 1 ({a,b,w} : Finset Good) := by
    rw [val3 1 w haw hbw]
    exact (paid_common_triple_from_failed_thin_astra 1 hab hap haw hbp hbw hpw
      ⟨hbTop.rank (by simp) (h.leaves_subset 0 hp) (by simp [hap.symm,hbp.symm,hpq]),
        hbTop.rank (by simp) hw (by simp [haw.symm,hbw.symm,hqw.symm])⟩
      ⟨hbTop.rank (by simp) (h.leaves_subset 0 hp) (by simp [hap.symm,hbp.symm,hpq]),
        hbTop.rank (by simp) hw (by simp [haw.symm,hbw.symm,hqw.symm])⟩
      _ h3A hthinA).le
  by_cases hwz : v 1 z ≤ v 1 w
  · have zPaid : value v 0 ({r,p} : Finset Good) ≤ value v 0 ({a,b,z} : Finset Good) := by
      rw [val3 0 z haz hbz]
      exact (paid_common_triple_from_failed_thin_astra 0 hab haq haz hbq hbz hqz
        ⟨haTop.rank (by simp) (h.leaves_subset 1 hq) (by simp [haq.symm,hbq.symm,hpq.symm]),
          haTop.rank (by simp) hz (by simp [haz.symm,hbz.symm,hzp])⟩
        ⟨haTop.rank (by simp) (h.leaves_subset 1 hq) (by simp [haq.symm,hbq.symm,hpq.symm]),
          haTop.rank (by simp) hz (by simp [haz.symm,hbz.symm,hzp])⟩
        _ h3B (hthinBz hwz)).le
    exact h.cross_from_common_receipts_astra hStockZA hStockWA hStockMZ hStockMW ha hb
      hp hq hz hw hz0 hw0 hz1 hw1 zPaid wPaid
  · have wPaidA : value v 0 ({r,p} : Finset Good) ≤ value v 0 ({a,b,w} : Finset Good) := by
      rw [val3 0 w haw hbw]
      exact (paid_common_triple_from_failed_thin_astra 0 hab haq haw hbq hbw hqw
        ⟨haTop.rank (by simp) (h.leaves_subset 1 hq) (by simp [haq.symm,hbq.symm,hpq.symm]),
          haTop.rank (by simp) hw (by simp [haw.symm,hbw.symm,hpw.symm])⟩
        ⟨haTop.rank (by simp) (h.leaves_subset 1 hq) (by simp [haq.symm,hbq.symm,hpq.symm]),
          haTop.rank (by simp) hw (by simp [haw.symm,hbw.symm,hpw.symm])⟩
        _ h3B (hthinBw (lt_of_not_ge hwz).le)).le
    have hTw : ({a,b,w} : Finset Good) ⊆ starOutside x y r := by
      intro g hg
      simp only [Finset.mem_insert,Finset.mem_singleton] at hg
      rcases hg with rfl | rfl | rfl <;> assumption
    exact h.quick_named_cross_astra hStockWA hTw Finset.card_le_three hq hz hz0 hz1
      ((h.leaf_pair hp).2.2.trans wPaidA) wPaid

end DisjointNativeStar
end Pro22TwoClans
