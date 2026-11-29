import Pro22TwoClans.DisjointStarCrossStockAstra

/-! Exact forward two bills of the crossed market, and their impossible
mirror. The same physical foreign chooser is used in all four tests. -/

namespace Pro22TwoClans
open EFXThirdMethod.Foundation EFXFourThird

namespace DisjointNativeStar
variable {v : Valuation} {x y r : Good}

theorem hub_gt_unpaid_astra (h : DisjointNativeStar v x y r) (i : Agent)
    {q t : Good} (hq : q ∈ starLeaves v x y r i)
    (ht : t ∈ starOutside x y r) (hnt : t ∉ starLeaves v x y r i) : v i t < v i r := by
  have hqt : q ≠ t := fun he => hnt (he ▸ hq)
  have hqr := (mem_starLeaves.mp hq).2.1
  have htr := (Finset.mem_erase.mp ht).1
  have hE := (h.leaf_pair hq).2.2
  by_contra! hle
  have hQ : ({q,t} : Finset Good) ⊆ pureGoods x y := by
    intro g hg
    simp only [Finset.mem_insert,Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · exact (mem_starLeaves.mp hq).1
    · exact Finset.mem_of_mem_erase ht
  have hPay : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i {q,t} := by
    refine ⟨hQ,by simp [hqt],?_⟩
    simp only [value,Finset.sum_pair hqt,Finset.sum_pair hqr.symm] at hE ⊢
    linarith
  have hr := h.star {q,t} (mem_paidSupport.mpr ⟨i,hPay⟩)
  exact (by simp [hqr.symm,htr.symm] : r ∉ ({q,t} : Finset Good)) hr

theorem cross_forward_two_bills_astra
    (h : DisjointNativeStar v x y r)
    {a b p q z w : Good}
    (hstockZ : Complete (![({a,b,z} : Finset Good),{r,q,w},{x,p},{y}] : Agent → Finset Good))
    (hstockW : Complete (![({a,b,w} : Finset Good),{r,q,z},{x,p},{y}] : Agent → Finset Good))
    (ha : a ∈ starOutside x y r) (hb : b ∈ starOutside x y r)
    (hq : q ∈ starLeaves v x y r 1)
    (hz : z ∈ starOutside x y r) (hw : w ∈ starOutside x y r)
    (hqz : q ≠ z) (hqw : q ≠ w) (hxp : x ≠ p)
    (hz0 : z ∉ starLeaves v x y r 0) (hw0 : w ∉ starLeaves v x y r 0)
    (hz1 : z ∉ starLeaves v x y r 1)
    (hZ : v 0 x ≤ value v 0 ({a,b,z} : Finset Good))
    (hW : value v 1 ({r,q} : Finset Good) ≤ value v 1 ({a,b,w} : Finset Good))
    (hno : ¬ HasCompleteEFX v) :
    v 2 x + v 2 p < max (v 2 r + v 2 q) (max (v 2 r + v 2 w) (v 2 q + v 2 w)) ∧
    v 2 r + v 2 q + v 2 z < max (v 2 x) (v 2 p) := by
  have hqV := h.leaves_subset 1 hq
  have hqr := (Finset.mem_erase.mp hqV).1.symm
  have hzr := (Finset.mem_erase.mp hz).1.symm
  have hwr := (Finset.mem_erase.mp hw).1.symm
  have hq0 : q ∉ starLeaves v x y r 0 :=
    fun hh => Finset.disjoint_left.mp h.disjoint hh hq
  have hZs : ({a,b,z} : Finset Good) ⊆ starOutside x y r := by
    intro g hg
    simp only [Finset.mem_insert,Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl <;> assumption
  have hWs : ({a,b,w} : Finset Good) ⊆ starOutside x y r := by
    intro g hg
    simp only [Finset.mem_insert,Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl <;> assumption
  have qrPure (s : Good) (hs : s ∈ starOutside x y r) :
      ({r,q,s} : Finset Good) ⊆ pureGoods x y := by
    intro g hg
    simp only [Finset.mem_insert,Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl
    · exact h.hub_pure
    · exact Finset.mem_of_mem_erase hqV
    · exact Finset.mem_of_mem_erase hs
  have qfloor (s : Good) : v 1 x ≤ value v 1 ({r,q,s} : Finset Good) := by
    apply (h.leaf_pair hq).2.2.trans
    apply value_subset_monotone h.nonnegative 1
    intro g hg
    simp only [Finset.mem_insert,Finset.mem_singleton] at hg ⊢
    rcases hg with rfl | rfl <;> simp
  have hQw := h.padded_unpaid_hub_cap_astra 0 hqV hw hqw hq0 hw0
  have hQz := h.padded_unpaid_hub_cap_astra 0 hqV hz hqz hq0 hz0
  have hF : ({x,p} : Finset Good).card ≤ 2 := Finset.card_le_two
  have bill1 := (h.crossed_first_veto_astra {a,b,z} {r,q,w} {x,p} hstockZ
    hZs Finset.card_le_three (qrPure w hw) Finset.card_le_three hF (by simp) hZ (qfloor w) hQw hno).1
  have hQz1 := h.padded_paid_hub_bound_astra 1 hqV hz hqz
    (h.hub_gt_unpaid_astra 1 hq hz hz1).le (h.paid_leaf_strict 1 hq hz hz1).le
  have hWf : v 1 x ≤ value v 1 ({a,b,w} : Finset Good) := (h.leaf_pair hq).2.2.trans hW
  have hWs1 : Buys v 1 {a,b,w} {r,q,z} := fun g hg => (hQz1 g hg).trans hW
  have hstock' : Complete (![({x,p} : Finset Good),{a,b,w},{r,q,z},{y}] : Agent → Finset Good) :=
    complete_cycle_three (complete_cycle_three hstockW)
  have bill2 := (h.crossed_second_veto_astra {a,b,w} {r,q,z} {x,p} hstock'
    hWs Finset.card_le_three (qrPure z hz) Finset.card_le_three hF (by simp) hWf (qfloor z) hQz hWs1 hno).1
  constructor
  · simpa only [value,Finset.sum_pair hxp] using
      marked_triple_veto_to_max_astra 2 hqr hwr hqw {x,p} bill1
  · have sumQ : value v 2 ({r,q,z} : Finset Good) = v 2 r + v 2 q + v 2 z := by
      rw [value_insert v 2 r {q,z} (by simp [hqr,hzr])]
      simp only [value,Finset.sum_pair hqz]
      ring
    simpa only [sumQ] using pair_veto_to_max_astra 2 hxp {r,q,z} bill2

private theorem leaves_swap_zero_astra (v : Valuation) (x y r : Good) :
    starLeaves (swapNativeVal v) x y r 0 = starLeaves v x y r 1 := by
  ext g
  simp [mem_starLeaves,NativePaidPair,swapNativeVal,value,twoClanAnchors]

private theorem leaves_swap_one_astra (v : Valuation) (x y r : Good) :
    starLeaves (swapNativeVal v) x y r 1 = starLeaves v x y r 0 := by
  ext g
  simp [mem_starLeaves,NativePaidPair,swapNativeVal,value,twoClanAnchors]

/-- Both strict common-two-plus-spare routes together finish the crossed
market. The four displayed complete stocks may be built by the named
physical relabelling theorem. -/
theorem cross_from_common_receipts_astra (h : DisjointNativeStar v x y r)
    {a b p q z w : Good}
    (hstockZ : Complete (![({a,b,z} : Finset Good),{r,q,w},{x,p},{y}] : Agent → Finset Good))
    (hstockW : Complete (![({a,b,w} : Finset Good),{r,q,z},{x,p},{y}] : Agent → Finset Good))
    (hstockMZ : Complete (![({b,a,w} : Finset Good),{r,p,z},{x,q},{y}] : Agent → Finset Good))
    (hstockMW : Complete (![({b,a,z} : Finset Good),{r,p,w},{x,q},{y}] : Agent → Finset Good))
    (ha : a ∈ starOutside x y r) (hb : b ∈ starOutside x y r)
    (hp : p ∈ starLeaves v x y r 0) (hq : q ∈ starLeaves v x y r 1)
    (hz : z ∈ starOutside x y r) (hw : w ∈ starOutside x y r)
    (hz0 : z ∉ starLeaves v x y r 0) (hw0 : w ∉ starLeaves v x y r 0)
    (hz1 : z ∉ starLeaves v x y r 1) (hw1 : w ∉ starLeaves v x y r 1)
    (hZ : value v 0 ({r,p} : Finset Good) ≤ value v 0 ({a,b,z} : Finset Good))
    (hW : value v 1 ({r,q} : Finset Good) ≤ value v 1 ({a,b,w} : Finset Good)) :
    HasCompleteEFX v := by
  classical
  by_contra hno
  have hno' : ¬ HasCompleteEFX (swapNativeVal v) :=
    fun hc => hno (unpermute_rows_complete_efx (Equiv.swap (0 : Agent) 1) hc)
  have hqz : q ≠ z := fun he => hz1 (he ▸ hq)
  have hqw : q ≠ w := fun he => hw1 (he ▸ hq)
  have hzp : p ≠ z := fun he => hz0 (he ▸ hp)
  have hwp : p ≠ w := fun he => hw0 (he ▸ hp)
  have hxp := (mem_pureGoods.mp (mem_starLeaves.mp hp).1).1.symm
  have hxq := (mem_pureGoods.mp (mem_starLeaves.mp hq).1).1.symm
  have ⟨h1,h2⟩ := h.cross_forward_two_bills_astra hstockZ hstockW ha hb hq hz hw
    hqz hqw hxp hz0 hw0 hz1 ((h.leaf_pair hp).2.2.trans hZ) hW hno
  have flip (a b t : Good) : ({a,b,t} : Finset Good) = {b,a,t} := by
    ext g
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto
  have ⟨h3',h4'⟩ := h.swap.cross_forward_two_bills_astra hstockMZ hstockMW hb ha
    (by rw [leaves_swap_one_astra]; exact hp) hw hz hwp hzp hxq
    (by rw [leaves_swap_zero_astra]; exact hw1)
    (by rw [leaves_swap_zero_astra]; exact hz1)
    (by rw [leaves_swap_one_astra]; exact hw0)
    (by simpa [swapNativeVal,value,flip b a w,Equiv.swap_apply_def,twoClanAnchors] using
      (h.leaf_pair hq).2.2.trans hW)
    (by simpa [swapNativeVal,value,flip b a z,Equiv.swap_apply_def] using hZ)
    hno'
  exact crossed_disjoint_star_four_bills_astra (v 2 x) (v 2 r) (v 2 p)
    (v 2 q) (v 2 z) (v 2 w) (h.nonnegative 2 r) (h.nonnegative 2 p)
    (h.nonnegative 2 q) (h.nonnegative 2 z) (h.nonnegative 2 w) h1 h2
    (by simpa [swapNativeVal,Equiv.swap_apply_def] using h3') (by simpa [swapNativeVal,Equiv.swap_apply_def] using h4')

end DisjointNativeStar
end Pro22TwoClans
