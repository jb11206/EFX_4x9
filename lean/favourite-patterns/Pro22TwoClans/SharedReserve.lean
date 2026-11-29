import Pro22TwoClans.TripleReserveSetup

/-! Shared physical paid reserves with an empty opposite clan.
The scalar markets use the actual paid-pair receipt. All caps quantify
physical subsets and literal deletions. UNCHECKED. -/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

def swapNativeVal (v : Valuation) : Valuation :=
  fun i g => v ((Equiv.swap (0 : Agent) 1) i) g

structure SharedReserveContext (v : Valuation) (x y : Good) (E : Finset Good) : Prop where
  nonnegative : Nonnegative v
  distinct : x ≠ y
  favorite : ∀ i, Favorite v i (twoClanAnchors x y i)
  paid : ∀ i : Agent, i = 0 ∨ i = 1 →
    NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i E
  intersect : ∀ P ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y),
    ∀ Q ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y), ∃ g, g ∈ P ∧ g ∈ Q
  foreign_pairs : ∀ i : Agent, i = 2 ∨ i = 3 →
    ∀ P : Finset Good, P ⊆ pureGoods x y → P.card ≤ 2 → value v i P ≤ v i y
  top_padding : ∀ i : Agent, i = 0 ∨ i = 1 → ∀ T : Finset Good,
    TopPhysicalSubset v i (pureGoods x y \ E) 3 T →
    ∀ s ∈ (pureGoods x y \ E) \ T,
      HeadBound v i (insert s E) (value v i E)

namespace SharedReserveContext

variable {v : Valuation} {x y : Good} {E : Finset Good}

theorem pair_caps (h : SharedReserveContext v x y E) :
    PureCap v (twoClanAnchors x y) (pureGoods x y \ E) 2 :=
  complement_pair_caps_of_intersecting h.nonnegative h.distinct h.intersect
    (mem_paidSupport.mpr ⟨0,h.paid 0 (by simp)⟩)

theorem pool_card (h : SharedReserveContext v x y E) :
    (pureGoods x y \ E).card = 5 := by
  have he := h.paid 0 (by simp)
  rw [Finset.card_sdiff_of_subset he.1,pureGoods_card h.distinct,he.2.1]

theorem swap (h : SharedReserveContext v x y E) :
    SharedReserveContext (swapNativeVal v) x y E := by
  let e : Equiv.Perm Agent := Equiv.swap 0 1
  have heN (i : Agent) : twoClanAnchors x y (e i) = twoClanAnchors x y i := by
    fin_cases i <;> simp [e,twoClanAnchors,Equiv.swap_apply_def]
  have first (i : Agent) (hi : i = 0 ∨ i = 1) : e i = 0 ∨ e i = 1 := by
    rcases hi with rfl | rfl <;> simp [e]
  have hepaid (i : Agent) (P : Finset Good) :
      NativePaidPair (swapNativeVal v) (twoClanAnchors x y) (pureGoods x y) i P ↔
      NativePaidPair v (twoClanAnchors x y) (pureGoods x y) (e i) P := by
    change (P ⊆ pureGoods x y ∧ P.card = 2 ∧
      v (e i) (twoClanAnchors x y i) ≤ value v (e i) P) ↔
      (P ⊆ pureGoods x y ∧ P.card = 2 ∧
      v (e i) (twoClanAnchors x y (e i)) ≤ value v (e i) P)
    rw [heN i]
  refine ⟨fun i g => h.nonnegative (e i) g,?_,?_,?_,?_,?_,?_⟩
  · exact h.distinct
  · intro i g
    change v (e i) g ≤ v (e i) (twoClanAnchors x y i)
    rw [← heN i]
    exact h.favorite (e i) g
  · intro i hi
    exact (hepaid i E).mpr (h.paid (e i) (first i hi))
  · intro P hP Q hQ
    obtain ⟨i,hi⟩ := mem_paidSupport.mp hP
    obtain ⟨j,hj⟩ := mem_paidSupport.mp hQ
    exact h.intersect P (mem_paidSupport.mpr ⟨e i,(hepaid i P).mp hi⟩)
      Q (mem_paidSupport.mpr ⟨e j,(hepaid j Q).mp hj⟩)
  · intro i hi P hP hc
    rcases hi with rfl | rfl
    · simpa [swapNativeVal,value,Equiv.swap_apply_def] using h.foreign_pairs 2 (by simp) P hP hc
    · simpa [swapNativeVal,value,Equiv.swap_apply_def] using h.foreign_pairs 3 (by simp) P hP hc
  · intro i hi T hT s hs
    exact h.top_padding (e i) (first i hi) T ⟨hT.subset,hT.card,hT.greatest⟩ s hs

theorem foreign_three_caps (h : SharedReserveContext v x y E) (hno : ¬ HasCompleteEFX v) :
    ∀ i : Agent, i = 2 ∨ i = 3 → ∀ T : Finset Good,
      T ⊆ pureGoods x y \ E → T.card ≤ 3 → value v i T ≤ v i y := by
  intro i hi T hT hc
  have hnat : twoClanAnchors x y i = y := by rcases hi with rfl | rfl <;> rfl
  by_cases hsmall : T.card ≤ 2
  · simpa only [hnat] using h.pair_caps i T hT hsmall
  by_contra! hpaid
  have hij : twoClanAnchors x y i ≠ twoClanAnchors x y 0 := by
    rw [hnat]
    change y ≠ x
    exact h.distinct.symm
  apply hno (opposite_paid_clean_triple_complete h.nonnegative h.distinct h.favorite
    h.intersect ?_ (h.paid 0 (by simp)) hij hT (by omega))
  simpa only [hnat] using hpaid.le

theorem spare_in_pool {T : Finset Good} {u w : Good}
    (s : FundedTripleStock v x y T E u w) :
    u ∈ (pureGoods x y \ E) \ T ∧ w ∈ (pureGoods x y \ E) \ T := by
  have huT : u ∉ T := fun ht => Finset.disjoint_left.mp s.stock.disjoint ht
    (Finset.mem_insert_self _ _)
  have hwT : w ∉ T := fun ht => Finset.disjoint_left.mp s.stock.disjoint ht
    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨s.left_pure,s.left_free⟩,huT⟩,
    Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨s.right_pure,s.right_free⟩,hwT⟩⟩

theorem pool_omission_pair {T : Finset Good} {u w : Good}
    (s : FundedTripleStock v x y T E u w) :
    (pureGoods x y \ E) \ T = ({u,w} : Finset Good) := by
  ext g
  have hu := (spare_in_pool s).1
  have hw := (spare_in_pool s).2
  constructor
  · intro hg
    have hgL := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hg).1).1
    have hgE := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hg).1).2
    have hgT := (Finset.mem_sdiff.mp hg).2
    rw [← s.stock.union_eq] at hgL
    rcases Finset.mem_union.mp hgL with ht | he
    · exact False.elim (hgT ht)
    rcases Finset.mem_insert.mp he with rfl | he
    · simp
    rcases Finset.mem_insert.mp he with rfl | he
    · simp
    · exact False.elim (hgE he)
  · intro hg
    rcases Finset.mem_insert.mp hg with rfl | hg
    · exact hu
    · have he : g = w := Finset.mem_singleton.mp hg
      simpa only [he] using hw

theorem padded_foreign_heads (h : SharedReserveContext v x y E)
    {T : Finset Good} {u w : Good} (s : FundedTripleStock v x y T E u w) :
    ∀ a ∈ ({u,w} : Finset Good), HeadBound v 3 (insert a E) (v 3 y) := by
  intro a ha g hg
  have haL : a ∈ pureGoods x y := by
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact s.left_pure
    · exact (Finset.mem_singleton.mp ha).symm ▸ s.right_pure
  have haE : a ∉ E := by
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact s.left_free
    · exact (Finset.mem_singleton.mp ha).symm ▸ s.right_free
  apply h.foreign_pairs 3 (by simp) ((insert a E).erase g)
  · intro z hz
    rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hz) with rfl | hz
    · exact haL
    · exact (h.paid 0 (by simp)).1 hz
  · rw [Finset.card_erase_of_mem hg,Finset.card_insert_of_notMem haE,s.pair_card]

theorem wide_foreign_heads (h : SharedReserveContext v x y E)
    (hno : ¬ HasCompleteEFX v) {T : Finset Good} {u w : Good}
    (s : FundedTripleStock v x y T E u w) :
    ∀ a ∈ ({u,w} : Finset Good), HeadBound v 3 (insert a T) (v 3 y) := by
  intro a ha g hg
  have haM : a ∈ pureGoods x y \ E := by
    have hh : a ∈ (pureGoods x y \ E) \ T := by
      rw [pool_omission_pair s]
      exact ha
    exact (Finset.mem_sdiff.mp hh).1
  have haT : a ∉ T := by
    have hh : a ∈ (pureGoods x y \ E) \ T := by
      rw [pool_omission_pair s]
      exact ha
    exact (Finset.mem_sdiff.mp hh).2
  apply h.foreign_three_caps hno 3 (by simp) ((insert a T).erase g)
  · intro z hz
    rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hz) with rfl | hz
    · exact haM
    · exact Finset.mem_sdiff.mpr ⟨s.stock.left_subset hz,
        fun he => Finset.disjoint_left.mp s.stock.disjoint hz
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem he))⟩
  · rw [Finset.card_erase_of_mem hg,Finset.card_insert_of_notMem haT,s.triple_card]

/-- Both raw funding signs in the shared reserve's padding test. -/
theorem padding_escape (h : SharedReserveContext v x y E)
    (hno : ¬ HasCompleteEFX v) {T : Finset Good} {u w : Good}
    (s : FundedTripleStock v x y T E u w)
    (hT : TopPhysicalSubset v 0 (pureGoods x y \ E) 3 T)
    (hpriority : value v 0 T < value v 0 E →
      ∀ U : Finset Good, U ⊆ pureGoods x y \ E → U.card = 3 → value v 1 U ≤ value v 1 E)
    (hmargin : value v 1 E ≤ v 1 x + v 1 u)
    (horder : v 1 w ≤ v 1 u) : HasCompleteEFX v := by
  have hu := (spare_in_pool s).1
  have hw := (spare_in_pool s).2
  by_cases hhigh : value v 0 E ≤ value v 0 T
  · apply s.padding_complete hmargin horder
    · intro g hg
      exact (h.top_padding 0 (by simp) T hT w hw g hg).trans hhigh
    · exact h.padded_foreign_heads s w (by simp)
  · apply s.low_padding_complete (lt_of_not_ge hhigh).le
      (hT.wide_heads (Finset.mem_sdiff.mp hw).1 (Finset.mem_sdiff.mp hw).2)
    · have hT1 : value v 1 T ≤ value v 1 E :=
        hpriority (lt_of_not_ge hhigh) T hT.subset hT.card
      have hNprice : value v 1 ({u,x} : Finset Good) = v 1 x + v 1 u := by
        simp [value,(mem_pureGoods.mp s.left_pure).1,add_comm]
      apply wide_heads_from_pair_cap 1 s.triple_card (Finset.mem_sdiff.mp hw).2
        (v 1 x) _
      · intro P hP hc
        exact h.pair_caps 1 P (hP.trans hT.subset) hc
      · simpa only [hNprice] using hT1.trans hmargin
      · rw [hNprice]
        linarith
    · exact h.wide_foreign_heads hno s w (by simp)

end SharedReserveContext
end Pro22TwoClans

