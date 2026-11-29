import Pro22TwoClans.PhysicalMove
import Pro22TwoClans.TriangleMarkets

/-!
The complete same-clan adverse clean-triple market: foreign funding,
paid-pair padding, two native margins, and the thin-width scalar recut.
All physical allocations and all chooser outcomes are proved.
                                         
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

structure AdverseTripleMarket (v : Valuation) (x y : Good)
    (T E : Finset Good) (u w : Good) : Prop where
  nonnegative : Nonnegative v
  distinct : x ≠ y
  favorite : ∀ i, Favorite v i (twoClanAnchors x y i)
  triple_card : T.card = 3
  pair_card : E.card = 2
  pads_ne : u ≠ w
  left_free : u ∉ E
  right_free : w ∉ E
  stock : ScalarStock (pureGoods x y) T (insert u (insert w E))
  triple_funded : v 0 x ≤ value v 0 T
  pair_funded : v 1 x ≤ value v 1 E
  triple_heads : ∀ i, HeadBound v i T (v i (twoClanAnchors x y i))
  wide_heads : ∀ i : Agent, i ≠ 0 → ∀ s ∈ ({u,w} : Finset Good),
    HeadBound v i (insert s T) (v i (twoClanAnchors x y i))
  cutter_wide : ∀ s ∈ ({u,w} : Finset Good),
    HeadBound v 0 (insert s T) (value v 0 T)
  padded_pair : ∀ s ∈ ({u,w} : Finset Good), ∀ i : Agent,
    HeadBound v i (insert s E)
      (if i = 1 then value v i E else v i (twoClanAnchors x y i))
  spare_pair : ∀ i, value v i ({u,w} : Finset Good) ≤ v i (twoClanAnchors x y i)

namespace AdverseTripleMarket

variable {v : Valuation} {x y : Good} {T E : Finset Good} {u w : Good}

theorem swapPads (h : AdverseTripleMarket v x y T E u w) :
    AdverseTripleMarket v x y T E w u := by
  refine ⟨h.nonnegative,h.distinct,h.favorite,h.triple_card,h.pair_card,
    h.pads_ne.symm,h.right_free,h.left_free,?_,h.triple_funded,h.pair_funded,
    h.triple_heads,?_,?_,?_,?_⟩
  · simpa [Finset.insert_comm] using h.stock
  · simpa [Finset.pair_comm] using h.wide_heads
  · simpa [Finset.pair_comm] using h.cutter_wide
  · simpa [Finset.pair_comm] using h.padded_pair
  · simpa [Finset.pair_comm] using h.spare_pair

theorem left_pure (h : AdverseTripleMarket v x y T E u w) :
    u ∈ pureGoods x y :=
  h.stock.right_subset (Finset.mem_insert_self _ _)

theorem right_pure (h : AdverseTripleMarket v x y T E u w) :
    w ∈ pureGoods x y :=
  h.stock.right_subset (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))

theorem native_pad_floor (h : AdverseTripleMarket v x y T E u w) (i : Agent) :
    v i x ≤ value v i ({u,x} : Finset Good) :=
  Finset.single_le_sum (fun g _ => h.nonnegative i g) (by simp)

theorem pad_stock (h : AdverseTripleMarket v x y T E u w) :
    Complete (![T,insert w E,{u,x},{y}] : Agent → Finset Good) := by
  have hh := complete_cycle_three (pure_partition_complete h.distinct h.stock)
  have hm := complete_move_second_to_third hh (Finset.mem_insert_self u (insert w E))
  have hu : u ∉ insert w E := by simp [h.pads_ne,h.left_free]
  simpa only [Finset.erase_insert hu] using hm

theorem foreign_stock (h : AdverseTripleMarket v x y T E u w) :
    Complete (![T,E,{u,x},{w,y}] : Agent → Finset Good) := by
  have hm := complete_move_second_to_fourth h.pad_stock (Finset.mem_insert_self w E)
  simpa only [Finset.erase_insert h.right_free] using hm

theorem native_three_stock (h : AdverseTripleMarket v x y T E u w) :
    Complete (![T,E,insert x ({u,w} : Finset Good),{y}] : Agent → Finset Good) := by
  have hm := complete_move_second_to_third h.pad_stock (Finset.mem_insert_self w E)
  have he : insert w ({u,x} : Finset Good) = insert x ({u,w} : Finset Good) := by
    ext g
    simp [or_assoc,or_left_comm,or_comm]
  simpa only [Finset.erase_insert h.right_free,he] using hm

theorem wide_stock (h : AdverseTripleMarket v x y T E u w) :
    Complete (![insert w T,E,{u,x},{y}] : Agent → Finset Good) := by
  have hm := complete_move_second_to_first h.pad_stock (Finset.mem_insert_self w E)
  simpa only [Finset.erase_insert h.right_free] using hm

/-- If the designated bare opposite row funds x+u, its mate takes y+w.
The three-good bank is the only packet with a two-good head. -/
theorem foreign_funded (h : AdverseTripleMarket v x y T E u w)
    (hpaid : v 3 y ≤ value v 3 ({u,x} : Finset Good)) : HasCompleteEFX v := by
  let X : Agent → Finset Good := ![T,E,{w,y},{u,x}]
  have huc : ({u,x} : Finset Good).card ≤ 2 := by
    simp [(mem_pureGoods.mp h.left_pure).1]
  have hwc : ({w,y} : Finset Good).card ≤ 2 := by
    simp [(mem_pureGoods.mp h.right_pure).2]
  apply complete_native_funded_one_bank h.nonnegative h.favorite X
    (complete_swap_last h.foreign_stock) T
  · intro i
    fin_cases i
    · exact h.triple_funded
    · exact h.pair_funded
    · exact Finset.single_le_sum (fun g _ => h.nonnegative 2 g) (by simp [X])
    · exact hpaid
  · intro j
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr h.pair_card.le
    · exact Or.inr hwc
    · exact Or.inr huc
  · exact h.triple_heads

/-- An exterior pad covers the paid-pair owner's native surplus.
The greatest whole chooser resolves every strict foreign debt. -/
theorem padded_pair_complete (h : AdverseTripleMarket v x y T E u w)
    (hmargin : value v 1 E ≤ v 1 x + v 1 u) : HasCompleteEFX v := by
  let N : Finset Good := {u,x}
  let Q := insert w E
  have hNcard : N.card ≤ 2 := by simp [N,(mem_pureGoods.mp h.left_pure).1]
  have hNfloor (i : Agent) : v i x ≤ value v i N := h.native_pad_floor i
  have hQfloor : v 1 x ≤ value v 1 Q :=
    h.pair_funded.trans (value_subset_monotone h.nonnegative 1 (Finset.subset_insert _ _))
  have hNraw : value v 1 E ≤ value v 1 N := by
    have hu : u ≠ x := (mem_pureGoods.mp h.left_pure).1
    simpa [N,value,hu,add_comm] using hmargin
  have hQ0 : HeadBound v 0 Q (v 0 x) := by
    simpa using h.padded_pair w (by simp) 0
  have hQ1 : HeadBound v 1 Q (value v 1 E) := by
    simpa using h.padded_pair w (by simp) 1
  have hQ3 : HeadBound v 3 Q (v 3 y) := by
    simpa using h.padded_pair w (by simp) 3
  have hN0 (R : Finset Good) (hr : v 0 x ≤ value v 0 R) : Buys v 0 R N :=
    buys_pair_from_native_floor h.nonnegative 0 x (h.favorite 0) hNcard hr
  have hN1 (R : Finset Good) (hr : v 1 x ≤ value v 1 R) : Buys v 1 R N :=
    buys_pair_from_native_floor h.nonnegative 1 x (h.favorite 1) hNcard hr
  apply three_packet_market h.nonnegative T Q N y h.pad_stock
  · exact Or.inr
      ⟨fun g hg => (hQ0 g hg).trans (hNfloor 0),
       fun g hg => (h.triple_heads 0 g hg).trans (hNfloor 0),
       hN1 Q hQfloor,
       fun g hg => (h.triple_heads 1 g hg).trans hQfloor⟩
  · exact Or.inl
      ⟨hN0 T h.triple_funded,
       fun g hg => (hQ0 g hg).trans h.triple_funded,
       fun g hg => (h.triple_heads 1 g hg).trans (hNfloor 1),
       fun g hg => (hQ1 g hg).trans hNraw⟩
  · exact Or.inl
      ⟨fun g hg => (hQ0 g hg).trans h.triple_funded,
       hN0 T h.triple_funded,
       fun g hg => (h.triple_heads 1 g hg).trans hQfloor,
       hN1 Q hQfloor⟩
  · exact h.triple_heads 3
  · exact hQ3
  · exact small_bundle_head_le_favorite v h.nonnegative 3 y (h.favorite 3) N hNcard

/-- Both native banks buy the x-based triple. The three-packet chooser
either keeps that triple abroad or returns it to an actual native row. -/
theorem native_three_complete (h : AdverseTripleMarket v x y T E u w)
    (h0 : ∀ s ∈ ({u,w} : Finset Good), v 0 x + v 0 s ≤ value v 0 T)
    (h1 : ∀ s ∈ ({u,w} : Finset Good), v 1 x + v 1 s ≤ value v 1 E)
    (h3 : ∀ s ∈ ({u,w} : Finset Good), v 3 x + v 3 s ≤ v 3 y) :
    HasCompleteEFX v := by
  let N := insert x ({u,w} : Finset Good)
  have hc : ({u,w} : Finset Good).card = 2 := by simp [h.pads_ne]
  have hx : x ∉ ({u,w} : Finset Good) := by
    simp [(mem_pureGoods.mp h.left_pure).1.symm,(mem_pureGoods.mp h.right_pure).1.symm]
  have hN0 : Buys v 0 T N := head_insert_pair_le 0 hc x hx _
    ((h.spare_pair 0).trans h.triple_funded) h0
  have hN1 : Buys v 1 E N := head_insert_pair_le 1 hc x hx _
    ((h.spare_pair 1).trans h.pair_funded) h1
  have hN3 : HeadBound v 3 N (v 3 y) := head_insert_pair_le 3 hc x hx _
    (h.spare_pair 3) h3
  have hNfloor (i : Agent) : v i x ≤ value v i N :=
    Finset.single_le_sum (fun g _ => h.nonnegative i g) (Finset.mem_insert_self _ _)
  have hE0 (R : Finset Good) (hr : v 0 x ≤ value v 0 R) : Buys v 0 R E :=
    buys_pair_from_native_floor h.nonnegative 0 x (h.favorite 0) h.pair_card.le hr
  have hE1 (R : Finset Good) (hr : v 1 x ≤ value v 1 R) : Buys v 1 R E :=
    buys_pair_from_native_floor h.nonnegative 1 x (h.favorite 1) h.pair_card.le hr
  apply three_packet_market h.nonnegative T E N y h.native_three_stock
  · exact Or.inr ⟨hE0 N (hNfloor 0),
      fun g hg => (h.triple_heads 0 g hg).trans (hNfloor 0),
      hN1,fun g hg => (h.triple_heads 1 g hg).trans h.pair_funded⟩
  · exact Or.inl ⟨hN0,hE0 T h.triple_funded,
      fun g hg => (h.triple_heads 1 g hg).trans (hNfloor 1),hE1 N (hNfloor 1)⟩
  · exact Or.inl ⟨hE0 T h.triple_funded,hN0,
      fun g hg => (h.triple_heads 1 g hg).trans h.pair_funded,hN1⟩
  · exact h.triple_heads 3
  · exact small_bundle_head_le_favorite v h.nonnegative 3 y (h.favorite 3) E h.pair_card.le
  · exact hN3

/-- The remaining thin width is itself a native-floor scalar pair at
the cutter; the complete paid-pair market handles its atom-price gate. -/
theorem thin_width_complete (h : AdverseTripleMarket v x y T E u w)
    (hthin : value v 0 T ≤ v 0 x + v 0 u) : HasCompleteEFX v := by
  let N : Finset Good := {u,x}
  let W := insert w T
  have hNcard : N.card ≤ 2 := by simp [N,(mem_pureGoods.mp h.left_pure).1]
  have hNfloor (i : Agent) : v i x ≤ value v i N := h.native_pad_floor i
  have hWfloor : v 0 x ≤ value v 0 W :=
    h.triple_funded.trans (value_subset_monotone h.nonnegative 0 (Finset.subset_insert _ _))
  have hscalar : ScalarIsEFX v 0 W N := by
    constructor
    · intro g hg
      have hh := h.cutter_wide w (by simp) g hg
      have hnprice : v 0 x + v 0 u = value v 0 N := by
        simp [N,value,(mem_pureGoods.mp h.left_pure).1,add_comm]
      exact hh.trans (by simpa only [hnprice] using hthin)
    · intro g hg
      exact (small_bundle_head_le_favorite v h.nonnegative 0 x (h.favorite 0) N hNcard g hg).trans hWfloor
  apply native_scalar_pair_market h.nonnegative x y (h.favorite 0) (h.favorite 1) (h.favorite 3)
    W N E (complete_swap_middle h.wide_stock) h.pair_card.le h.pair_funded
    hWfloor (hNfloor 0) hscalar
  · exact (hNfloor 1).trans (le_max_right _ _)
  · exact h.wide_heads 1 (by decide) w (by simp)
  · exact small_bundle_head_le_favorite v h.nonnegative 1 x (h.favorite 1) N hNcard
  · exact h.wide_heads 3 (by decide) w (by simp)
  · exact small_bundle_head_le_favorite v h.nonnegative 3 y (h.favorite 3) N hNcard

/-- Every sign of the adverse clean triple is covered. No numerical
genericity, positive-price deletion, or unresolved market is assumed. -/
theorem complete (h : AdverseTripleMarket v x y T E u w) : HasCompleteEFX v := by
  classical
  by_cases hu : v 3 y ≤ value v 3 ({u,x} : Finset Good)
  · exact h.foreign_funded hu
  by_cases hw : v 3 y ≤ value v 3 ({w,x} : Finset Good)
  · exact h.swapPads.foreign_funded hw
  by_cases hu1 : value v 1 E ≤ v 1 x + v 1 u
  · exact h.padded_pair_complete hu1
  by_cases hw1 : value v 1 E ≤ v 1 x + v 1 w
  · exact h.swapPads.padded_pair_complete hw1
  by_cases hu0 : v 0 x + v 0 u ≤ value v 0 T
  · by_cases hw0 : v 0 x + v 0 w ≤ value v 0 T
    · apply h.native_three_complete
      · intro s hs
        rcases Finset.mem_insert.mp hs with rfl | hs
        · exact hu0
        · have he : s = w := Finset.mem_singleton.mp hs
          simpa only [he] using hw0
      · intro s hs
        rcases Finset.mem_insert.mp hs with rfl | hs
        · exact (lt_of_not_ge hu1).le
        · have he : s = w := Finset.mem_singleton.mp hs
          simpa only [he] using (lt_of_not_ge hw1).le
      · intro s hs
        rcases Finset.mem_insert.mp hs with rfl | hs
        · have hh := (lt_of_not_ge hu).le
          simpa [value,(mem_pureGoods.mp h.left_pure).1,add_comm] using hh
        · have he : s = w := Finset.mem_singleton.mp hs
          subst s
          have hh := (lt_of_not_ge hw).le
          simpa [value,(mem_pureGoods.mp h.right_pure).1,add_comm] using hh
    · exact h.swapPads.thin_width_complete (lt_of_not_ge hw0).le
  · exact h.thin_width_complete (lt_of_not_ge hu0).le

end AdverseTripleMarket
end Pro22TwoClans

