import Pro22TwoClans.AdverseTripleMarket

/-! The pinned shared-reserve triple gates, with raw receipt budgets.
These are the foreign-funding, high-funding, paid-pair padding, native
three-packet, low-padding and thin-width markets. UNCHECKED. -/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

structure FundedTripleStock (v : Valuation) (x y : Good)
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
  spare_pair : ∀ i, value v i ({u,w} : Finset Good) ≤ v i (twoClanAnchors x y i)

namespace FundedTripleStock

variable {v : Valuation} {x y : Good} {T E : Finset Good} {u w : Good}

theorem swapPads (h : FundedTripleStock v x y T E u w) :
    FundedTripleStock v x y T E w u := by
  refine ⟨h.nonnegative,h.distinct,h.favorite,h.triple_card,h.pair_card,
    h.pads_ne.symm,h.right_free,h.left_free,?_,h.triple_funded,h.pair_funded,
    h.triple_heads,?_⟩
  · simpa [Finset.insert_comm] using h.stock
  · simpa [Finset.pair_comm] using h.spare_pair

theorem left_pure (h : FundedTripleStock v x y T E u w) : u ∈ pureGoods x y :=
  h.stock.right_subset (Finset.mem_insert_self _ _)

theorem right_pure (h : FundedTripleStock v x y T E u w) : w ∈ pureGoods x y :=
  h.stock.right_subset (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))

theorem native_pad_floor (h : FundedTripleStock v x y T E u w) (i : Agent) :
    v i x ≤ value v i ({u,x} : Finset Good) :=
  Finset.single_le_sum (fun g _ => h.nonnegative i g) (by simp)

theorem pad_stock (h : FundedTripleStock v x y T E u w) :
    Complete (![T,insert w E,{u,x},{y}] : Agent → Finset Good) := by
  have hh := complete_cycle_three (pure_partition_complete h.distinct h.stock)
  have hm := complete_move_second_to_third hh (Finset.mem_insert_self u (insert w E))
  have hu : u ∉ insert w E := by simp [h.pads_ne,h.left_free]
  simpa only [Finset.erase_insert hu] using hm

theorem foreign_stock (h : FundedTripleStock v x y T E u w) :
    Complete (![T,E,{u,x},{w,y}] : Agent → Finset Good) := by
  have hm := complete_move_second_to_fourth h.pad_stock (Finset.mem_insert_self w E)
  simpa only [Finset.erase_insert h.right_free] using hm

theorem native_three_stock (h : FundedTripleStock v x y T E u w) :
    Complete (![T,E,insert x ({u,w} : Finset Good),{y}] : Agent → Finset Good) := by
  have hm := complete_move_second_to_third h.pad_stock (Finset.mem_insert_self w E)
  have he : insert w ({u,x} : Finset Good) = insert x ({u,w} : Finset Good) := by
    ext g
    simp [or_assoc,or_left_comm,or_comm]
  simpa only [Finset.erase_insert h.right_free,he] using hm

theorem wide_stock (h : FundedTripleStock v x y T E u w) :
    Complete (![insert w T,E,{u,x},{y}] : Agent → Finset Good) := by
  have hm := complete_move_second_to_first h.pad_stock (Finset.mem_insert_self w E)
  simpa only [Finset.erase_insert h.right_free] using hm

theorem foreign_funded (h : FundedTripleStock v x y T E u w)
    (hpaid : v 3 y ≤ value v 3 ({u,x} : Finset Good)) : HasCompleteEFX v := by
  let X : Agent → Finset Good := ![T,E,{w,y},{u,x}]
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
    · exact Or.inr (by simp [X,(mem_pureGoods.mp h.right_pure).2])
    · exact Or.inr (by simp [X,(mem_pureGoods.mp h.left_pure).1])
  · exact h.triple_heads

/-- A paid-pair surplus is covered by the mate's dearer physical spare.
The cutter need only buy the actual padded-pair heads from its funded
triple. If the padded pair also funds the cutter, the chooser changes which
native row takes it; otherwise its whole is below that native floor. -/
theorem padding_complete (h : FundedTripleStock v x y T E u w)
    (hmargin : value v 1 E ≤ v 1 x + v 1 u)
    (horder : v 1 w ≤ v 1 u)
    (hQ0 : HeadBound v 0 (insert w E) (value v 0 T))
    (hQ3 : HeadBound v 3 (insert w E) (v 3 y)) : HasCompleteEFX v := by
  let N : Finset Good := {u,x}
  let Q := insert w E
  have hNcard : N.card ≤ 2 := by simp [N,(mem_pureGoods.mp h.left_pure).1]
  have hNfloor (i : Agent) : v i x ≤ value v i N := h.native_pad_floor i
  have hNprice : value v 1 N = v 1 x + v 1 u := by
    simp [N,value,(mem_pureGoods.mp h.left_pure).1,add_comm]
  have hQfloor : v 1 x ≤ value v 1 Q :=
    h.pair_funded.trans (value_subset_monotone h.nonnegative 1 (Finset.subset_insert _ _))
  have hNQ1 : Buys v 1 N Q := by
    apply head_insert_pair_le 1 h.pair_card w h.right_free _
    · simpa only [hNprice] using hmargin
    · intro t ht
      rw [hNprice]
      have hft := h.favorite 1 t
      change v 1 t ≤ v 1 x at hft
      linarith
  have hN0 (R : Finset Good) (hr : v 0 x ≤ value v 0 R) : Buys v 0 R N :=
    buys_pair_from_native_floor h.nonnegative 0 x (h.favorite 0) hNcard hr
  have hN1 (R : Finset Good) (hr : v 1 x ≤ value v 1 R) : Buys v 1 R N :=
    buys_pair_from_native_floor h.nonnegative 1 x (h.favorite 1) hNcard hr
  apply three_packet_market h.nonnegative T Q N y h.pad_stock
  · by_cases hQnative : v 0 x ≤ value v 0 Q
    · exact Or.inl ⟨hN0 Q hQnative,
        fun g hg => (h.triple_heads 0 g hg).trans hQnative,
        hNQ1,fun g hg => (h.triple_heads 1 g hg).trans (hNfloor 1)⟩
    · exact Or.inr ⟨buys_of_whole_le h.nonnegative 0
          ((lt_of_not_ge hQnative).le.trans (hNfloor 0)),
        fun g hg => (h.triple_heads 0 g hg).trans (hNfloor 0),
        hN1 Q hQfloor,fun g hg => (h.triple_heads 1 g hg).trans hQfloor⟩
  · exact Or.inl ⟨hN0 T h.triple_funded,hQ0,
      fun g hg => (h.triple_heads 1 g hg).trans (hNfloor 1),hNQ1⟩
  · exact Or.inl ⟨hQ0,hN0 T h.triple_funded,
      fun g hg => (h.triple_heads 1 g hg).trans hQfloor,hN1 Q hQfloor⟩
  · exact h.triple_heads 3
  · exact hQ3
  · exact small_bundle_head_le_favorite v h.nonnegative 3 y (h.favorite 3) N hNcard

theorem native_three_complete (h : FundedTripleStock v x y T E u w)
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

/-- Thin width uses the mate's actual paid-pair receipt; it does not
silently strengthen that receipt to a native head cap. -/
theorem thin_complete (h : FundedTripleStock v x y T E u w)
    (hthin : value v 0 T ≤ v 0 x + v 0 u)
    (hwidth : HeadBound v 0 (insert w T) (value v 0 T))
    (h1 : HeadBound v 1 (insert w T) (value v 1 E))
    (h3 : HeadBound v 3 (insert w T) (v 3 y)) : HasCompleteEFX v := by
  let N : Finset Good := {u,x}
  let W := insert w T
  have hNc : N.card ≤ 2 := by simp [N,(mem_pureGoods.mp h.left_pure).1]
  have hNfloor (i : Agent) : v i x ≤ value v i N := h.native_pad_floor i
  have hWfloor : v 0 x ≤ value v 0 W :=
    h.triple_funded.trans (value_subset_monotone h.nonnegative 0 (Finset.subset_insert _ _))
  have hNprice : value v 0 N = v 0 x + v 0 u := by
    simp [N,value,(mem_pureGoods.mp h.left_pure).1,add_comm]
  have hscalar : ScalarIsEFX v 0 W N := by
    constructor
    · intro g hg
      exact (hwidth g hg).trans (by simpa only [hNprice] using hthin)
    · exact buys_pair_from_native_floor h.nonnegative 0 x (h.favorite 0) hNc hWfloor
  apply scalar_pair_market_from_receipt_guards h.nonnegative x y
    (h.favorite 0) (h.favorite 1) (h.favorite 3) W N E
    (complete_swap_middle h.wide_stock) h.pair_card.le hWfloor (hNfloor 0) hscalar
  · exact (hNfloor 1).trans (le_max_right _ _)
  · exact h1
  · exact buys_pair_from_native_floor h.nonnegative 1 x (h.favorite 1) hNc h.pair_funded
  · exact h3
  · exact small_bundle_head_le_favorite v h.nonnegative 3 y (h.favorite 3) N hNc

/-- Low-padding: the funded triple is no dearer than the pair at the
cutter, and the mate's native pad buys the actual wide packet. All three
whole choices are resolved, including the branch where that wide packet
does not fund the mate. -/
theorem low_padding_complete (h : FundedTripleStock v x y T E u w)
    (hlow : value v 0 T ≤ value v 0 E)
    (hwidth : HeadBound v 0 (insert w T) (value v 0 T))
    (hWN : HeadBound v 1 (insert w T) (value v 1 ({u,x} : Finset Good)))
    (h3 : HeadBound v 3 (insert w T) (v 3 y)) : HasCompleteEFX v := by
  let N : Finset Good := {u,x}
  let W := insert w T
  have hNc : N.card ≤ 2 := by simp [N,(mem_pureGoods.mp h.left_pure).1]
  have hNfloor (i : Agent) : v i x ≤ value v i N := h.native_pad_floor i
  have hWfloor : v 0 x ≤ value v 0 W :=
    h.triple_funded.trans (value_subset_monotone h.nonnegative 0 (Finset.subset_insert _ _))
  have hEfloor : v 0 x ≤ value v 0 E := h.triple_funded.trans hlow
  have pair0 (R P : Finset Good) (hr : v 0 x ≤ value v 0 R) (hc : P.card ≤ 2) :
      Buys v 0 R P := buys_pair_from_native_floor h.nonnegative 0 x (h.favorite 0) hc hr
  have pair1 (R P : Finset Good) (hr : v 1 x ≤ value v 1 R) (hc : P.card ≤ 2) :
      Buys v 1 R P := buys_pair_from_native_floor h.nonnegative 1 x (h.favorite 1) hc hr
  apply three_packet_market h.nonnegative W E N y h.wide_stock
  · exact Or.inl ⟨pair0 E N hEfloor hNc,
      fun g hg => (hwidth g hg).trans hlow,
      pair1 N E (hNfloor 1) h.pair_card.le,hWN⟩
  · exact Or.inl ⟨pair0 W N hWfloor hNc,pair0 W E hWfloor h.pair_card.le,
      hWN,pair1 N E (hNfloor 1) h.pair_card.le⟩
  · by_cases hW1 : v 1 x ≤ value v 1 W
    · exact Or.inr ⟨fun g hg => (hwidth g hg).trans hlow,
        pair0 E N hEfloor hNc,
        pair1 W E hW1 h.pair_card.le,pair1 W N hW1 hNc⟩
    · exact Or.inl ⟨pair0 W E hWfloor h.pair_card.le,pair0 W N hWfloor hNc,
        buys_of_whole_le h.nonnegative 1 ((lt_of_not_ge hW1).le.trans h.pair_funded),
        pair1 E N h.pair_funded hNc⟩
  · exact h3
  · exact small_bundle_head_le_favorite v h.nonnegative 3 y (h.favorite 3) E h.pair_card.le
  · exact small_bundle_head_le_favorite v h.nonnegative 3 y (h.favorite 3) N hNc

/-- High funding needs no market-size or triangle hypothesis: the funded
triple buys the raw pair and every native-plus-spare mixed head. -/
theorem high_funding_complete (h : FundedTripleStock v x y T E u w)
    (hraw : value v 0 E ≤ value v 0 T)
    (hmargin : ∀ s ∈ ({u,w} : Finset Good), v 0 x + v 0 s ≤ value v 0 T)
    (hY : ∀ s ∈ ({u,w} : Finset Good), HeadBound v 3 (insert s E) (v 3 y)) :
    HasCompleteEFX v := by
  classical
  by_cases hu3 : v 3 y ≤ value v 3 ({u,x} : Finset Good)
  · exact h.foreign_funded hu3
  by_cases hw3 : v 3 y ≤ value v 3 ({w,x} : Finset Good)
  · exact h.swapPads.foreign_funded hw3
  have hQ0 (s : Good) (hs : s ∈ ({u,w} : Finset Good)) :
      HeadBound v 0 (insert s E) (value v 0 T) := by
    have hsE : s ∉ E := by
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact h.left_free
      · exact (Finset.mem_singleton.mp hs).symm ▸ h.right_free
    apply head_insert_pair_le 0 h.pair_card s hsE _ hraw
    intro t ht
    have hft := h.favorite 0 t
    change v 0 t ≤ v 0 x at hft
    linarith [hmargin s hs]
  by_cases huv : v 1 w ≤ v 1 u
  · by_cases hpay : value v 1 E ≤ v 1 x + v 1 u
    · exact h.padding_complete hpay huv (hQ0 w (by simp)) (hY w (by simp))
    · apply h.native_three_complete hmargin
      · intro s hs
        rcases Finset.mem_insert.mp hs with rfl | hs
        · exact (lt_of_not_ge hpay).le
        · have he : s = w := Finset.mem_singleton.mp hs
          subst s
          linarith
      · intro s hs
        rcases Finset.mem_insert.mp hs with rfl | hs
        · simpa [value,(mem_pureGoods.mp h.left_pure).1,add_comm] using (lt_of_not_ge hu3).le
        · have he : s = w := Finset.mem_singleton.mp hs
          subst s
          simpa [value,(mem_pureGoods.mp h.right_pure).1,add_comm] using (lt_of_not_ge hw3).le
  · have hwu : v 1 u ≤ v 1 w := (lt_of_not_ge huv).le
    by_cases hpay : value v 1 E ≤ v 1 x + v 1 w
    · exact h.swapPads.padding_complete hpay hwu (hQ0 u (by simp)) (hY u (by simp))
    · apply h.native_three_complete hmargin
      · intro s hs
        rcases Finset.mem_insert.mp hs with rfl | hs
        · linarith
        · have he : s = w := Finset.mem_singleton.mp hs
          subst s
          exact (lt_of_not_ge hpay).le
      · intro s hs
        rcases Finset.mem_insert.mp hs with rfl | hs
        · simpa [value,(mem_pureGoods.mp h.left_pure).1,add_comm] using (lt_of_not_ge hu3).le
        · have he : s = w := Finset.mem_singleton.mp hs
          subst s
          simpa [value,(mem_pureGoods.mp h.right_pure).1,add_comm] using (lt_of_not_ge hw3).le

end FundedTripleStock
end Pro22TwoClans

