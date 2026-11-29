import Pro22TwoClans.PacketMarkets
import Pro22TwoClans.AnchoredScalar

/-!
The scalar-plus-paid-pair market used in the zero-common triangle recuts,
and its complete same-clan paid-quartet specialization.
All market choices have proved literal guards and conserve the physical stock.
                                         
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

/-- Two offers are scalar EFX at row 0, both pay its native favorite,
and their largest row-1 whole pays the other native buyer's floor.
The third row chooses a greatest whole among all three physical packets.
This includes the hand proof's failed pair-atom gate and reassignment. -/
theorem native_scalar_pair_market
    {v : Valuation} (hn : Nonnegative v) (x y : Good)
    (hx0 : Favorite v 0 x) (hx1 : Favorite v 1 x) (hy3 : Favorite v 3 y)
    (U V P : Finset Good)
    (hc : Complete (![U,V,P,{y}] : Agent → Finset Good))
    (hP : P.card ≤ 2) (hpayP : v 1 x ≤ value v 1 P)
    (hpayU : v 0 x ≤ value v 0 U) (hpayV : v 0 x ≤ value v 0 V)
    (hscalar : ScalarIsEFX v 0 U V)
    (hmax : v 1 x ≤ max (value v 1 U) (value v 1 V))
    (h1U : HeadBound v 1 U (v 1 x)) (h1V : HeadBound v 1 V (v 1 x))
    (h3U : HeadBound v 3 U (v 3 y)) (h3V : HeadBound v 3 V (v 3 y)) :
    HasCompleteEFX v := by
  have h0UP : Buys v 0 U P := buys_pair_from_native_floor hn 0 x hx0 hP hpayU
  have h0VP : Buys v 0 V P := buys_pair_from_native_floor hn 0 x hx0 hP hpayV
  have h1PU : Buys v 1 P U := fun g hg => (h1U g hg).trans hpayP
  have h1PV : Buys v 1 P V := fun g hg => (h1V g hg).trans hpayP
  apply three_packet_market hn U V P y hc
  · exact Or.inl ⟨h0VP,hscalar.1,h1PV,h1PU⟩
  · exact Or.inl ⟨h0UP,hscalar.2,h1PU,h1PV⟩
  · by_cases huv : value v 1 U ≤ value v 1 V
    · have hfloor : v 1 x ≤ value v 1 V := by simpa [max_eq_right huv] using hmax
      exact Or.inl ⟨hscalar.2,h0UP,buys_of_whole_le hn 1 huv,
        buys_pair_from_native_floor hn 1 x hx1 hP hfloor⟩
    · have hvu : value v 1 V ≤ value v 1 U := (lt_of_not_ge huv).le
      have hfloor : v 1 x ≤ value v 1 U := by simpa [max_eq_left hvu] using hmax
      exact Or.inr ⟨hscalar.1,h0VP,buys_of_whole_le hn 1 hvu,
        buys_pair_from_native_floor hn 1 x hx1 hP hfloor⟩
  · exact h3U
  · exact h3V
  · exact small_bundle_head_le_favorite v hn 3 y hy3 P hP

/-- The literal 4/2/2/1 stock for a paid pure quartet and a disjoint
same-clan pair. The seventh pure good is moved onto the physical x anchor. -/
theorem paid_four_pair_stock
    {x y : Good} (hxy : x ≠ y) {U P : Finset Good}
    (hU : U ⊆ pureGoods x y) (hP : P ⊆ pureGoods x y)
    (hUc : U.card = 4) (hPc : P.card = 2) (hd : Disjoint U P) :
    ∃ w : Good, w ∈ pureGoods x y ∧ w ∉ U ∧ w ∉ P ∧
      Complete (![U,{w,x},P,{y}] : Agent → Finset Good) := by
  classical
  let R := pureGoods x y \ (U ∪ P)
  have hUP : U ∪ P ⊆ pureGoods x y := Finset.union_subset hU hP
  have hR : R.card = 1 := by
    rw [Finset.card_sdiff_of_subset hUP,pureGoods_card hxy,
      Finset.card_union_of_disjoint hd,hUc,hPc]
  obtain ⟨w,hw⟩ := Finset.card_eq_one.mp hR
  have hwR : w ∈ R := by rw [hw]; simp
  have hwL := (Finset.mem_sdiff.mp hwR).1
  have hwu : w ∉ U := fun hh => (Finset.mem_sdiff.mp hwR).2 (Finset.mem_union_left _ hh)
  have hwp : w ∉ P := fun hh => (Finset.mem_sdiff.mp hwR).2 (Finset.mem_union_right _ hh)
  have hs : ScalarStock (pureGoods x y) U (insert w P) := by
    constructor
    · apply Finset.disjoint_left.mpr
      intro g hgU hgP
      rcases Finset.mem_insert.mp hgP with rfl | hgP
      · exact hwu hgU
      · exact Finset.disjoint_left.mp hd hgU hgP
    · ext g
      constructor
      · intro hg
        rcases Finset.mem_union.mp hg with hgU | hgP
        · exact hU hgU
        · rcases Finset.mem_insert.mp hgP with rfl | hgP
          · exact hwL
          · exact hP hgP
      · intro hg
        by_cases hgU : g ∈ U
        · exact Finset.mem_union_left _ hgU
        by_cases hgP : g ∈ P
        · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hgP)
        have hgR : g ∈ R := Finset.mem_sdiff.mpr
          ⟨hg,fun hh => (Finset.mem_union.mp hh).elim hgU hgP⟩
        have hgw : g = w := by simpa [hw] using hgR
        exact Finset.mem_union_right _ (Finset.mem_insert.mpr (Or.inl hgw))
  have hbase := pure_partition_complete hxy hs
  have hmoved := complete_move_middle_atom (complete_swap_first hbase)
    (Finset.mem_insert_self w P)
  refine ⟨w,hwL,hwu,hwp,?_⟩
  simpa [hwp] using hmoved

/-- Complete same-clan paid quartet plus a disjoint paid pair under native
quartet-head caps. This is the entire quartet market after the hand route
has established its global pure-three cap, including its failed atom gate. -/
theorem same_clan_paid_four_pair
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    (U P : Finset Good)
    (hU : U ⊆ pureGoods x y) (hP : P ⊆ pureGoods x y)
    (hUc : U.card = 4) (hPc : P.card = 2) (hd : Disjoint U P)
    (hpayU : v 0 x ≤ value v 0 U) (hpayP : v 1 x ≤ value v 1 P)
    (hcaps : ∀ i g, g ∈ U →
      value v i (U.erase g) ≤ v i (twoClanAnchors x y i)) :
    HasCompleteEFX v := by
  obtain ⟨w,hwL,hwu,hwp,hstock⟩ := paid_four_pair_stock hxy hU hP hUc hPc hd
  have hwx : w ≠ x := (mem_pureGoods.mp hwL).1
  let N : Finset Good := {w,x}
  have hNc : N.card ≤ 2 := by simp [N,hwx]
  have hNfloor (i : Agent) : v i x ≤ value v i N := by
    have he : value v i N = v i w + v i x := by simp [N,value,hwx]
    rw [he]
    linarith [hn i w]
  have hscalar : ScalarIsEFX v 0 U N := by
    constructor
    · intro g hg
      exact (hcaps 0 g hg).trans (hNfloor 0)
    · intro g hg
      exact (small_bundle_head_le_favorite v hn 0 x (hp 0) N hNc g hg).trans hpayU
  apply native_scalar_pair_market hn x y (hp 0) (hp 1) (hp 3)
    U N P hstock (by omega) hpayP hpayU (hNfloor 0) hscalar
  · exact (hNfloor 1).trans (le_max_right _ _)
  · exact hcaps 1
  · exact small_bundle_head_le_favorite v hn 1 x (hp 1) N hNc
  · exact hcaps 3
  · exact small_bundle_head_le_favorite v hn 3 y (hp 3) N hNc

end Pro22TwoClans

