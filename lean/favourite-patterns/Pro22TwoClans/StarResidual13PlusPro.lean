import Pro22TwoClans.StarResidualInterfaceAstra
import Pro22TwoClans.SharedStarLargeCutter
import Pro22TwoClans.DisjointStarCrossStockAstra

/-!
# Star A: a singleton native leaf market versus at least three leaves

SOURCE-ONLY: the proof bodies below have not been elaborated by Lean.
Target: Lean 4.36.0; Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
Repository base: ed751d8c30a86b36077e87cc61cfd58cd191fbd1.

Hand route: two-clans-empty-opposite-singleton-large-star.md, together
with two-clans-empty-opposite-disjoint-multi-star.md, its High/Thin gates,
and the complementary-five-bag part of the outside-four endgame.

Rows 0 and 1 are the occupied clan throughout the construction. Row 0
has at least three actual native paid leaves; row 1 has one. The generic
NativeOrder markets change packet ownership in those fixed rows, without
transporting the valuation. Only the public export uses cutterOrder.
Every stock and HeadBound concerns literal physical goods, including
observer-zero deletions. Greatest-set arguments work for every maximizing
choice, hence also for the inherited fixed physical tie order.

The crossed-return entrance is checked against the actual raw reserve,
not just native funding. The weaker sentence in the manuscript would
miss the head exposed by deleting the spare: at the singleton row,
x=20, r=12, q=10, a=b=p=7, z=w=0 gives T=21 >= x but r+q=22.
The two distinct physical spares have price zero in this example. The
corrected return test T >= r+q uses the same displayed allocation; its
complement T <= r+q feeds the same failed-Thin crossed recut. The mirror
is identical. No manuscript or shared source is changed here.

Construction dependencies beyond elementary value/set arithmetic:
* native paid-support definitions, PureCap, TopPhysicalSubset;
* three_packet_market, two_offer_pair_market,
  left_fixed_two_offer_market and their literal stock/receipt lemmas;
* pure_triple_pair_spares and complete_native_funded_one_bank;
* opposite_paid_clean_triple_complete;
* same_clan_paid_four_pair_at and complete_two_funded_banks;
* paid_pair_clean_five_complete_or_dominant;
* cutterOrder support/native transport and unpermute_rows_complete_efx.

The High/Thin tests, exceptional menus, outside-three cap and final
outside-four replacement are discharged below. The public export has
neither a scalar-construction parameter nor an allocation callback.
The final two commands request the actual axiom audit when replayed;
no output from those commands is claimed by this source-only checkpoint.
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

namespace StarResidual13Plus

/-- The normalized singleton-versus-large common-hub market. Row 0 has
at least three native paid leaves and row 1 exactly one. The opposite
clan caps every physical pure pair, including observer-zero atoms. -/
structure Context (v : Valuation) (x y r : Good) : Prop where
  nonnegative : Nonnegative v
  distinct : x ≠ y
  favorite : ∀ i, Favorite v i (twoClanAnchors x y i)
  hub_pure : r ∈ pureGoods x y
  star : ∀ P ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y), r ∈ P
  foreign_pairs : ∀ i : Agent, i = 2 ∨ i = 3 →
    ∀ P : Finset Good, P ⊆ pureGoods x y → P.card ≤ 2 → value v i P ≤ v i y
  disjoint : Disjoint (starLeaves v x y r 0) (starLeaves v x y r 1)
  many : 3 ≤ (starLeaves v x y r 0).card
  singleton : (starLeaves v x y r 1).card = 1
  no_dominant : ∀ a b, ¬ DominantMarks v x y a b

end StarResidual13Plus
end Pro22TwoClans

/-! ## Fixed-row packet markets -/

namespace Pro22TwoClans.StarResidual13Plus

open EFXThirdMethod.Foundation EFXFourThird

def NativeOrder (i j : Agent) : Prop :=
  (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)

theorem NativeOrder.left_native {i j : Agent} (h : NativeOrder i j)
    (x y : Good) : twoClanAnchors x y i = x := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl

theorem NativeOrder.right_native {i j : Agent} (h : NativeOrder i j)
    (x y : Good) : twoClanAnchors x y j = x := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl

theorem NativeOrder.left_favorite {v : Valuation} {x y : Good}
    {i j : Agent} (h : NativeOrder i j)
    (hp : ∀ k, Favorite v k (twoClanAnchors x y k)) : Favorite v i x := by
  simpa only [h.left_native x y] using hp i

theorem NativeOrder.right_favorite {v : Valuation} {x y : Good}
    {i j : Agent} (h : NativeOrder i j)
    (hp : ∀ k, Favorite v k (twoClanAnchors x y k)) : Favorite v j x := by
  simpa only [h.right_native x y] using hp j

def MarketOwnersAt (v : Valuation) (i j : Agent) (A B C : Finset Good) : Prop :=
  (Buys v i A B ∧ Buys v i A C ∧ Buys v j B A ∧ Buys v j B C) ∨
  (Buys v i B A ∧ Buys v i B C ∧ Buys v j A B ∧ Buys v j A C)

theorem MarketOwnersAt.to_fixed {v : Valuation} {i j : Agent}
    (hij : NativeOrder i j) {A B C : Finset Good}
    (h : MarketOwnersAt v i j A B C) : MarketOwners v A B C := by
  rcases hij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact h
  · rcases h with ⟨hAB,hAC,hBA,hBC⟩ | ⟨hBA,hBC,hAB,hAC⟩
    · exact Or.inr ⟨hBA,hBC,hAB,hAC⟩
    · exact Or.inl ⟨hAB,hAC,hBA,hBC⟩

theorem three_packet_market_at
    {v : Valuation} (hn : Nonnegative v) {i j : Agent} (hij : NativeOrder i j)
    (P Q N : Finset Good) (y : Good)
    (hc : Complete (![P,Q,N,{y}] : Agent → Finset Good))
    (hP : MarketOwnersAt v i j Q N P)
    (hQ : MarketOwnersAt v i j P N Q)
    (hN : MarketOwnersAt v i j P Q N)
    (hDP : HeadBound v 3 P (v 3 y)) (hDQ : HeadBound v 3 Q (v 3 y))
    (hDN : HeadBound v 3 N (v 3 y)) : HasCompleteEFX v :=
  three_packet_market hn P Q N y hc (MarketOwnersAt.to_fixed hij hP)
    (MarketOwnersAt.to_fixed hij hQ) (MarketOwnersAt.to_fixed hij hN) hDP hDQ hDN

theorem raw_bank_market_at
    {v : Valuation} (hn : Nonnegative v) {i j : Agent} (hij : NativeOrder i j)
    (P Q N : Finset Good) (y : Good)
    (hc : Complete (![P,Q,N,{y}] : Agent → Finset Good))
    (hPQ : Buys v i P Q) (hPN : Buys v i P N) (hNP : Buys v i N P)
    (hQN : Buys v j Q N) (hNQ : Buys v j N Q)
    (hQP : Buys v j Q P) (hNP' : Buys v j N P)
    (hDP : HeadBound v 3 P (v 3 y)) (hDQ : HeadBound v 3 Q (v 3 y))
    (hDN : HeadBound v 3 N (v 3 y)) : HasCompleteEFX v := by
  apply three_packet_market_at hn hij P Q N y hc
  · by_cases hiNQ : Buys v i N Q
    · exact Or.inr ⟨hiNQ,hNP,hQN,hQP⟩
    · have hNQwhole := (failed_head_strict_whole hn hiNQ).le
      exact Or.inl ⟨buys_of_whole_le hn i hNQwhole,
        buys_mono_receipt hNP hNQwhole,hNQ,hNP'⟩
  · exact Or.inl ⟨hPN,hPQ,hNP',hNQ⟩
  · exact Or.inl ⟨hPQ,hPN,hQP,hQN⟩
  · exact hDP
  · exact hDQ
  · exact hDN

theorem scalar_pair_market_at
    {v : Valuation} (hn : Nonnegative v) {i j : Agent} (hij : NativeOrder i j)
    (x y : Good) (hxi : Favorite v i x) (hxj : Favorite v j x)
    (hy3 : Favorite v 3 y) (U V P : Finset Good)
    (hc : Complete (![U,V,P,{y}] : Agent → Finset Good))
    (hPc : P.card ≤ 2)
    (hUi : v i x ≤ value v i U) (hVi : v i x ≤ value v i V)
    (hscalar : ScalarIsEFX v i U V)
    (hmax : v j x ≤ max (value v j U) (value v j V))
    (hjPU : Buys v j P U) (hjPV : Buys v j P V)
    (hDU : HeadBound v 3 U (v 3 y)) (hDV : HeadBound v 3 V (v 3 y)) :
    HasCompleteEFX v := by
  have hiUP := buys_pair_from_native_floor hn i x hxi hPc hUi
  have hiVP := buys_pair_from_native_floor hn i x hxi hPc hVi
  apply three_packet_market_at hn hij U V P y hc
  · exact Or.inl ⟨hiVP,hscalar.1,hjPV,hjPU⟩
  · exact Or.inl ⟨hiUP,hscalar.2,hjPU,hjPV⟩
  · by_cases huv : value v j U ≤ value v j V
    · have hfloor : v j x ≤ value v j V := by simpa [max_eq_right huv] using hmax
      exact Or.inl ⟨hscalar.2,hiUP,buys_of_whole_le hn j huv,
        buys_pair_from_native_floor hn j x hxj hPc hfloor⟩
    · have hvu : value v j V ≤ value v j U := (lt_of_not_ge huv).le
      have hfloor : v j x ≤ value v j U := by simpa [max_eq_left hvu] using hmax
      exact Or.inr ⟨hscalar.1,hiVP,buys_of_whole_le hn j hvu,
        buys_pair_from_native_floor hn j x hxj hPc hfloor⟩
  · exact hDU
  · exact hDV
  · exact small_bundle_head_le_favorite v hn 3 y hy3 P hPc

structure OrientedTripleStock (v : Valuation) (i j : Agent) (x y : Good)
    (T E : Finset Good) (u w : Good) : Prop where
  order : NativeOrder i j
  nonnegative : Nonnegative v
  distinct : x ≠ y
  favorite : ∀ i, Favorite v i (twoClanAnchors x y i)
  triple_card : T.card = 3
  pair_card : E.card = 2
  pads_ne : u ≠ w
  left_free : u ∉ E
  right_free : w ∉ E
  stock : ScalarStock (pureGoods x y) T (insert u (insert w E))
  triple_funded : v i x ≤ value v i T
  pair_funded : v j x ≤ value v j E
  triple_heads : ∀ i, HeadBound v i T (v i (twoClanAnchors x y i))
  spare_pair : ∀ i, value v i ({u,w} : Finset Good) ≤ v i (twoClanAnchors x y i)

namespace OrientedTripleStock

variable {v : Valuation} {i j : Agent} {x y : Good} {T E : Finset Good} {u w : Good}

theorem left_favorite (h : OrientedTripleStock v i j x y T E u w) :
    Favorite v i x := h.order.left_favorite h.favorite

theorem right_favorite (h : OrientedTripleStock v i j x y T E u w) :
    Favorite v j x := h.order.right_favorite h.favorite

theorem left_heads (h : OrientedTripleStock v i j x y T E u w) :
    HeadBound v i T (v i x) := by
  simpa only [h.order.left_native x y] using h.triple_heads i

theorem right_heads (h : OrientedTripleStock v i j x y T E u w) :
    HeadBound v j T (v j x) := by
  simpa only [h.order.right_native x y] using h.triple_heads j

theorem left_spare (h : OrientedTripleStock v i j x y T E u w) :
    value v i ({u,w} : Finset Good) ≤ v i x := by
  simpa only [h.order.left_native x y] using h.spare_pair i

theorem right_spare (h : OrientedTripleStock v i j x y T E u w) :
    value v j ({u,w} : Finset Good) ≤ v j x := by
  simpa only [h.order.right_native x y] using h.spare_pair j

theorem swapPads (h : OrientedTripleStock v i j x y T E u w) :
    OrientedTripleStock v i j x y T E w u := by
  refine ⟨h.order,h.nonnegative,h.distinct,h.favorite,h.triple_card,h.pair_card,
    h.pads_ne.symm,h.right_free,h.left_free,?_,h.triple_funded,h.pair_funded,
    h.triple_heads,?_⟩
  · simpa [Finset.insert_comm] using h.stock
  · simpa [Finset.pair_comm] using h.spare_pair

theorem left_pure (h : OrientedTripleStock v i j x y T E u w) : u ∈ pureGoods x y :=
  h.stock.right_subset (Finset.mem_insert_self _ _)

theorem right_pure (h : OrientedTripleStock v i j x y T E u w) : w ∈ pureGoods x y :=
  h.stock.right_subset (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))

theorem native_pad_floor (h : OrientedTripleStock v i j x y T E u w) (k : Agent) :
    v k x ≤ value v k ({u,x} : Finset Good) :=
  Finset.single_le_sum (fun g _ => h.nonnegative k g) (by simp)

theorem pad_stock (h : OrientedTripleStock v i j x y T E u w) :
    Complete (![T,insert w E,{u,x},{y}] : Agent → Finset Good) := by
  have hh := complete_cycle_three (pure_partition_complete h.distinct h.stock)
  have hm := complete_move_second_to_third hh (Finset.mem_insert_self u (insert w E))
  have hu : u ∉ insert w E := by simp [h.pads_ne,h.left_free]
  simpa only [Finset.erase_insert hu] using hm

theorem foreign_stock (h : OrientedTripleStock v i j x y T E u w) :
    Complete (![T,E,{u,x},{w,y}] : Agent → Finset Good) := by
  have hm := complete_move_second_to_fourth h.pad_stock (Finset.mem_insert_self w E)
  simpa only [Finset.erase_insert h.right_free] using hm

theorem native_three_stock (h : OrientedTripleStock v i j x y T E u w) :
    Complete (![T,E,insert x ({u,w} : Finset Good),{y}] : Agent → Finset Good) := by
  have hm := complete_move_second_to_third h.pad_stock (Finset.mem_insert_self w E)
  have he : insert w ({u,x} : Finset Good) = insert x ({u,w} : Finset Good) := by
    ext g
    simp [or_assoc,or_left_comm,or_comm]
  simpa only [Finset.erase_insert h.right_free,he] using hm

theorem wide_stock (h : OrientedTripleStock v i j x y T E u w) :
    Complete (![insert w T,E,{u,x},{y}] : Agent → Finset Good) := by
  have hm := complete_move_second_to_first h.pad_stock (Finset.mem_insert_self w E)
  simpa only [Finset.erase_insert h.right_free] using hm

theorem foreign_funded (h : OrientedTripleStock v i j x y T E u w)
    (hpaid : v 3 y ≤ value v 3 ({u,x} : Finset Good)) : HasCompleteEFX v := by
  rcases h.order with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · let X : Agent → Finset Good := ![T,E,{w,y},{u,x}]
    apply complete_native_funded_one_bank h.nonnegative h.favorite X
      (complete_swap_last h.foreign_stock) T
    · intro k
      fin_cases k
      · exact h.triple_funded
      · exact h.pair_funded
      · exact Finset.single_le_sum (fun g _ => h.nonnegative 2 g) (by simp [X])
      · exact hpaid
    · intro k
      fin_cases k
      · exact Or.inl rfl
      · exact Or.inr h.pair_card.le
      · exact Or.inr (by simp [X,(mem_pureGoods.mp h.right_pure).2])
      · exact Or.inr (by simp [X,(mem_pureGoods.mp h.left_pure).1])
    · exact h.triple_heads
  · let X : Agent → Finset Good := ![E,T,{w,y},{u,x}]
    apply complete_native_funded_one_bank h.nonnegative h.favorite X
      (complete_swap_first (complete_swap_last h.foreign_stock)) T
    · intro k
      fin_cases k
      · exact h.pair_funded
      · exact h.triple_funded
      · exact Finset.single_le_sum (fun g _ => h.nonnegative 2 g) (by simp [X])
      · exact hpaid
    · intro k
      fin_cases k
      · exact Or.inr h.pair_card.le
      · exact Or.inl rfl
      · exact Or.inr (by simp [X,(mem_pureGoods.mp h.right_pure).2])
      · exact Or.inr (by simp [X,(mem_pureGoods.mp h.left_pure).1])
    · exact h.triple_heads

/-- A paid-pair surplus is covered by the mate's dearer physical spare.
The cutter need only buy the actual padded-pair heads from its funded
triple. If the padded pair also funds the cutter, the chooser changes which
native row takes it; otherwise its whole is below that native floor. -/
theorem padding_complete (h : OrientedTripleStock v i j x y T E u w)
    (hmargin : value v j E ≤ v j x + v j u)
    (horder : v j w ≤ v j u)
    (hQ0 : HeadBound v i (insert w E) (value v i T))
    (hQ3 : HeadBound v 3 (insert w E) (v 3 y)) : HasCompleteEFX v := by
  let N : Finset Good := {u,x}
  let Q := insert w E
  have hNcard : N.card ≤ 2 := by simp [N,(mem_pureGoods.mp h.left_pure).1]
  have hNfloor (i : Agent) : v i x ≤ value v i N := h.native_pad_floor i
  have hNprice : value v j N = v j x + v j u := by
    simp [N,value,(mem_pureGoods.mp h.left_pure).1,add_comm]
  have hQfloor : v j x ≤ value v j Q :=
    h.pair_funded.trans (value_subset_monotone h.nonnegative j (Finset.subset_insert _ _))
  have hNQ1 : Buys v j N Q := by
    apply head_insert_pair_le j h.pair_card w h.right_free _
    · simpa only [hNprice] using hmargin
    · intro t ht
      rw [hNprice]
      linarith [h.right_favorite t]
  have hN0 (R : Finset Good) (hr : v i x ≤ value v i R) : Buys v i R N :=
    buys_pair_from_native_floor h.nonnegative i x (h.left_favorite) hNcard hr
  have hN1 (R : Finset Good) (hr : v j x ≤ value v j R) : Buys v j R N :=
    buys_pair_from_native_floor h.nonnegative j x (h.right_favorite) hNcard hr
  apply three_packet_market_at h.nonnegative h.order T Q N y h.pad_stock
  · by_cases hQnative : v i x ≤ value v i Q
    · exact Or.inl ⟨hN0 Q hQnative,
        fun g hg => (h.left_heads g hg).trans hQnative,
        hNQ1,fun g hg => (h.right_heads g hg).trans (hNfloor j)⟩
    · exact Or.inr ⟨buys_of_whole_le h.nonnegative i
          ((lt_of_not_ge hQnative).le.trans (hNfloor i)),
        fun g hg => (h.left_heads g hg).trans (hNfloor i),
        hN1 Q hQfloor,fun g hg => (h.right_heads g hg).trans hQfloor⟩
  · exact Or.inl ⟨hN0 T h.triple_funded,hQ0,
      fun g hg => (h.right_heads g hg).trans (hNfloor j),hNQ1⟩
  · exact Or.inl ⟨hQ0,hN0 T h.triple_funded,
      fun g hg => (h.right_heads g hg).trans hQfloor,hN1 Q hQfloor⟩
  · exact h.triple_heads 3
  · exact hQ3
  · exact small_bundle_head_le_favorite v h.nonnegative 3 y (h.favorite 3) N hNcard

theorem native_three_complete (h : OrientedTripleStock v i j x y T E u w)
    (h0 : ∀ s ∈ ({u,w} : Finset Good), v i x + v i s ≤ value v i T)
    (h1 : ∀ s ∈ ({u,w} : Finset Good), v j x + v j s ≤ value v j E)
    (h3 : ∀ s ∈ ({u,w} : Finset Good), v 3 x + v 3 s ≤ v 3 y) :
    HasCompleteEFX v := by
  let N := insert x ({u,w} : Finset Good)
  have hc : ({u,w} : Finset Good).card = 2 := by simp [h.pads_ne]
  have hx : x ∉ ({u,w} : Finset Good) := by
    simp [(mem_pureGoods.mp h.left_pure).1.symm,(mem_pureGoods.mp h.right_pure).1.symm]
  have hN0 : Buys v i T N := head_insert_pair_le i hc x hx _
    ((h.left_spare).trans h.triple_funded) h0
  have hN1 : Buys v j E N := head_insert_pair_le j hc x hx _
    ((h.right_spare).trans h.pair_funded) h1
  have hN3 : HeadBound v 3 N (v 3 y) := head_insert_pair_le 3 hc x hx _
    (h.spare_pair 3) h3
  have hNfloor (i : Agent) : v i x ≤ value v i N :=
    Finset.single_le_sum (fun g _ => h.nonnegative i g) (Finset.mem_insert_self _ _)
  have hE0 (R : Finset Good) (hr : v i x ≤ value v i R) : Buys v i R E :=
    buys_pair_from_native_floor h.nonnegative i x (h.left_favorite) h.pair_card.le hr
  have hE1 (R : Finset Good) (hr : v j x ≤ value v j R) : Buys v j R E :=
    buys_pair_from_native_floor h.nonnegative j x (h.right_favorite) h.pair_card.le hr
  apply three_packet_market_at h.nonnegative h.order T E N y h.native_three_stock
  · exact Or.inr ⟨hE0 N (hNfloor i),
      fun g hg => (h.left_heads g hg).trans (hNfloor i),
      hN1,fun g hg => (h.right_heads g hg).trans h.pair_funded⟩
  · exact Or.inl ⟨hN0,hE0 T h.triple_funded,
      fun g hg => (h.right_heads g hg).trans (hNfloor j),hE1 N (hNfloor j)⟩
  · exact Or.inl ⟨hE0 T h.triple_funded,hN0,
      fun g hg => (h.right_heads g hg).trans h.pair_funded,hN1⟩
  · exact h.triple_heads 3
  · exact small_bundle_head_le_favorite v h.nonnegative 3 y (h.favorite 3) E h.pair_card.le
  · exact hN3

/-- Thin width uses the mate's actual paid-pair receipt; it does not
silently strengthen that receipt to a native head cap. -/
theorem thin_complete (h : OrientedTripleStock v i j x y T E u w)
    (hthin : value v i T ≤ v i x + v i u)
    (hwidth : HeadBound v i (insert w T) (value v i T))
    (h1 : HeadBound v j (insert w T) (value v j E))
    (h3 : HeadBound v 3 (insert w T) (v 3 y)) : HasCompleteEFX v := by
  let N : Finset Good := {u,x}
  let W := insert w T
  have hNc : N.card ≤ 2 := by simp [N,(mem_pureGoods.mp h.left_pure).1]
  have hNfloor (i : Agent) : v i x ≤ value v i N := h.native_pad_floor i
  have hWfloor : v i x ≤ value v i W :=
    h.triple_funded.trans (value_subset_monotone h.nonnegative i (Finset.subset_insert _ _))
  have hNprice : value v i N = v i x + v i u := by
    simp [N,value,(mem_pureGoods.mp h.left_pure).1,add_comm]
  have hscalar : ScalarIsEFX v i W N := by
    constructor
    · intro g hg
      exact (hwidth g hg).trans (by simpa only [hNprice] using hthin)
    · exact buys_pair_from_native_floor h.nonnegative i x (h.left_favorite) hNc hWfloor
  apply scalar_pair_market_at h.nonnegative h.order x y
    (h.left_favorite) (h.right_favorite) (h.favorite 3) W N E
    (complete_swap_middle h.wide_stock) h.pair_card.le hWfloor (hNfloor i) hscalar
  · exact (hNfloor j).trans (le_max_right _ _)
  · exact h1
  · exact buys_pair_from_native_floor h.nonnegative j x (h.right_favorite) hNc h.pair_funded
  · exact h3
  · exact small_bundle_head_le_favorite v h.nonnegative 3 y (h.favorite 3) N hNc

/-- High funding needs no market-size or triangle hypothesis: the funded
triple buys the raw pair and every native-plus-spare mixed head. -/
theorem high_funding_complete (h : OrientedTripleStock v i j x y T E u w)
    (hraw : value v i E ≤ value v i T)
    (hmargin : ∀ s ∈ ({u,w} : Finset Good), v i x + v i s ≤ value v i T)
    (hY : ∀ s ∈ ({u,w} : Finset Good), HeadBound v 3 (insert s E) (v 3 y)) :
    HasCompleteEFX v := by
  classical
  by_cases hu3 : v 3 y ≤ value v 3 ({u,x} : Finset Good)
  · exact h.foreign_funded hu3
  by_cases hw3 : v 3 y ≤ value v 3 ({w,x} : Finset Good)
  · exact h.swapPads.foreign_funded hw3
  have hQ0 (s : Good) (hs : s ∈ ({u,w} : Finset Good)) :
      HeadBound v i (insert s E) (value v i T) := by
    have hsE : s ∉ E := by
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact h.left_free
      · exact (Finset.mem_singleton.mp hs).symm ▸ h.right_free
    apply head_insert_pair_le i h.pair_card s hsE _ hraw
    intro t ht
    linarith [h.left_favorite t,hmargin s hs]
  by_cases huv : v j w ≤ v j u
  · by_cases hpay : value v j E ≤ v j x + v j u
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
  · have hwu : v j u ≤ v j w := (lt_of_not_ge huv).le
    by_cases hpay : value v j E ≤ v j x + v j w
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

end OrientedTripleStock

/-- The stock is obtained from the same literal seven-good partition;
only its two native funding rows vary with the cutter orientation. -/
theorem exists_oriented_triple_stock
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ k, Favorite v k (twoClanAnchors x y k))
    {i j : Agent} (hij : NativeOrder i j) {T E : Finset Good}
    (hT : T ⊆ pureGoods x y \ E) (hTc : T.card = 3)
    (hE : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) j E)
    (hpay : v i x ≤ value v i T)
    (hcaps : PureCap v (twoClanAnchors x y) (pureGoods x y \ E) 2) :
    ∃ u w, OrientedTripleStock v i j x y T E u w := by
  have hTL : T ⊆ pureGoods x y := fun _ hg => (Finset.mem_sdiff.mp (hT hg)).1
  have hd : Disjoint T E := Finset.disjoint_left.mpr
    (fun g hg he => (Finset.mem_sdiff.mp (hT hg)).2 he)
  obtain ⟨u,w,huw,huE,hwE,hs⟩ := pure_triple_pair_spares hxy hTL hE.1 hTc hE.2.1 hd
  refine ⟨u,w,hij,hn,hxy,hp,hTc,hE.2.1,huw,huE,hwE,hs,hpay,?_,?_,?_⟩
  · simpa only [hij.right_native x y] using hE.2.2
  · intro k
    exact hcaps.head k T hT hTc.le
  · intro k
    apply hcaps k {u,w}
    · intro g hg
      rcases Finset.mem_insert.mp hg with rfl | hg
      · exact Finset.mem_sdiff.mpr ⟨hs.right_subset (Finset.mem_insert_self _ _),huE⟩
      · have he : g = w := Finset.mem_singleton.mp hg
        subst g
        exact Finset.mem_sdiff.mpr
          ⟨hs.right_subset (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),hwE⟩
    · simp [huw]

end Pro22TwoClans.StarResidual13Plus

/-! ## Exact native paid-leaf geometry -/

namespace Pro22TwoClans
open EFXThirdMethod.Foundation EFXFourThird
namespace StarResidual13Plus
namespace Context

variable {v : Valuation} {x y r : Good}

theorem outside_card (h : Context v x y r) :
    (starOutside x y r).card = 6 := by
  rw [starOutside,Finset.card_erase_of_mem h.hub_pure,pureGoods_card h.distinct]

theorem intersect (h : Context v x y r) :
    ∀ P ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y),
    ∀ Q ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y),
      ∃ g, g ∈ P ∧ g ∈ Q :=
  fun P hP Q hQ => ⟨r,h.star P hP,h.star Q hQ⟩

theorem leaves_subset (h : Context v x y r) (i : Agent) :
    starLeaves v x y r i ⊆ starOutside x y r := by
  intro a ha
  obtain ⟨haL,har,_⟩ := mem_starLeaves.mp ha
  exact Finset.mem_erase.mpr ⟨har,haL⟩

theorem outside_pairs (h : Context v x y r) :
    PureCap v (twoClanAnchors x y) (starOutside x y r) 2 := by
  intro i P hP hc
  apply small_unpaid_pure_value h.nonnegative h.favorite i P
    (fun g hg => Finset.mem_of_mem_erase (hP hg)) hc
  intro hp
  have hrP := h.star P (mem_paidSupport.mpr ⟨i,hp⟩)
  exact (Finset.mem_erase.mp (hP hrP)).1 rfl

/-- The strict version is used only for a physical two-set. It is the
negation of weak native payment, and does not remove zero-price goods. -/
theorem outside_pair_lt (h : Context v x y r) (i : Agent)
    (P : Finset Good) (hP : P ⊆ starOutside x y r) (hc : P.card = 2) :
    value v i P < v i (twoClanAnchors x y i) := by
  by_contra! hpay
  have hp : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i P :=
    ⟨fun g hg => Finset.mem_of_mem_erase (hP hg),hc,hpay⟩
  have hrP := h.star P (mem_paidSupport.mpr ⟨i,hp⟩)
  exact (Finset.mem_erase.mp (hP hrP)).1 rfl

theorem unpaid_leaf_pair_lt (h : Context v x y r) (i : Agent)
    {b : Good} (hb : b ∈ starOutside x y r)
    (hnb : b ∉ starLeaves v x y r i) :
    value v i ({r,b} : Finset Good) < v i (twoClanAnchors x y i) := by
  have hbL := Finset.mem_of_mem_erase hb
  have hbr := (Finset.mem_erase.mp hb).1
  by_contra! hpay
  apply hnb
  apply mem_starLeaves.mpr
  refine ⟨hbL,hbr,?_,?_,hpay⟩
  · intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hg
    · exact h.hub_pure
    · exact (Finset.mem_singleton.mp hg).symm ▸ hbL
  · simp [hbr.symm]

/-- An actually paid leaf is strictly dearer than every unpaid leaf at
that same row. No ordering of the hub and the singleton leaf is assumed. -/
theorem paid_gt_unpaid (h : Context v x y r) (i : Agent)
    {a b : Good} (ha : a ∈ starLeaves v x y r i)
    (hb : b ∈ starOutside x y r) (hnb : b ∉ starLeaves v x y r i) :
    v i b < v i a := by
  obtain ⟨_,har,hpaid⟩ := mem_starLeaves.mp ha
  have hbr := (Finset.mem_erase.mp hb).1
  have hlow := h.unpaid_leaf_pair_lt i hb hnb
  have hhigh := hpaid.2.2
  simp only [value,Finset.sum_pair hbr.symm] at hlow
  simp only [value,Finset.sum_pair har.symm] at hhigh
  linarith

/-- Every different outside atom is below the hub at a paid leaf's
actual payer, because its pair with that paid leaf omits the hub. -/
theorem hub_gt_other (h : Context v x y r) (i : Agent)
    {a b : Good} (ha : a ∈ starLeaves v x y r i)
    (hb : b ∈ starOutside x y r) (hab : a ≠ b) : v i b < v i r := by
  have haV := h.leaves_subset i ha
  have hP : ({a,b} : Finset Good) ⊆ starOutside x y r := by
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hg
    · exact haV
    · exact (Finset.mem_singleton.mp hg).symm ▸ hb
  have hlow := h.outside_pair_lt i {a,b} hP (by simp [hab])
  obtain ⟨_,har,hpaid⟩ := mem_starLeaves.mp ha
  have hhigh := hpaid.2.2
  simp only [value,Finset.sum_pair hab] at hlow
  simp only [value,Finset.sum_pair har.symm] at hhigh
  linarith

theorem big_hub_gt (h : Context v x y r) {b : Good}
    (hb : b ∈ starOutside x y r) : v 0 b < v 0 r := by
  have hex : ∃ a, a ∈ starLeaves v x y r 0 ∧ a ≠ b := by
    by_contra! hn
    have hsub : starLeaves v x y r 0 ⊆ ({b} : Finset Good) := by
      intro a ha
      exact Finset.mem_singleton.mpr (hn a ha)
    have hc := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at hc
    have hm := h.many
    omega
  obtain ⟨a,ha,hab⟩ := hex
  exact h.hub_gt_other 0 ha hb hab

theorem singleton_eq (h : Context v x y r) {q : Good}
    (hq : q ∈ starLeaves v x y r 1) : starLeaves v x y r 1 = {q} := by
  obtain ⟨s,hs⟩ := Finset.card_eq_one.mp h.singleton
  have hqs : q = s := by simpa only [hs,Finset.mem_singleton] using hq
  simpa only [hqs] using hs

theorem singleton_leaf (h : Context v x y r) :
    ∃ q, q ∈ starLeaves v x y r 1 ∧ starLeaves v x y r 1 = {q} := by
  obtain ⟨q,hq⟩ := Finset.card_eq_one.mp h.singleton
  exact ⟨q,by rw [hq]; simp,hq⟩

theorem singleton_above (h : Context v x y r) {q b : Good}
    (hq : q ∈ starLeaves v x y r 1) (hb : b ∈ starOutside x y r)
    (hbq : b ≠ q) : v 1 b < v 1 q := by
  apply h.paid_gt_unpaid 1 hq hb
  rw [h.singleton_eq hq]
  simpa only [Finset.mem_singleton] using hbq

theorem singleton_hub_above (h : Context v x y r) {q b : Good}
    (hq : q ∈ starLeaves v x y r 1) (hb : b ∈ starOutside x y r)
    (hbq : b ≠ q) : v 1 b < v 1 r :=
  h.hub_gt_other 1 hq hb hbq.symm

/-- With three paid leaves, an unpaid top-three atom would leave all
three paid leaves inside a physical two-set. The remaining paid exterior
leaf is strictly dearer, contradicting the top-set rank inequality. -/
theorem top_zero_leaves (h : Context v x y r) {T : Finset Good}
    (hT : TopPhysicalSubset v 0 (starOutside x y r) 3 T) :
    T ⊆ starLeaves v x y r 0 := by
  intro a ha
  by_contra hn
  have hex : ∃ q, q ∈ starLeaves v x y r 0 ∧ q ∉ T := by
    by_contra! hinside
    have hsub : starLeaves v x y r 0 ⊆ T.erase a := by
      intro q hq
      refine Finset.mem_erase.mpr ⟨?_,hinside q hq⟩
      intro hqa
      exact hn (hqa ▸ hq)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem ha,hT.card] at hc
    have hm := h.many
    omega
  obtain ⟨q,hq,hqT⟩ := hex
  have hprice := h.paid_gt_unpaid 0 hq (hT.subset ha) hn
  have hrank := hT.rank ha (h.leaves_subset 0 hq) hqT
  linarith

theorem top_one_mem (h : Context v x y r) {q : Good}
    (hq : q ∈ starLeaves v x y r 1) {T : Finset Good}
    (hT : TopPhysicalSubset v 1 (starOutside x y r) 3 T) : q ∈ T := by
  by_contra hqT
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < T.card by rw [hT.card]; decide)
  have haq : a ≠ q := fun he => hqT (he ▸ ha)
  have hprice := h.singleton_above hq (hT.subset ha) haq
  have hrank := hT.rank ha (h.leaves_subset 1 hq) hqT
  linarith

/-- The singleton row's greatest triple contains its private leaf, so
it contains at most two of the other row's paid leaves. -/
theorem large_leaf_outside_top_one (h : Context v x y r) {T : Finset Good}
    (hT : TopPhysicalSubset v 1 (starOutside x y r) 3 T) :
    ∃ a, a ∈ starLeaves v x y r 0 ∧ a ∉ T := by
  obtain ⟨q,hq,_⟩ := h.singleton_leaf
  have hqT := h.top_one_mem hq hT
  by_contra! hinside
  have hsub : starLeaves v x y r 0 ⊆ T.erase q := by
    intro a ha
    refine Finset.mem_erase.mpr ⟨?_,hinside a ha⟩
    intro haq
    exact Finset.disjoint_left.mp h.disjoint (haq ▸ ha) hq
  have hc := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hqT,hT.card] at hc
  have hm := h.many
  omega

theorem leaf_union_card (h : Context v x y r) :
    4 ≤ (starLeaves v x y r 0 ∪ starLeaves v x y r 1).card := by
  rw [Finset.card_union_of_disjoint h.disjoint,h.singleton]
  have hm := h.many
  omega

theorem leaf_outside_three (h : Context v x y r) (T : Finset Good)
    (hc : T.card ≤ 3) :
    ∃ q, q ∈ starLeaves v x y r 0 ∪ starLeaves v x y r 1 ∧ q ∉ T := by
  by_contra! hn
  have hsub : starLeaves v x y r 0 ∪ starLeaves v x y r 1 ⊆ T := hn
  have hc' := Finset.card_le_card hsub
  have hm := h.leaf_union_card
  omega

/-- A foreign-funded outside triple omits a paid leaf because the
disjoint union contains at least four physical labels. Its disjoint paid
hub pair is an actual opposite-clan clean-triple completion. -/
theorem foreign_three (h : Context v x y r) (hno : ¬ HasCompleteEFX v) :
    ∀ i : Agent, i = 2 ∨ i = 3 → ∀ T : Finset Good,
      T ⊆ starOutside x y r → T.card ≤ 3 → value v i T ≤ v i y := by
  intro i hi T hT hc
  have hnati : twoClanAnchors x y i = y := by
    rcases hi with rfl | rfl <;> rfl
  by_cases hs : T.card ≤ 2
  · simpa only [hnati] using h.outside_pairs i T hT hs
  by_contra! hbad
  obtain ⟨q,hq,hqT⟩ := h.leaf_outside_three T hc
  have hex : ∃ j : Agent, (j = 0 ∨ j = 1) ∧ q ∈ starLeaves v x y r j := by
    rcases Finset.mem_union.mp hq with hq | hq
    · exact ⟨0,Or.inl rfl,hq⟩
    · exact ⟨1,Or.inr rfl,hq⟩
  obtain ⟨j,hj,hqj⟩ := hex
  have hnatj : twoClanAnchors x y j = x := by
    rcases hj with rfl | rfl <;> rfl
  obtain ⟨hqL,hqr,hpaid⟩ := mem_starLeaves.mp hqj
  have hclean : T ⊆ pureGoods x y \ ({r,q} : Finset Good) := by
    intro a ha
    have hh := Finset.mem_erase.mp (hT ha)
    refine Finset.mem_sdiff.mpr ⟨hh.2,?_⟩
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro (he | he)
    · exact hh.1 he
    · exact hqT (he ▸ ha)
  apply hno (opposite_paid_clean_triple_complete h.nonnegative h.distinct h.favorite
    (i := i) h.intersect ?_ hpaid ?_ hclean (by omega))
  · simpa only [hnati] using hbad.le
  · rw [hnati,hnatj]
    exact h.distinct.symm

end Context
end StarResidual13Plus
end Pro22TwoClans

/-! ## High/Thin obstruction and the ordinary cutter -/

namespace Pro22TwoClans.StarResidual13Plus
open EFXThirdMethod.Foundation EFXFourThird

namespace Context
variable {v : Valuation} {x y r : Good}

theorem disjoint_native_leaves (h : Context v x y r) {i j : Agent}
    (hij : NativeOrder i j) :
    Disjoint (starLeaves v x y r i) (starLeaves v x y r j) := by
  rcases hij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact h.disjoint
  · exact h.disjoint.symm

theorem other_leaf_unpaid (h : Context v x y r) {i j : Agent}
    (hij : NativeOrder i j) {q : Good} (hq : q ∈ starLeaves v x y r j) :
    value v i ({r,q} : Finset Good) < v i x := by
  have hnot : q ∉ starLeaves v x y r i :=
    fun hh => Finset.disjoint_left.mp (h.disjoint_native_leaves hij) hh hq
  simpa only [hij.left_native x y] using
    h.unpaid_leaf_pair_lt i (h.leaves_subset j hq) hnot

theorem clean_top {i : Agent} {T : Finset Good} {q : Good}
    (hT : TopPhysicalSubset v i (starOutside x y r) 3 T) (hqT : q ∉ T) :
    TopPhysicalSubset v i (pureGoods x y \ ({r,q} : Finset Good)) 3 T := by
  rw [LargeSharedStar.pair_pool]
  refine ⟨?_,hT.card,?_⟩
  · intro a ha
    exact Finset.mem_sdiff.mpr ⟨hT.subset ha,by
      intro hh
      exact hqT ((Finset.mem_singleton.mp hh) ▸ ha)⟩
  · intro U hU hc
    exact hT.greatest U (fun a ha => (Finset.mem_sdiff.mp (hU ha)).1) hc

theorem clean_pair_caps (h : Context v x y r) (q : Good) :
    PureCap v (twoClanAnchors x y) (pureGoods x y \ ({r,q} : Finset Good)) 2 := by
  intro i P hP hc
  apply h.outside_pairs i P ?_ hc
  intro a ha
  have hh := Finset.mem_sdiff.mp (hP ha)
  exact Finset.mem_erase.mpr ⟨fun he => hh.2 (by simp [he]),hh.1⟩

theorem stock_spares {i j : Agent} {T : Finset Good} {q u w : Good}
    (s : OrientedTripleStock v i j x y T {r,q} u w) :
    u ∈ (starOutside x y r \ {q}) \ T ∧
      w ∈ (starOutside x y r \ {q}) \ T := by
  have free (a : Good) (ha : a ∈ ({u,w} : Finset Good)) :
      a ∈ (starOutside x y r \ {q}) \ T := by
    have haL : a ∈ pureGoods x y := by
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact s.left_pure
      · exact (Finset.mem_singleton.mp ha).symm ▸ s.right_pure
    have haE : a ∉ ({r,q} : Finset Good) := by
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact s.left_free
      · exact (Finset.mem_singleton.mp ha).symm ▸ s.right_free
    have haR : a ∈ insert u (insert w ({r,q} : Finset Good)) := by
      rcases Finset.mem_insert.mp ha with rfl | ha
      · simp
      · have he : a = w := Finset.mem_singleton.mp ha
        simp [he]
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
      ⟨Finset.mem_erase.mpr ⟨fun he => haE (by simp [he]),haL⟩,?_⟩,?_⟩
    · intro he
      exact haE (Finset.mem_insert_of_mem he)
    · intro haT
      exact Finset.disjoint_left.mp s.stock.disjoint haT haR
  exact ⟨free u (by simp),free w (by simp)⟩

theorem stock_spare_pair {i j : Agent} {T : Finset Good} {q u w : Good}
    (s : OrientedTripleStock v i j x y T {r,q} u w) :
    (starOutside x y r \ {q}) \ T = ({u,w} : Finset Good) := by
  ext a
  constructor
  · intro ha
    have haV := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ha).1).1
    have haq := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ha).1).2
    have haT := (Finset.mem_sdiff.mp ha).2
    have haL := Finset.mem_of_mem_erase haV
    rw [← s.stock.union_eq] at haL
    rcases Finset.mem_union.mp haL with ht | ht
    · exact False.elim (haT ht)
    rcases Finset.mem_insert.mp ht with rfl | ht
    · simp
    rcases Finset.mem_insert.mp ht with rfl | ht
    · simp
    rcases Finset.mem_insert.mp ht with he | he
    · exact False.elim ((Finset.mem_erase.mp haV).1 he)
    · exact False.elim (haq he)
  · intro ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact (stock_spares s).1
    · exact (Finset.mem_singleton.mp ha).symm ▸ (stock_spares s).2

theorem padded_foreign (h : Context v x y r)
    {i j : Agent} {T : Finset Good} {q u w : Good}
    (s : OrientedTripleStock v i j x y T {r,q} u w) :
    ∀ a ∈ ({u,w} : Finset Good),
      HeadBound v 3 (insert a ({r,q} : Finset Good)) (v 3 y) := by
  intro a ha g hg
  have haL : a ∈ pureGoods x y := by
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact s.left_pure
    · exact (Finset.mem_singleton.mp ha).symm ▸ s.right_pure
  have haE : a ∉ ({r,q} : Finset Good) := by
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact s.left_free
    · exact (Finset.mem_singleton.mp ha).symm ▸ s.right_free
  apply h.foreign_pairs 3 (by simp) ((insert a ({r,q} : Finset Good)).erase g)
  · intro b hb
    rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hb) with rfl | hb
    · exact haL
    · exact s.stock.right_subset
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hb))
  · rw [Finset.card_erase_of_mem hg,Finset.card_insert_of_notMem haE,s.pair_card]

theorem wide_foreign (h : Context v x y r) (hno : ¬ HasCompleteEFX v)
    {T : Finset Good} (hT : T ⊆ starOutside x y r) (hTc : T.card = 3)
    {w : Good} (hw : w ∈ starOutside x y r) (hwT : w ∉ T) :
    HeadBound v 3 (insert w T) (v 3 y) := by
  intro g hg
  apply h.foreign_three hno 3 (by simp) ((insert w T).erase g)
  · intro b hb
    rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hb) with rfl | hb
    · exact hw
    · exact hT hb
  · rw [Finset.card_erase_of_mem hg,Finset.card_insert_of_notMem hwT,hTc]

/-- Failure of High and Thin with the actual raw reserve. The cheaper
physical spare is retained in the wide packet; no zero-price deletion is
removed from the failed HeadBound. -/
theorem thin_obstruction (h : Context v x y r) (hno : ¬ HasCompleteEFX v)
    {i j : Agent} {T : Finset Good} {q u w : Good}
    (s : OrientedTripleStock v i j x y T {r,q} u w)
    (hT : TopPhysicalSubset v i (starOutside x y r) 3 T)
    (hraw : value v i ({r,q} : Finset Good) ≤ value v i T)
    (horder : v i w ≤ v i u) :
    ¬ HeadBound v j (insert w T) (value v j ({r,q} : Finset Good)) := by
  have hw := (stock_spares s).2
  have hwV := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1).1
  have hwT := (Finset.mem_sdiff.mp hw).2
  have hthin : value v i T ≤ v i x + v i u := by
    by_contra! hhigh
    apply hno (s.high_funding_complete hraw ?_ (h.padded_foreign s))
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hhigh.le
    · have he : a = w := Finset.mem_singleton.mp ha
      subst a
      linarith
  intro hwidth
  exact hno (s.thin_complete hthin (hT.wide_heads hwV hwT) hwidth
    (h.wide_foreign hno hT.subset hT.card hwV hwT))

theorem small_spare_obstruction (h : Context v x y r) (hno : ¬ HasCompleteEFX v)
    {i j : Agent} (hij : NativeOrder i j) {T : Finset Good} {q : Good}
    (hT : TopPhysicalSubset v i (starOutside x y r) 3 T)
    (hpay : v i x ≤ value v i T)
    (hq : q ∈ starLeaves v x y r j) (hqT : q ∉ T) :
    ∃ u w, OrientedTripleStock v i j x y T {r,q} u w ∧
      v i w ≤ v i u ∧
      ¬ HeadBound v j (insert w T) (value v j ({r,q} : Finset Good)) := by
  have hraw := (h.other_leaf_unpaid hij hq).le.trans hpay
  obtain ⟨u,w,s⟩ := exists_oriented_triple_stock h.nonnegative h.distinct h.favorite
    hij (clean_top hT hqT).subset hT.card (mem_starLeaves.mp hq).2.2 hpay
      (h.clean_pair_caps q)
  by_cases ho : v i w ≤ v i u
  · exact ⟨u,w,s,ho,h.thin_obstruction hno s hT hraw ho⟩
  · have ho' := (lt_of_not_ge ho).le
    exact ⟨w,u,s.swapPads,ho',h.thin_obstruction hno s.swapPads hT hraw ho'⟩

theorem opposite_top_above_reserve (h : Context v x y r)
    (hno : ¬ HasCompleteEFX v) {i j : Agent} (hij : NativeOrder i j)
    {T S : Finset Good} {q : Good}
    (hT : TopPhysicalSubset v i (starOutside x y r) 3 T)
    (hS : TopPhysicalSubset v j (starOutside x y r) 3 S)
    (hpay : v i x ≤ value v i T)
    (hq : q ∈ starLeaves v x y r j) (hqT : q ∉ T) :
    value v j ({r,q} : Finset Good) < value v j S := by
  obtain ⟨u,w,s,_,hfail⟩ := h.small_spare_obstruction hno hij hT hpay hq hqT
  have hw := (stock_spares s).2
  have hwV := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1).1
  have hwT := (Finset.mem_sdiff.mp hw).2
  by_contra! hlow
  apply hfail
  intro g hg
  apply (hS.greatest ((insert w T).erase g) ?_ ?_).trans hlow
  · intro b hb
    rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hb) with rfl | hb
    · exact hwV
    · exact hT.subset hb
  · rw [Finset.card_erase_of_mem hg,Finset.card_insert_of_notMem hwT,hT.card]

/-- The exact ordinary cutter from §1. The two native orientations are
handled by assigning packets to the fixed physical rows, not by changing
the valuation. Two exterior mate-paid leaves leave one inside Q after
the greatest exterior atom is moved to the native pair N. -/
theorem ordinary_cutter (h : Context v x y r) {i j : Agent}
    (hij : NativeOrder i j) {T : Finset Good}
    (hT : T ⊆ starOutside x y r) (hTc : T.card = 3)
    (hpay : v i x ≤ value v i T)
    (hraw : ∀ a ∈ starOutside x y r \ T,
      value v i ({r,a} : Finset Good) ≤ value v i T)
    (htwo : 2 ≤ (starLeaves v x y r j \ T).card) : HasCompleteEFX v := by
  classical
  let S := starOutside x y r \ T
  have hSc : S.card = 3 := by
    rw [Finset.card_sdiff_of_subset hT,h.outside_card,hTc]
  obtain ⟨w,hw,hmax⟩ := Finset.exists_max_image S (v j)
    (Finset.card_pos.mp (by omega : 0 < S.card))
  have hwV := (Finset.mem_sdiff.mp hw).1
  have hwT := (Finset.mem_sdiff.mp hw).2
  have hwr := (Finset.mem_erase.mp hwV).1
  have hwL := Finset.mem_of_mem_erase hwV
  have hrS : r ∉ S := fun hr => (Finset.mem_erase.mp (Finset.mem_sdiff.mp hr).1).1 rfl
  let R := S.erase w
  let Q := insert r R
  let N : Finset Good := {w,x}
  have hRc : R.card = 2 := by rw [Finset.card_erase_of_mem hw,hSc]
  have hrR : r ∉ R := fun hh => hrS (Finset.mem_of_mem_erase hh)
  have hRV : R ⊆ starOutside x y r := by
    intro a ha
    exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase ha)).1
  have hRL : R ⊆ pureGoods x y := fun a ha => Finset.mem_of_mem_erase (hRV ha)
  have hQL : Q ⊆ pureGoods x y := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact h.hub_pure
    · exact hRL ha
  have hQc : Q.card = 3 := by rw [Finset.card_insert_of_notMem hrR,hRc]
  have hNc : N.card ≤ 2 := by simp [N,(mem_pureGoods.mp hwL).1]
  have hNfloor (k : Agent) : v k x ≤ value v k N :=
    Finset.single_le_sum (fun g _ => h.nonnegative k g) (by simp [N])
  have hNprice : value v j N = v j x + v j w := by
    simp [N,value,(mem_pureGoods.mp hwL).1,add_comm]
  have hs : ScalarStock (pureGoods x y) T (insert r S) := by
    constructor
    · apply Finset.disjoint_left.mpr
      intro a haT ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact (Finset.mem_erase.mp (hT haT)).1 rfl
      · exact (Finset.mem_sdiff.mp ha).2 haT
    · ext a
      constructor
      · intro ha
        rcases Finset.mem_union.mp ha with ha | ha
        · exact Finset.mem_of_mem_erase (hT ha)
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact h.hub_pure
        · exact Finset.mem_of_mem_erase (Finset.mem_sdiff.mp ha).1
      · intro ha
        by_cases har : a = r
        · simp [har]
        by_cases haT : a ∈ T
        · exact Finset.mem_union_left _ haT
        · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem
            (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨har,ha⟩,haT⟩))
  have hstock : Complete (![T,Q,N,{y}] : Agent → Finset Good) := by
    have hc := complete_move_middle_atom
      (complete_swap_first (pure_partition_complete h.distinct hs))
      (Finset.mem_insert_of_mem hw)
    have he : (insert r S).erase w = Q := by
      ext a
      simp only [Q,R,Finset.mem_erase,Finset.mem_insert]
      constructor
      · rintro ⟨haw,har | haS⟩
        · exact Or.inl har
        · exact Or.inr ⟨haw,haS⟩
      · rintro (har | ⟨haw,haS⟩)
        · subst a
          exact ⟨hwr.symm,Or.inl rfl⟩
        · exact ⟨haw,Or.inr haS⟩
    exact complete_swap_middle (by simpa only [he,N] using hc)
  have hex : ∃ q, q ∈ starLeaves v x y r j \ T ∧ q ≠ w := by
    by_contra! hall
    have hsub : starLeaves v x y r j \ T ⊆ ({w} : Finset Good) := by
      intro q hq
      exact Finset.mem_singleton.mpr (hall q hq)
    have hc := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at hc
    omega
  obtain ⟨q,hq,hqw⟩ := hex
  have hqpaid := (Finset.mem_sdiff.mp hq).1
  have hqR : q ∈ R := Finset.mem_erase.mpr
    ⟨hqw,Finset.mem_sdiff.mpr ⟨h.leaves_subset j hqpaid,(Finset.mem_sdiff.mp hq).2⟩⟩
  have hQfloor : v j x ≤ value v j Q := by
    have hfund : v j x ≤ value v j ({r,q} : Finset Good) := by
      simpa only [hij.right_native x y] using (mem_starLeaves.mp hqpaid).2.2.2.2
    apply hfund.trans (value_subset_monotone h.nonnegative j ?_)
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem ((Finset.mem_singleton.mp ha).symm ▸ hqR)
  have hThead (k : Agent) : HeadBound v k T (v k (twoClanAnchors x y k)) :=
    h.outside_pairs.head k T hT hTc.le
  have hTi : HeadBound v i T (v i x) := by
    simpa only [hij.left_native x y] using hThead i
  have hTj : HeadBound v j T (v j x) := by
    simpa only [hij.right_native x y] using hThead j
  have hQi : Buys v i T Q := by
    apply head_insert_pair_le i hRc r hrR _
    · have hh : value v i R ≤ v i x := by
        simpa only [hij.left_native x y] using h.outside_pairs i R hRV hRc.le
      exact hh.trans hpay
    · intro a ha
      have haS := Finset.mem_of_mem_erase ha
      have har : r ≠ a := (Finset.mem_erase.mp (Finset.mem_sdiff.mp haS).1).1.symm
      simpa only [value,Finset.sum_pair har] using hraw a haS
  have hNQj : Buys v j N Q := by
    apply head_insert_pair_le j hRc r hrR _
    · have hh : value v j R ≤ v j x := by
        simpa only [hij.right_native x y] using h.outside_pairs j R hRV hRc.le
      exact hh.trans (hNfloor j)
    · intro a ha
      have horder := hmax a (Finset.mem_of_mem_erase ha)
      have hrfav := hij.right_favorite h.favorite r
      rw [hNprice]
      linarith
  apply raw_bank_market_at h.nonnegative hij T Q N y hstock hQi
  · exact buys_pair_from_native_floor h.nonnegative i x
      (hij.left_favorite h.favorite) hNc hpay
  · intro g hg
    exact (hTi g hg).trans (hNfloor i)
  · exact buys_pair_from_native_floor h.nonnegative j x
      (hij.right_favorite h.favorite) hNc hQfloor
  · exact hNQj
  · intro g hg
    exact (hTj g hg).trans hQfloor
  · intro g hg
    exact (hTj g hg).trans (hNfloor j)
  · exact hThead 3
  · intro g hg
    apply h.foreign_pairs 3 (by simp) (Q.erase g)
      ((Finset.erase_subset _ _).trans hQL)
    rw [Finset.card_erase_of_mem hg,hQc]
  · exact small_bundle_head_le_favorite v h.nonnegative 3 y (h.favorite 3) N hNc

end Context
end Pro22TwoClans.StarResidual13Plus

/-! ## Exceptional physical top-three incidence -/

namespace Pro22TwoClans
open EFXThirdMethod.Foundation EFXFourThird
namespace StarResidual13Plus

/-- The sole exceptional top-three incidence: three big-row leaves,
two common top labels, the singleton-row leaf, and two common-unpaid
physical spares. All labels and set identities are literal. -/
structure CrossedGeometry (v : Valuation) (x y r q : Good)
    (T S K : Finset Good) (p : Good) : Prop where
  common_card : K.card = 2
  big_leaves : starLeaves v x y r 0 = insert p K
  big_top : T = insert p K
  single_top : S = insert q K
  common_subset : K ⊆ starOutside x y r
  big_leaf : p ∈ starOutside x y r
  single_leaf : q ∈ starOutside x y r
  big_not_common : p ∉ K
  single_not_common : q ∉ K
  distinct : p ≠ q
  spare_card : (starOutside x y r \ insert q (insert p K)).card = 2

namespace Context

variable {v : Valuation} {x y r q : Good} {T S : Finset Good}

/-- If fewer than two big-row paid leaves lie outside the singleton
row's top triple, exactly one does. Removing the singleton leaf from
that triple gives the two common marks. No pricing fact is used here
beyond the already established top-set membership lemmas. -/
theorem exceptional_geometry (h : Context v x y r)
    (hq : q ∈ starLeaves v x y r 1)
    (hT : TopPhysicalSubset v 0 (starOutside x y r) 3 T)
    (hS : TopPhysicalSubset v 1 (starOutside x y r) 3 S)
    (hnottwo : ¬ 2 ≤ (starLeaves v x y r 0 \ S).card) :
    ∃ K p, CrossedGeometry v x y r q T S K p := by
  classical
  have hqS := h.top_one_mem hq hS
  obtain ⟨t,htF,htS⟩ := h.large_leaf_outside_top_one hS
  let R := starLeaves v x y r 0 \ S
  have hRne : R.Nonempty := ⟨t,Finset.mem_sdiff.mpr ⟨htF,htS⟩⟩
  have hRc : R.card = 1 := by
    have hpos := Finset.card_pos.mpr hRne
    change ¬ 2 ≤ R.card at hnottwo
    omega
  obtain ⟨p,hR⟩ := Finset.card_eq_one.mp hRc
  have hpR : p ∈ R := by rw [hR]; simp
  have hpF : p ∈ starLeaves v x y r 0 := (Finset.mem_sdiff.mp hpR).1
  have hpS : p ∉ S := (Finset.mem_sdiff.mp hpR).2
  let K := S.erase q
  have hKc : K.card = 2 := by
    rw [Finset.card_erase_of_mem hqS,hS.card]
  have hpK : p ∉ K := fun hh => hpS (Finset.mem_of_mem_erase hh)
  have hqK : q ∉ K := by simp [K]
  have hpq : p ≠ q := fun he => hpS (he.symm ▸ hqS)
  have hKV : K ⊆ starOutside x y r :=
    (Finset.erase_subset _ _).trans hS.subset
  have hpV : p ∈ starOutside x y r := h.leaves_subset 0 hpF
  have hqV : q ∈ starOutside x y r := h.leaves_subset 1 hq
  have hsub : starLeaves v x y r 0 ⊆ insert p K := by
    intro a ha
    by_cases haS : a ∈ S
    · apply Finset.mem_insert_of_mem
      apply Finset.mem_erase.mpr
      refine ⟨?_,haS⟩
      intro haq
      exact Finset.disjoint_left.mp h.disjoint (haq ▸ ha) hq
    · have haR : a ∈ R := Finset.mem_sdiff.mpr ⟨ha,haS⟩
      have hap : a = p := by simpa only [hR,Finset.mem_singleton] using haR
      exact Finset.mem_insert.mpr (Or.inl hap)
  have hIc : (insert p K).card = 3 := by
    rw [Finset.card_insert_of_notMem hpK,hKc]
  have hF : starLeaves v x y r 0 = insert p K := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [hIc]
    exact h.many
  have hTF : T = starLeaves v x y r 0 :=
    Finset.eq_of_subset_of_card_le (h.top_zero_leaves hT)
      (by rw [hF,hIc,hT.card])
  have hS' : S = insert q K := (Finset.insert_erase hqS).symm
  have hqI : q ∉ insert p K := by simp [hpq.symm,hqK]
  have hUV : insert q (insert p K) ⊆ starOutside x y r := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hqV
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hpV
    · exact hKV ha
  have hUc : (insert q (insert p K)).card = 4 := by
    rw [Finset.card_insert_of_notMem hqI,hIc]
  have hspare : (starOutside x y r \ insert q (insert p K)).card = 2 := by
    rw [Finset.card_sdiff_of_subset hUV,h.outside_card,hUc]
  refine ⟨K,p,?_⟩
  exact {
    common_card := hKc
    big_leaves := hF
    big_top := hTF.trans hF
    single_top := hS'
    common_subset := hKV
    big_leaf := hpV
    single_leaf := hqV
    big_not_common := hpK
    single_not_common := hqK
    distinct := hpq
    spare_card := hspare }

end Context

theorem CrossedGeometry.spares
    {v : Valuation} {x y r q : Good} {T S K : Finset Good} {p : Good}
    (h : CrossedGeometry v x y r q T S K p) :
    ∃ w z : Good, w ≠ z ∧
      starOutside x y r \ insert q (insert p K) = {w,z} :=
  Finset.card_eq_two.mp h.spare_card

end StarResidual13Plus
end Pro22TwoClans

/-! ## Literal crossed-family menus -/

namespace Pro22TwoClans.StarResidual13Plus
open EFXThirdMethod.Foundation EFXFourThird

/-- Four inventories in the crossed family. The two-good K and the seven
listed singleton labels are pairwise disjoint; their physical cardinalities
sum to nine, so completeness follows without discarding a zero-valued good.
The caller may derive hKdis from V = K ∪ {p,q,z,w} and r,x,y outside V. -/
theorem crossed_layout_stock
    (x y r p q z w : Good) (K : Finset Good) (hKcard : K.card = 2)
    (hKdis : Disjoint K ({x,y,r,p,q,z,w} : Finset Good))
    (hdistinct : ([x,y,r,p,q,z,w] : List Good).Nodup) :
    Complete (![insert z K,({r,q,w} : Finset Good),{x,p},{y}] : Agent → Finset Good) ∧
    Complete (![{x,p},({r,q,z} : Finset Good),insert w K,{y}] : Agent → Finset Good) ∧
    Complete (![({r,p,z} : Finset Good),insert w K,{x,q},{y}] : Agent → Finset Good) ∧
    Complete (![({r,p,w} : Finset Good),insert z K,{x,q},{y}] : Agent → Finset Good) := by
  classical
  obtain ⟨a,b,hab,hK⟩ := Finset.card_eq_two.mp hKcard
  let H : Finset Good := {x,y,r,p,q,z,w}
  have hHcard : H.card = 7 := by
    simpa [H] using List.toFinset_card_of_nodup hdistinct
  have hAll : K ∪ H = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint hKdis,hKcard,hHcard]
    rfl
  let F : Good → Good := ![x,y,r,a,b,p,q,z,w]
  have hsurj : Function.Surjective F := by
    intro g
    have hg : g ∈ K ∪ H := by rw [hAll]; exact Finset.mem_univ _
    rcases Finset.mem_union.mp hg with hg | hg
    · rw [hK,Finset.mem_insert,Finset.mem_singleton] at hg
      rcases hg with he | he
      · exact ⟨3,he.symm⟩
      · exact ⟨4,he.symm⟩
    · simp only [H,Finset.mem_insert,Finset.mem_singleton] at hg
      rcases hg with he | he | he | he | he | he | he
      · exact ⟨0,he.symm⟩
      · exact ⟨1,he.symm⟩
      · exact ⟨2,he.symm⟩
      · exact ⟨5,he.symm⟩
      · exact ⟨6,he.symm⟩
      · exact ⟨7,he.symm⟩
      · exact ⟨8,he.symm⟩
  have hF : Function.Injective F := Finite.injective_iff_surjective.mpr hsurj
  have change_stock (e : Good → Good) (he : Function.Injective e) :
      Function.Injective (F ∘ e) := hF.comp he
  have insert_ab (s : Good) : insert s K = ({a,b,s} : Finset Good) := by
    rw [hK]
    ext g
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto
  rw [insert_ab z,insert_ab w]
  refine ⟨complete_crossed_named_astra hF,?_,?_,?_⟩
  · apply complete_swap_first
    apply complete_cycle_three
    apply complete_crossed_named_astra
    have hS := change_stock (![0,1,2,3,4,5,6,8,7] : Good → Good) (by decide)
    convert hS using 1
    funext j
    fin_cases j <;> rfl
  · apply complete_swap_first
    apply complete_crossed_named_astra
    have hS := change_stock (![0,1,2,3,4,6,5,8,7] : Good → Good) (by decide)
    convert hS using 1
    funext j
    fin_cases j <;> rfl
  · apply complete_swap_first
    apply complete_crossed_named_astra
    have hS := change_stock (![0,1,2,3,4,6,5,7,8] : Good → Good) (by decide)
    convert hS using 1
    funext j
    fin_cases j <;> rfl

/-- The final four-menu contradiction at the ONE fixed physical Y observer.
Whole strict bounds suffice in the first and third tests; retaining an
explicit formula for the corresponding three-good head is unnecessary. -/
private theorem crossed_four_numeric
    {x r p q z w : ℝ}
    (hr : 0 ≤ r) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hz : 0 ≤ z) (hw : 0 ≤ w)
    (h1 : x + p < r + q + w)
    (h2 : r + q + z < max x p)
    (h3 : x + q < r + p + z)
    (h4 : r + p + w < max x q) : False := by
  have hpx : p < x := by
    by_contra! hxp
    have h2' : r + q + z < p := by simpa [max_eq_right hxp] using h2
    have hqp : q ≤ p := by linarith
    have hm : max x q ≤ p := max_le hxp hqp
    linarith
  have hqx : q < x := by
    by_contra! hxq
    have h4' : r + p + w < q := by simpa [max_eq_right hxq] using h4
    have hpq : p ≤ q := by linarith
    have hm : max x p ≤ q := max_le hxq hpq
    linarith
  rw [max_eq_left hpx.le] at h2
  rw [max_eq_left hqx.le] at h4
  linarith

/-- Four literal menus for the final crossed family. Rows 0 and 1 are
the X natives, row 2 is the SAME chooser in all four menus, and row 3
keeps the physical singleton y. U is K+z and W is K+w in the caller.

The hypotheses are native funding, physical stock, and actual deletion
inequalities proved by the star geometry. There is no terminal-allocation
premise. Every use of HeadBound still quantifies over observer-zero goods.
-/
theorem crossed_terminal_of_native_guards
    {v : Valuation} (hn : Nonnegative v) (x y r p q z w : Good)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    (hdistinct : ([x,y,r,p,q,z,w] : List Good).Nodup)
    (U W : Finset Good)
    (hc1 : Complete (![U,({r,q,w} : Finset Good),{x,p},{y}] : Agent → Finset Good))
    (hc2 : Complete (![{x,p},({r,q,z} : Finset Good),W,{y}] : Agent → Finset Good))
    (hc3 : Complete (![({r,p,z} : Finset Good),W,{x,q},{y}] : Agent → Finset Good))
    (hc4 : Complete (![({r,p,w} : Finset Good),U,{x,q},{y}] : Agent → Finset Good))
    (hU0 : v 0 x ≤ value v 0 U)
    (hW1 : v 1 x ≤ value v 1 W)
    (hrp : v 0 x ≤ value v 0 ({r,p} : Finset Good))
    (hrq : v 1 x ≤ value v 1 ({r,q} : Finset Good))
    (hU : ∀ i, HeadBound v i U (v i (twoClanAnchors x y i)))
    (hW : ∀ i, HeadBound v i W (v i (twoClanAnchors x y i)))
    (hq0w : HeadBound v 0 ({r,q,w} : Finset Good) (v 0 x))
    (hq0z : HeadBound v 0 ({r,q,z} : Finset Good) (v 0 x))
    (hp1z : HeadBound v 1 ({r,p,z} : Finset Good) (v 1 x))
    (hp1w : HeadBound v 1 ({r,p,w} : Finset Good) (v 1 x))
    (hWq : Buys v 1 W ({r,q,z} : Finset Good))
    (hUp : Buys v 0 U ({r,p,w} : Finset Good))
    (hYqw : HeadBound v 3 ({r,q,w} : Finset Good) (v 3 y))
    (hYqz : HeadBound v 3 ({r,q,z} : Finset Good) (v 3 y))
    (hYpz : HeadBound v 3 ({r,p,z} : Finset Good) (v 3 y))
    (hYpw : HeadBound v 3 ({r,p,w} : Finset Good) (v 3 y)) :
    HasCompleteEFX v := by
  classical
  have hxp : x ≠ p := by intro he; simp [he] at hdistinct
  have hxq : x ≠ q := by intro he; simp [he] at hdistinct
  have hrp' : r ≠ p := by intro he; simp [he] at hdistinct
  have hrq' : r ≠ q := by intro he; simp [he] at hdistinct
  have hrz : r ≠ z := by intro he; simp [he] at hdistinct
  have hrw : r ≠ w := by intro he; simp [he] at hdistinct
  have hpz : p ≠ z := by intro he; simp [he] at hdistinct
  have hpw : p ≠ w := by intro he; simp [he] at hdistinct
  have hqz : q ≠ z := by intro he; simp [he] at hdistinct
  have hqw : q ≠ w := by intro he; simp [he] at hdistinct
  have floor_pair (i : Agent) (t : Good) :
      v i x ≤ value v i ({x,t} : Finset Good) :=
    Finset.single_le_sum (fun g _ => hn i g) (by simp)
  have pair_head (i : Agent) (t : Good) :
      HeadBound v i ({x,t} : Finset Good) (v i (twoClanAnchors x y i)) :=
    small_bundle_head_le_favorite v hn i _ (hp i) {x,t} Finset.card_le_two
  have floor_q (t : Good) : v 1 x ≤ value v 1 ({r,q,t} : Finset Good) := by
    apply hrq.trans (value_subset_monotone hn 1 ?_)
    intro g hg
    simp only [Finset.mem_insert,Finset.mem_singleton] at hg ⊢
    tauto
  have floor_p (t : Good) : v 0 x ≤ value v 0 ({r,p,t} : Finset Good) := by
    apply hrp.trans (value_subset_monotone hn 0 ?_)
    intro g hg
    simp only [Finset.mem_insert,Finset.mem_singleton] at hg ⊢
    tauto
  have lift_native (i : Agent) (R S : Finset Good)
      (hR : v i (twoClanAnchors x y i) ≤ value v i R)
      (hS : HeadBound v i S (v i (twoClanAnchors x y i))) : Buys v i R S :=
    fun g hg => (hS g hg).trans hR
  by_contra hno
  have test1 : ¬ HeadBound v 2 ({r,q,w} : Finset Good)
      (max (value v 2 U) (value v 2 ({x,p} : Finset Good))) := by
    intro hgate
    apply hno
    apply two_offer_pair_market hn U {x,p} {r,q,w} y
      (complete_swap_middle hc1)
    · exact lift_native 0 U {x,p} hU0 (pair_head 0 p)
    · exact lift_native 0 {x,p} U (floor_pair 0 p) (hU 0)
    · exact lift_native 0 U {r,q,w} hU0 hq0w
    · exact lift_native 0 {x,p} {r,q,w} (floor_pair 0 p) hq0w
    · exact lift_native 1 {r,q,w} U (floor_q w) (hU 1)
    · exact lift_native 1 {r,q,w} {x,p} (floor_q w) (pair_head 1 p)
    · exact hgate
    · exact hU 3
    · exact pair_head 3 p
    · exact hYqw
  have test2 : ¬ HeadBound v 2 ({x,p} : Finset Good)
      (max (value v 2 ({r,q,z} : Finset Good)) (value v 2 W)) := by
    intro hgate
    apply hno
    apply left_fixed_two_offer_market hn {x,p} {r,q,z} W y hc2
    · exact lift_native 0 {x,p} {r,q,z} (floor_pair 0 p) hq0z
    · exact lift_native 0 {x,p} W (floor_pair 0 p) (hW 0)
    · exact lift_native 1 {r,q,z} {x,p} (floor_q z) (pair_head 1 p)
    · exact lift_native 1 W {x,p} hW1 (pair_head 1 p)
    · exact lift_native 1 {r,q,z} W (floor_q z) (hW 1)
    · exact hWq
    · exact hgate
    · exact pair_head 3 p
    · exact hYqz
    · exact hW 3
  have test3 : ¬ HeadBound v 2 ({r,p,z} : Finset Good)
      (max (value v 2 W) (value v 2 ({x,q} : Finset Good))) := by
    intro hgate
    apply hno
    apply left_fixed_two_offer_market hn {r,p,z} W {x,q} y hc3
    · exact lift_native 0 {r,p,z} W (floor_p z) (hW 0)
    · exact lift_native 0 {r,p,z} {x,q} (floor_p z) (pair_head 0 q)
    · exact lift_native 1 W {r,p,z} hW1 hp1z
    · exact lift_native 1 {x,q} {r,p,z} (floor_pair 1 q) hp1z
    · exact lift_native 1 W {x,q} hW1 (pair_head 1 q)
    · exact lift_native 1 {x,q} W (floor_pair 1 q) (hW 1)
    · exact hgate
    · exact hYpz
    · exact hW 3
    · exact pair_head 3 q
  have test4 : ¬ HeadBound v 2 ({x,q} : Finset Good)
      (max (value v 2 ({r,p,w} : Finset Good)) (value v 2 U)) := by
    intro hgate
    apply hno
    apply two_offer_pair_market hn {r,p,w} U {x,q} y hc4
    · exact lift_native 0 {r,p,w} U (floor_p w) (hU 0)
    · exact hUp
    · exact lift_native 0 {r,p,w} {x,q} (floor_p w) (pair_head 0 q)
    · exact lift_native 0 U {x,q} hU0 (pair_head 0 q)
    · exact lift_native 1 {x,q} {r,p,w} (floor_pair 1 q) hp1w
    · exact lift_native 1 {x,q} U (floor_pair 1 q) (hU 1)
    · exact hgate
    · exact hYpw
    · exact hU 3
    · exact pair_head 3 q
  have h1 : value v 2 ({x,p} : Finset Good) < value v 2 ({r,q,w} : Finset Good) := by
    by_contra! hle
    apply test1
    intro g hg
    exact ((value_erase_le v hn 2 {r,q,w} g hg).trans hle).trans (le_max_right _ _)
  have h2 : value v 2 ({r,q,z} : Finset Good) < max (v 2 x) (v 2 p) := by
    by_contra! hle
    apply test2
    exact pair_heads_le_of_atoms 2 x p hxp _
      ((le_max_left _ _).trans (hle.trans (le_max_left _ _)))
      ((le_max_right _ _).trans (hle.trans (le_max_left _ _)))
  have h3 : value v 2 ({x,q} : Finset Good) < value v 2 ({r,p,z} : Finset Good) := by
    by_contra! hle
    apply test3
    intro g hg
    exact ((value_erase_le v hn 2 {r,p,z} g hg).trans hle).trans (le_max_right _ _)
  have h4 : value v 2 ({r,p,w} : Finset Good) < max (v 2 x) (v 2 q) := by
    by_contra! hle
    apply test4
    exact pair_heads_le_of_atoms 2 x q hxq _
      ((le_max_left _ _).trans (hle.trans (le_max_left _ _)))
      ((le_max_right _ _).trans (hle.trans (le_max_left _ _)))
  have hvP : value v 2 ({x,p} : Finset Good) = v 2 x + v 2 p := by
    simp [value,hxp]
  have hvQ : value v 2 ({x,q} : Finset Good) = v 2 x + v 2 q := by
    simp [value,hxq]
  have hvqw : value v 2 ({r,q,w} : Finset Good) = v 2 r + v 2 q + v 2 w := by
    simp [value,hrq',hrw,hqw,add_assoc]
  have hvqz : value v 2 ({r,q,z} : Finset Good) = v 2 r + v 2 q + v 2 z := by
    simp [value,hrq',hrz,hqz,add_assoc]
  have hvpz : value v 2 ({r,p,z} : Finset Good) = v 2 r + v 2 p + v 2 z := by
    simp [value,hrp',hrz,hpz,add_assoc]
  have hvpw : value v 2 ({r,p,w} : Finset Good) = v 2 r + v 2 p + v 2 w := by
    simp [value,hrp',hrw,hpw,add_assoc]
  rw [hvP,hvqw] at h1
  rw [hvqz] at h2
  rw [hvQ,hvpz] at h3
  rw [hvpw] at h4
  exact crossed_four_numeric (hn 2 r) (hn 2 p) (hn 2 q) (hn 2 z) (hn 2 w)
    h1 h2 h3 h4

/-- The crossed-return three-whole chooser with its necessary raw-head
guard. A native lower bound for T at row 1 alone is insufficient: when
the chooser takes Q, T is the remaining row-1 receipt and must buy the
actual paid-pair head of Q. hTQ is exactly that physical requirement.

For the hand-proof return, T is K+p, Q is r+q+s, and t is the other spare.
For the shared-cheapest-spare case, T is K+w, Q is r+q+s, and t is p.
-/
theorem shared_triple_complete
    {v : Valuation} (hn : Nonnegative v) (x y t : Good)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    (T Q : Finset Good)
    (hc : Complete (![T,Q,{x,t},{y}] : Agent → Finset Good))
    (hT0 : v 0 x ≤ value v 0 T)
    (hT1 : v 1 x ≤ value v 1 T)
    (hQ1 : v 1 x ≤ value v 1 Q)
    (hT : ∀ i, HeadBound v i T (v i (twoClanAnchors x y i)))
    (hQ0 : HeadBound v 0 Q (v 0 x))
    (hQ3 : HeadBound v 3 Q (v 3 y))
    (hTQ : Buys v 1 T Q) : HasCompleteEFX v := by
  have hPfloor (i : Agent) : v i x ≤ value v i ({x,t} : Finset Good) :=
    Finset.single_le_sum (fun g _ => hn i g) (by simp)
  have hPhead (i : Agent) :
      HeadBound v i ({x,t} : Finset Good) (v i (twoClanAnchors x y i)) :=
    small_bundle_head_le_favorite v hn i _ (hp i) {x,t} Finset.card_le_two
  have h0TQ : Buys v 0 T Q := fun g hg => (hQ0 g hg).trans hT0
  have h0TP : Buys v 0 T {x,t} := fun g hg => (hPhead 0 g hg).trans hT0
  have h0PT : Buys v 0 {x,t} T := fun g hg => (hT 0 g hg).trans (hPfloor 0)
  have h0PQ : Buys v 0 {x,t} Q := fun g hg => (hQ0 g hg).trans (hPfloor 0)
  have h1QT : Buys v 1 Q T := fun g hg => (hT 1 g hg).trans hQ1
  have h1QP : Buys v 1 Q {x,t} := fun g hg => (hPhead 1 g hg).trans hQ1
  have h1TP : Buys v 1 T {x,t} := fun g hg => (hPhead 1 g hg).trans hT1
  apply three_packet_market hn T Q {x,t} y hc
  · exact Or.inr ⟨h0PQ,h0PT,h1QP,h1QT⟩
  · exact Or.inr ⟨h0PT,h0PQ,h1TP,hTQ⟩
  · exact Or.inl ⟨h0TQ,h0TP,h1QT,h1QP⟩
  · exact hT 3
  · exact hQ3
  · exact hPhead 3

/-- Direct mirror of the same three-whole chooser in the fixed row order.
No row-permutation transport is used here. -/
theorem shared_triple_complete_mirror
    {v : Valuation} (hn : Nonnegative v) (x y t : Good)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    (T Q : Finset Good)
    (hc : Complete (![Q,T,{x,t},{y}] : Agent → Finset Good))
    (hT0 : v 0 x ≤ value v 0 T)
    (hT1 : v 1 x ≤ value v 1 T)
    (hQ0 : v 0 x ≤ value v 0 Q)
    (hT : ∀ i, HeadBound v i T (v i (twoClanAnchors x y i)))
    (hQ1 : HeadBound v 1 Q (v 1 x))
    (hQ3 : HeadBound v 3 Q (v 3 y))
    (hTQ : Buys v 0 T Q) : HasCompleteEFX v := by
  have hPfloor (i : Agent) : v i x ≤ value v i ({x,t} : Finset Good) :=
    Finset.single_le_sum (fun g _ => hn i g) (by simp)
  have hPhead (i : Agent) :
      HeadBound v i ({x,t} : Finset Good) (v i (twoClanAnchors x y i)) :=
    small_bundle_head_le_favorite v hn i _ (hp i) {x,t} Finset.card_le_two
  have h0QT : Buys v 0 Q T := fun g hg => (hT 0 g hg).trans hQ0
  have h0QP : Buys v 0 Q {x,t} := fun g hg => (hPhead 0 g hg).trans hQ0
  have h0TP : Buys v 0 T {x,t} := fun g hg => (hPhead 0 g hg).trans hT0
  have h1TQ : Buys v 1 T Q := fun g hg => (hQ1 g hg).trans hT1
  have h1TP : Buys v 1 T {x,t} := fun g hg => (hPhead 1 g hg).trans hT1
  have h1PQ : Buys v 1 {x,t} Q := fun g hg => (hQ1 g hg).trans (hPfloor 1)
  have h1PT : Buys v 1 {x,t} T := fun g hg => (hT 1 g hg).trans (hPfloor 1)
  apply three_packet_market hn Q T {x,t} y hc
  · exact Or.inl ⟨h0TP,hTQ,h1PT,h1PQ⟩
  · exact Or.inl ⟨h0QP,h0QT,h1PQ,h1PT⟩
  · exact Or.inl ⟨h0QT,h0QP,h1TQ,h1TP⟩
  · exact hQ3
  · exact hT 3
  · exact hPhead 3

/-- A paid pair whose two atoms dominate the common spare has exactly
its old pair as an upper bound on every literal padded head. This remains
valid if the spare is worth zero to the observer. -/
theorem padded_pair_head_bound
    {v : Valuation} (i : Agent) (a b s : Good)
    (hab : a ≠ b) (has : a ≠ s) (hbs : b ≠ s)
    (hsa : v i s ≤ v i a) (hsb : v i s ≤ v i b) :
    HeadBound v i ({a,b,s} : Finset Good) (value v i ({a,b} : Finset Good)) := by
  have he : ({a,b,s} : Finset Good) = insert s ({a,b} : Finset Good) := by
    ext g
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto
  rw [he]
  apply head_insert_pair_le i (by simp [hab]) s (by simp [has.symm,hbs.symm]) _ le_rfl
  intro t ht
  rcases Finset.mem_insert.mp ht with rfl | ht
  · simp only [value,Finset.sum_pair hab]
    linarith
  · have ht' := Finset.mem_singleton.mp ht
    subst t
    simp only [value,Finset.sum_pair hab]
    linarith

end Pro22TwoClans.StarResidual13Plus

/-! ## The actual four-good deletion check -/

namespace Pro22TwoClans.StarResidual13Plus
open EFXThirdMethod.Foundation EFXFourThird

/-- Every literal head of a wide packet is bought if the old packet and
the one exceptional replacement are bought. All other deletions replace
an atom by the weakly cheaper physical spare. -/
theorem wide_heads_of_single_replacement
    {v : Valuation} (i : Agent) (T : Finset Good) (p w : Good) (b : ℝ)
    (hp : p ∈ T) (hw : w ∉ T)
    (hcheap : ∀ a ∈ T, a ≠ p → v i w ≤ v i a)
    (hT : value v i T ≤ b)
    (hreplace : value v i (insert w (T.erase p)) ≤ b) :
    HeadBound v i (insert w T) b := by
  intro g hg
  by_cases hgw : g = w
  · subst g
    simpa [hw] using hT
  have hgT : g ∈ T := (Finset.mem_insert.mp hg).resolve_left hgw
  have he : (insert w T).erase g = insert w (T.erase g) := by
    ext a
    simp only [Finset.mem_erase,Finset.mem_insert]
    aesop
  rw [he]
  by_cases hgp : g = p
  · subst g
    exact hreplace
  have hw' : w ∉ T.erase g := fun hh => hw (Finset.mem_of_mem_erase hh)
  rw [value_insert v i w (T.erase g) hw']
  have hprice := hcheap g hgT hgp
  have herase := value_erase v i g T hgT
  linarith

/-- The exact crossed-family inference from failed Thin. Only the
padding spare, not the omitted private leaf, must be below the K atoms.
The crossed packet needs merely be at most its raw reserve; native
underfunding is not required. -/
theorem crossed_spare_above_raw
    {v : Valuation} (i : Agent) (K : Finset Good) (p w : Good) (b : ℝ)
    (hpK : p ∉ K) (hwK : w ∉ K) (hpw : p ≠ w)
    (hcheap : ∀ a ∈ K, v i w ≤ v i a)
    (hcross : value v i (insert p K) ≤ b)
    (hwide : ¬ HeadBound v i (insert w (insert p K)) b) :
    b < value v i (insert w K) := by
  by_contra! hlow
  apply hwide
  apply wide_heads_of_single_replacement i (insert p K) p w b
    (by simp) (by simp [hwK,hpw.symm])
  · intro a ha hap
    exact hcheap a ((Finset.mem_insert.mp ha).resolve_left hap)
  · exact hcross
  · simpa [hpK] using hlow

end Pro22TwoClans.StarResidual13Plus

/-! ## Common-spare head bounds -/

namespace Pro22TwoClans.StarResidual13Plus
open EFXThirdMethod.Foundation EFXFourThird
namespace Context
variable {v : Valuation} {x y r : Good}

/-- Padding an actual paid hub pair by an unpaid common spare preserves
its raw-pair head bound. Neither hub≥paid-leaf nor positive spare price is
assumed. -/
theorem padded_paid_raw (h : Context v x y r) (i : Agent)
    {a s : Good} (ha : a ∈ starLeaves v x y r i)
    (hs : s ∈ starOutside x y r) (hns : s ∉ starLeaves v x y r i) :
    HeadBound v i (insert s ({r,a} : Finset Good))
      (value v i ({r,a} : Finset Good)) := by
  have har := (mem_starLeaves.mp ha).2.1
  have hsr := (Finset.mem_erase.mp hs).1
  have has : a ≠ s := fun he => hns (he ▸ ha)
  have hsa := (h.paid_gt_unpaid i ha hs hns).le
  have hsh := (h.hub_gt_other i ha hs has).le
  apply head_insert_pair_le i (by simp [har.symm]) s
    (by simp [hsr,has.symm]) _ le_rfl
  intro t ht
  rcases Finset.mem_insert.mp ht with rfl | ht
  · simp only [value,Finset.sum_pair har.symm]
    linarith
  · have ht' := Finset.mem_singleton.mp ht
    subst t
    simp only [value,Finset.sum_pair har.symm]
    linarith

/-- A hub triple with two own-unpaid leaves has every literal head
below the native favorite: both mixed pairs are unpaid and the pure
outside pair omits the common hub. -/
theorem padded_unpaid_native (h : Context v x y r) (i : Agent)
    {a s : Good} (ha : a ∈ starOutside x y r)
    (hna : a ∉ starLeaves v x y r i)
    (hs : s ∈ starOutside x y r) (hns : s ∉ starLeaves v x y r i)
    (has : a ≠ s) :
    HeadBound v i (insert s ({r,a} : Finset Good))
      (v i (twoClanAnchors x y i)) := by
  have har := (Finset.mem_erase.mp ha).1
  have hsr := (Finset.mem_erase.mp hs).1
  have he : insert s ({r,a} : Finset Good) = insert r ({a,s} : Finset Good) := by
    ext g
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto
  rw [he]
  apply head_insert_pair_le i (by simp [has]) r
    (by simp [har.symm,hsr.symm]) _
  · apply h.outside_pairs i {a,s} ?_ Finset.card_le_two
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact ha
    · exact (Finset.mem_singleton.mp ht).symm ▸ hs
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · simpa only [value,Finset.sum_pair har.symm] using
        (h.unpaid_leaf_pair_lt i ha hna).le
    · have ht' := Finset.mem_singleton.mp ht
      subst t
      simpa only [value,Finset.sum_pair hsr.symm] using
        (h.unpaid_leaf_pair_lt i hs hns).le

/-- Every actual head of a pure packet of width at most three is paid
by either empty-clan native singleton. -/
theorem pure_foreign_head (h : Context v x y r) (i : Agent)
    (hi : i = 2 ∨ i = 3) (S : Finset Good)
    (hS : S ⊆ pureGoods x y) (hc : S.card ≤ 3) :
    HeadBound v i S (v i y) := by
  intro g hg
  apply h.foreign_pairs i hi (S.erase g)
    ((Finset.erase_subset _ _).trans hS)
  rw [Finset.card_erase_of_mem hg]
  omega

end Context
end Pro22TwoClans.StarResidual13Plus

/-! ## Crossed physical inventories -/

namespace Pro22TwoClans.StarResidual13Plus
open EFXThirdMethod.Foundation EFXFourThird

/-- Literal inventory for two distinct common-unpaid spares. Every
inequality here is a physical-label inequality, not a price comparison. -/
theorem CrossedGeometry.inventory
    {v : Valuation} {x y r q : Good} {T S K : Finset Good} {p a b : Good}
    (h : Context v x y r) (g : CrossedGeometry v x y r q T S K p)
    (ha : a ∈ starOutside x y r \ insert q (insert p K))
    (hb : b ∈ starOutside x y r \ insert q (insert p K))
    (hab : a ≠ b) :
    Disjoint K ({x,y,r,p,q,a,b} : Finset Good) ∧
      ([x,y,r,p,q,a,b] : List Good).Nodup := by
  have haV := (Finset.mem_sdiff.mp ha).1
  have hbV := (Finset.mem_sdiff.mp hb).1
  have haout := (Finset.mem_sdiff.mp ha).2
  have hbout := (Finset.mem_sdiff.mp hb).2
  have haq : a ≠ q := fun he => haout (by simp [he])
  have hap : a ≠ p := fun he => haout (by simp [he])
  have hbq : b ≠ q := fun he => hbout (by simp [he])
  have hbp : b ≠ p := fun he => hbout (by simp [he])
  have haK : a ∉ K := fun ht => haout
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht))
  have hbK : b ∉ K := fun ht => hbout
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht))
  have hrx := (mem_pureGoods.mp h.hub_pure).1
  have hry := (mem_pureGoods.mp h.hub_pure).2
  have hpr := (Finset.mem_erase.mp g.big_leaf).1
  have hqr := (Finset.mem_erase.mp g.single_leaf).1
  have har := (Finset.mem_erase.mp haV).1
  have hbr := (Finset.mem_erase.mp hbV).1
  have hpx := (mem_pureGoods.mp (Finset.mem_of_mem_erase g.big_leaf)).1
  have hpy := (mem_pureGoods.mp (Finset.mem_of_mem_erase g.big_leaf)).2
  have hqx := (mem_pureGoods.mp (Finset.mem_of_mem_erase g.single_leaf)).1
  have hqy := (mem_pureGoods.mp (Finset.mem_of_mem_erase g.single_leaf)).2
  have hax := (mem_pureGoods.mp (Finset.mem_of_mem_erase haV)).1
  have hay := (mem_pureGoods.mp (Finset.mem_of_mem_erase haV)).2
  have hbx := (mem_pureGoods.mp (Finset.mem_of_mem_erase hbV)).1
  have hby := (mem_pureGoods.mp (Finset.mem_of_mem_erase hbV)).2
  have hxK : x ∉ K := fun ht =>
    (mem_pureGoods.mp (Finset.mem_of_mem_erase (g.common_subset ht))).1 rfl
  have hyK : y ∉ K := fun ht =>
    (mem_pureGoods.mp (Finset.mem_of_mem_erase (g.common_subset ht))).2 rfl
  have hrK : r ∉ K := fun ht => (Finset.mem_erase.mp (g.common_subset ht)).1 rfl
  constructor
  · apply Finset.disjoint_left.mpr
    intro t ht hh
    simp only [Finset.mem_insert,Finset.mem_singleton] at hh
    rcases hh with he | he | he | he | he | he | he
    · exact hxK (he ▸ ht)
    · exact hyK (he ▸ ht)
    · exact hrK (he ▸ ht)
    · exact g.big_not_common (he ▸ ht)
    · exact g.single_not_common (he ▸ ht)
    · exact haK (he ▸ ht)
    · exact hbK (he ▸ ht)
  · simp [List.nodup_cons,h.distinct,hrx.symm,hpx.symm,hqx.symm,hax.symm,hbx.symm,
      hry.symm,hpy.symm,hqy.symm,hay.symm,hby.symm,hpr.symm,hqr.symm,har.symm,hbr.symm,
      g.distinct,hap.symm,hbp.symm,haq.symm,hbq.symm,hab]

end Pro22TwoClans.StarResidual13Plus

/-! ## Exceptional three-versus-one completion -/

namespace Pro22TwoClans.StarResidual13Plus
open EFXThirdMethod.Foundation EFXFourThird
namespace Context

variable {v : Valuation} {x y r q : Good} {T S : Finset Good}

/-- The exact exceptional three-versus-one incidence. Both crossed
returns test the actual raw paid-pair head. If neither return works,
failed Thin supplies the two crossed K-plus-spare lower bounds. The
shared-spare chooser or the four literal menus then completes. -/
theorem exceptional_complete (h : Context v x y r)
    (hno : ¬ HasCompleteEFX v)
    (hq : q ∈ starLeaves v x y r 1)
    (hT : TopPhysicalSubset v 0 (starOutside x y r) 3 T)
    (hS : TopPhysicalSubset v 1 (starOutside x y r) 3 S)
    (hTpay : v 0 x ≤ value v 0 T)
    (hSpay : v 1 x ≤ value v 1 S)
    (hnottwo : ¬ 2 ≤ (starLeaves v x y r 0 \ S).card) :
    HasCompleteEFX v := by
  classical
  obtain ⟨K,p,geo⟩ := h.exceptional_geometry hq hT hS hnottwo
  have hp : p ∈ starLeaves v x y r 0 := by
    rw [geo.big_leaves]
    simp
  have paidp := (mem_starLeaves.mp hp).2.2
  have paidq := (mem_starLeaves.mp hq).2.2
  have hqF0 : q ∉ starLeaves v x y r 0 :=
    fun hh => Finset.disjoint_left.mp h.disjoint hh hq
  have hpF1 : p ∉ starLeaves v x y r 1 :=
    fun hh => Finset.disjoint_left.mp h.disjoint hp hh
  have hqT : q ∉ T := fun hh => hqF0 (h.top_zero_leaves hT hh)
  have hpS : p ∉ S := by
    rw [geo.single_top]
    simp [geo.distinct,geo.big_not_common]
  have h01 : NativeOrder 0 1 := Or.inl ⟨rfl,rfl⟩
  have h10 : NativeOrder 1 0 := Or.inr ⟨rfl,rfl⟩
  obtain ⟨u,w,sA,_,hfailA⟩ :=
    h.small_spare_obstruction hno h01 hT hTpay hq hqT
  obtain ⟨t,z,sB,_,hfailB⟩ :=
    h.small_spare_obstruction hno h10 hS hSpay hp hpS
  let C := starOutside x y r \ insert q (insert p K)
  have hCA : C = ({u,w} : Finset Good) := by
    calc
      C = (starOutside x y r \ {q}) \ T := by
        ext a
        simp only [C,geo.big_top,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
        tauto
      _ = _ := stock_spare_pair sA
  have hCB : C = ({t,z} : Finset Good) := by
    calc
      C = (starOutside x y r \ {p}) \ S := by
        ext a
        simp only [C,geo.single_top,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
        tauto
      _ = _ := stock_spare_pair sB
  have hu : u ∈ C := by rw [hCA]; simp
  have hw : w ∈ C := by rw [hCA]; simp
  have ht : t ∈ C := by rw [hCB]; simp
  have hz : z ∈ C := by rw [hCB]; simp
  have spareV (a : Good) (ha : a ∈ C) : a ∈ starOutside x y r :=
    (Finset.mem_sdiff.mp ha).1
  have spareNo (a : Good) (ha : a ∈ C) : a ∉ insert q (insert p K) :=
    (Finset.mem_sdiff.mp ha).2
  have spareK (a : Good) (ha : a ∈ C) : a ∉ K := fun hh =>
    spareNo a ha (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hh))
  have spareP (a : Good) (ha : a ∈ C) : a ≠ p := by
    intro he
    exact spareNo a ha (by simp [he])
  have spareQ (a : Good) (ha : a ∈ C) : a ≠ q := by
    intro he
    exact spareNo a ha (by simp [he])
  have spareT (a : Good) (ha : a ∈ C) : a ∉ T := by
    rw [geo.big_top]
    exact fun hh => spareNo a ha (Finset.mem_insert_of_mem hh)
  have spareS (a : Good) (ha : a ∈ C) : a ∉ S := by
    rw [geo.single_top]
    intro hh
    apply spareNo a ha
    rcases Finset.mem_insert.mp hh with rfl | hh
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hh)
  have spareF0 (a : Good) (ha : a ∈ C) : a ∉ starLeaves v x y r 0 := by
    rw [geo.big_leaves]
    exact fun hh => spareNo a ha (Finset.mem_insert_of_mem hh)
  have spareF1 (a : Good) (ha : a ∈ C) : a ∉ starLeaves v x y r 1 := by
    rw [h.singleton_eq hq]
    simpa only [Finset.mem_singleton] using spareQ a ha
  have qraw (a : Good) (ha : a ∈ C) :
      HeadBound v 1 (insert a ({r,q} : Finset Good))
        (value v 1 ({r,q} : Finset Good)) :=
    h.padded_paid_raw 1 hq (spareV a ha) (spareF1 a ha)
  have praw (a : Good) (ha : a ∈ C) :
      HeadBound v 0 (insert a ({r,p} : Finset Good))
        (value v 0 ({r,p} : Finset Good)) :=
    h.padded_paid_raw 0 hp (spareV a ha) (spareF0 a ha)
  have qnative (a : Good) (ha : a ∈ C) :
      HeadBound v 0 (insert a ({r,q} : Finset Good)) (v 0 x) :=
    h.padded_unpaid_native 0 geo.single_leaf hqF0
      (spareV a ha) (spareF0 a ha) (spareQ a ha).symm
  have pnative (a : Good) (ha : a ∈ C) :
      HeadBound v 1 (insert a ({r,p} : Finset Good)) (v 1 x) :=
    h.padded_unpaid_native 1 geo.big_leaf hpF1
      (spareV a ha) (spareF1 a ha) (spareP a ha).symm
  have qforeign (a : Good) (ha : a ∈ C) :
      HeadBound v 3 (insert a ({r,q} : Finset Good)) (v 3 y) := by
    apply h.pure_foreign_head 3 (by simp) _
    · intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact Finset.mem_of_mem_erase (spareV _ ha)
      · exact paidq.1 hb
    · have hfree : a ∉ ({r,q} : Finset Good) := by
        simp [(Finset.mem_erase.mp (spareV a ha)).1,spareQ a ha]
      rw [Finset.card_insert_of_notMem hfree,paidq.2.1]
  have pforeign (a : Good) (ha : a ∈ C) :
      HeadBound v 3 (insert a ({r,p} : Finset Good)) (v 3 y) := by
    apply h.pure_foreign_head 3 (by simp) _
    · intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact Finset.mem_of_mem_erase (spareV _ ha)
      · exact paidp.1 hb
    · have hfree : a ∉ ({r,p} : Finset Good) := by
        simp [(Finset.mem_erase.mp (spareV a ha)).1,spareP a ha]
      rw [Finset.card_insert_of_notMem hfree,paidp.2.1]
  have qfloor (a : Good) : v 1 x ≤ value v 1 (insert a ({r,q} : Finset Good)) :=
    sA.pair_funded.trans
      (value_subset_monotone h.nonnegative 1 (Finset.subset_insert _ _))
  have pfloor (a : Good) : v 0 x ≤ value v 0 (insert a ({r,p} : Finset Good)) :=
    sB.pair_funded.trans
      (value_subset_monotone h.nonnegative 0 (Finset.subset_insert _ _))
  have pad_eq (a b : Good) :
      insert b ({r,a} : Finset Good) = ({r,a,b} : Finset Good) := by
    ext c
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto
  by_cases hreturn1 : value v 1 ({r,q} : Finset Good) ≤ value v 1 T
  · have hc : Complete
        (![T,insert w ({r,q} : Finset Good),{x,u},{y}] : Agent → Finset Good) := by
      simpa only [Finset.pair_comm] using sA.pad_stock
    exact shared_triple_complete h.nonnegative x y u h.favorite
      T (insert w ({r,q} : Finset Good)) hc hTpay
      (sA.pair_funded.trans hreturn1) (qfloor w)
      sA.triple_heads (qnative w hw) (qforeign w hw)
      (fun a ha => (qraw w hw a ha).trans hreturn1)
  by_cases hreturn0 : value v 0 ({r,p} : Finset Good) ≤ value v 0 S
  · have hc : Complete
        (![insert z ({r,p} : Finset Good),S,{x,t},{y}] : Agent → Finset Good) := by
      simpa only [Finset.pair_comm] using complete_swap_first sB.pad_stock
    exact shared_triple_complete_mirror h.nonnegative x y t h.favorite
      S (insert z ({r,p} : Finset Good)) hc
      (sB.pair_funded.trans hreturn0) hSpay (pfloor z)
      sB.triple_heads (pnative z hz) (pforeign z hz)
      (fun a ha => (praw z hz a ha).trans hreturn0)
  have hWraw : value v 1 ({r,q} : Finset Good) < value v 1 (insert w K) := by
    apply crossed_spare_above_raw 1 K p w _ geo.big_not_common
      (spareK w hw) (spareP w hw).symm
    · intro a ha
      apply hS.rank ?_ (spareV w hw) (spareS w hw)
      rw [geo.single_top]
      exact Finset.mem_insert_of_mem ha
    · simpa only [geo.big_top] using (lt_of_not_ge hreturn1).le
    · simpa only [geo.big_top] using hfailA
  have hUraw : value v 0 ({r,p} : Finset Good) < value v 0 (insert z K) := by
    apply crossed_spare_above_raw 0 K q z _ geo.single_not_common
      (spareK z hz) (spareQ z hz).symm
    · intro a ha
      apply hT.rank ?_ (spareV z hz) (spareT z hz)
      rw [geo.big_top]
      exact Finset.mem_insert_of_mem ha
    · simpa only [geo.single_top] using (lt_of_not_ge hreturn0).le
    · simpa only [geo.single_top] using hfailB
  have common_heads (a : Good) (ha : a ∈ C) :
      ∀ i, HeadBound v i (insert a K) (v i (twoClanAnchors x y i)) := by
    intro i
    apply h.outside_pairs.head i (insert a K)
    · intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact spareV _ ha
      · exact geo.common_subset hb
    · rw [Finset.card_insert_of_notMem (spareK a ha),geo.common_card]
  by_cases hzw : z = w
  · subst z
    obtain ⟨hKdis,hlabels⟩ :=
      CrossedGeometry.inventory h geo hw hu sA.pads_ne.symm
    have hs := crossed_layout_stock x y r p q w u K geo.common_card hKdis hlabels
    have hc : Complete
        (![insert w K,insert u ({r,q} : Finset Good),{x,p},{y}] : Agent → Finset Good) := by
      simpa only [pad_eq] using hs.1
    exact shared_triple_complete h.nonnegative x y p h.favorite
      (insert w K) (insert u ({r,q} : Finset Good)) hc
      (sB.pair_funded.trans hUraw.le) (sA.pair_funded.trans hWraw.le) (qfloor u)
      (common_heads w hw) (qnative u hu) (qforeign u hu)
      (fun a ha => (qraw u hu a ha).trans hWraw.le)
  · obtain ⟨hKdis,hlabels⟩ := CrossedGeometry.inventory h geo hz hw hzw
    obtain ⟨hc1,hc2,hc3,hc4⟩ :=
      crossed_layout_stock x y r p q z w K geo.common_card hKdis hlabels
    have hWq : Buys v 1 (insert w K) ({r,q,z} : Finset Good) := by
      have hh : HeadBound v 1 ({r,q,z} : Finset Good)
          (value v 1 ({r,q} : Finset Good)) := by
        simpa only [pad_eq] using qraw z hz
      exact fun a ha => (hh a ha).trans hWraw.le
    have hUp : Buys v 0 (insert z K) ({r,p,w} : Finset Good) := by
      have hh : HeadBound v 0 ({r,p,w} : Finset Good)
          (value v 0 ({r,p} : Finset Good)) := by
        simpa only [pad_eq] using praw w hw
      exact fun a ha => (hh a ha).trans hUraw.le
    exact crossed_terminal_of_native_guards h.nonnegative x y r p q z w
      h.favorite hlabels (insert z K) (insert w K) hc1 hc2 hc3 hc4
      (sB.pair_funded.trans hUraw.le) (sA.pair_funded.trans hWraw.le)
      sB.pair_funded sA.pair_funded
      (common_heads z hz) (common_heads w hw)
      (by simpa only [pad_eq] using qnative w hw)
      (by simpa only [pad_eq] using qnative z hz)
      (by simpa only [pad_eq] using pnative z hz)
      (by simpa only [pad_eq] using pnative w hw)
      hWq hUp
      (by simpa only [pad_eq] using qforeign w hw)
      (by simpa only [pad_eq] using qforeign z hz)
      (by simpa only [pad_eq] using pforeign z hz)
      (by simpa only [pad_eq] using pforeign w hw)

end Context
end Pro22TwoClans.StarResidual13Plus

/-! ## Outside-four replacement and complementary five-bag -/

namespace Pro22TwoClans.StarResidual13Plus

open EFXThirdMethod.Foundation EFXFourThird

/-- A funded outside quartet and a disjoint pair funded by a different
physical row give the pinned same-clan or opposite-clan bank allocation.
Every quartet head is an actual three-good physical deletion. -/
theorem outside_quartet_pair_complete
    {v : Valuation} (hn : Nonnegative v) {x y r : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    (hthree : PureCap v (twoClanAnchors x y) (starOutside x y r) 3)
    {i j : Agent} (hij : i ≠ j) (U P : Finset Good)
    (hU : U ⊆ starOutside x y r) (hUc : U.card = 4)
    (hP : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) j P)
    (hd : Disjoint U P)
    (hpay : v i (twoClanAnchors x y i) ≤ value v i U) :
    HasCompleteEFX v := by
  have hUL : U ⊆ pureGoods x y :=
    fun g hg => Finset.mem_of_mem_erase (hU hg)
  have hheads : ∀ k g, g ∈ U →
      value v k (U.erase g) ≤ v k (twoClanAnchors x y k) := by
    intro k g hg
    exact hthree k (U.erase g) ((Finset.erase_subset _ _).trans hU)
      (by rw [Finset.card_erase_of_mem hg,hUc])
  by_cases hsame : twoClanAnchors x y i = twoClanAnchors x y j
  · have hmate : j = clanMate i := same_clan_mate hxy hij hsame
    have hmatepay : v (clanMate i) (twoClanAnchors x y (clanMate i)) ≤
        value v (clanMate i) P := by
      rw [← hmate]
      exact hP.2.2
    exact same_clan_paid_four_pair_at hn hxy hp i U P hUL hP.1
      hUc hP.2.1 hd hpay hmatepay hheads
  · have hPure : U ∪ P ⊆ pureGoods x y := Finset.union_subset hUL hP.1
    obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := opposite_clan_roles hsame
    exact complete_two_funded_banks hn hp hab hac had hbc hbd hcd U P
      (by rw [hUc,hP.2.1]; decide) hd hpay hP.2.2
      (native_not_in_pure (clanMate i) hPure)
      (native_not_in_pure (clanMate j) hPure)
      (by simpa only [clanMate_native] using hsame)
      hheads
      (fun k => small_bundle_head_le_favorite v hn k _ (hp k) P hP.2.1.le)

/-- The outside-four replacement and complementary-five-bag end of the
singleton-versus-large hand proof.  It suffices to cap the complement of
the singleton paid edge `{r,q}`.  At row 1, replacing an included A-leaf
`p` by its dearer singleton leaf `q` exposes the actual reserve `{r,p}`.
The five-bag theorem constructs the terminal allocation or the exact
dominant marks excluded by the residual entrance. -/
theorem complete_of_outside_three
    {v : Valuation} (hn : Nonnegative v) {x y r p q : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    (hrq : r ≠ q)
    (hpaidA : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 0 {r,p})
    (hpaidB : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 1 {r,q})
    (hqp : v 1 p ≤ v 1 q)
    (hthree : PureCap v (twoClanAnchors x y) (starOutside x y r) 3)
    (hnd : ∀ a b, ¬ DominantMarks v x y a b) :
    HasCompleteEFX v := by
  classical
  by_contra hno
  have hqV : q ∈ starOutside x y r :=
    Finset.mem_erase.mpr ⟨hrq.symm,hpaidB.1 (by simp)⟩
  have hfour : CleanFourCap v x y ({r,q} : Finset Good) := by
    intro i U hU hc
    have hUV : U ⊆ starOutside x y r := by
      intro g hg
      have hh := Finset.mem_sdiff.mp (hU hg)
      exact Finset.mem_erase.mpr ⟨fun he => hh.2 (by simp [he]),hh.1⟩
    by_cases hsmall : U.card ≤ 3
    · exact hthree i U hUV hsmall
    have hUc : U.card = 4 := by omega
    have hqU : q ∉ U := fun hh =>
      (Finset.mem_sdiff.mp (hU hh)).2 (by simp)
    have hUq : Disjoint U ({r,q} : Finset Good) := by
      apply Finset.disjoint_left.mpr
      intro g hg hgP
      exact (Finset.mem_sdiff.mp (hU hg)).2 hgP
    by_contra! hbad
    fin_cases i
    · exact hno (outside_quartet_pair_complete hn hxy hp hthree
        (i := 0) (j := 1) (by decide) U {r,q} hUV hUc hpaidB hUq hbad.le)
    · by_cases hpU : p ∈ U
      · let Q := insert q (U.erase p)
        have hqErase : q ∉ U.erase p :=
          fun hh => hqU (Finset.mem_of_mem_erase hh)
        have hQV : Q ⊆ starOutside x y r := by
          intro g hg
          rcases Finset.mem_insert.mp hg with rfl | hg
          · exact hqV
          · exact hUV (Finset.mem_of_mem_erase hg)
        have hQc : Q.card = 4 := by
          change (insert q (U.erase p)).card = 4
          rw [Finset.card_insert_of_notMem hqErase,
            Finset.card_erase_of_mem hpU,hUc]
        have hpQ : p ∉ Q := by
          intro hh
          rcases Finset.mem_insert.mp hh with he | hh
          · exact hqU (he ▸ hpU)
          · exact (Finset.mem_erase.mp hh).1 rfl
        have hQp : Disjoint Q ({r,p} : Finset Good) := by
          apply Finset.disjoint_left.mpr
          intro g hg hgP
          rcases Finset.mem_insert.mp hgP with he | he
          · exact (Finset.mem_erase.mp (hQV hg)).1 he
          · exact hpQ ((Finset.mem_singleton.mp he) ▸ hg)
        have hQpay : v 1 (twoClanAnchors x y 1) ≤ value v 1 Q := by
          have hremove := value_erase v 1 p U hpU
          have hinsert := value_insert v 1 q (U.erase p) hqErase
          change v 1 x < value v 1 U at hbad
          change v 1 x ≤ value v 1 (insert q (U.erase p))
          linarith
        exact hno (outside_quartet_pair_complete hn hxy hp hthree
          (i := 1) (j := 0) (by decide) Q {r,p} hQV hQc hpaidA hQp hQpay)
      · have hUp : Disjoint U ({r,p} : Finset Good) := by
          apply Finset.disjoint_left.mpr
          intro g hg hgP
          rcases Finset.mem_insert.mp hgP with he | he
          · exact (Finset.mem_erase.mp (hUV hg)).1 he
          · exact hpU ((Finset.mem_singleton.mp he) ▸ hg)
        exact hno (outside_quartet_pair_complete hn hxy hp hthree
          (i := 1) (j := 0) (by decide) U {r,p} hUV hUc hpaidA hUp hbad.le)
    · exact hno (outside_quartet_pair_complete hn hxy hp hthree
        (i := 2) (j := 1) (by decide) U {r,q} hUV hUc hpaidB hUq hbad.le)
    · exact hno (outside_quartet_pair_complete hn hxy hp hthree
        (i := 3) (j := 1) (by decide) U {r,q} hUV hUc hpaidB hUq hbad.le)
  rcases paid_pair_clean_five_complete_or_dominant hn hxy hp {r,q}
      ⟨1,hpaidB⟩ hfour with hdone | ⟨a,b,ha,hb,hab,hdom⟩
  · exact hno hdone
  · exact hnd a b ⟨ha,hb,hab,hdom⟩

end Pro22TwoClans.StarResidual13Plus

/-! ## Outside-three caps and normalized completion -/

namespace Pro22TwoClans.StarResidual13Plus
open EFXThirdMethod.Foundation EFXFourThird

namespace Context
variable {v : Valuation} {x y r : Good}

/-- Once either outside top triple is funded, failure of High/Thin funds
the other above its actual reserved pair. The ordinary cutter closes
unless precisely the three-versus-one crossed incidence remains. -/
theorem funded_tops_complete (h : Context v x y r) (hno : ¬ HasCompleteEFX v)
    {T S : Finset Good}
    (hT : TopPhysicalSubset v 0 (starOutside x y r) 3 T)
    (hS : TopPhysicalSubset v 1 (starOutside x y r) 3 S)
    (hfund : v 0 x ≤ value v 0 T ∨ v 1 x ≤ value v 1 S) : HasCompleteEFX v := by
  obtain ⟨q,hq,_⟩ := h.singleton_leaf
  have hqT : q ∉ T := by
    intro hh
    exact Finset.disjoint_left.mp h.disjoint (h.top_zero_leaves hT hh) hq
  obtain ⟨p,hp,hpS⟩ := h.large_leaf_outside_top_one hS
  have h01 : NativeOrder 0 1 := Or.inl ⟨rfl,rfl⟩
  have h10 : NativeOrder 1 0 := Or.inr ⟨rfl,rfl⟩
  have hboth : v 0 x ≤ value v 0 T ∧ v 1 x ≤ value v 1 S := by
    rcases hfund with hfund | hfund
    · have hh := h.opposite_top_above_reserve hno h01 hT hS hfund hq hqT
      exact ⟨hfund,(mem_starLeaves.mp hq).2.2.2.2.trans hh.le⟩
    · have hh := h.opposite_top_above_reserve hno h10 hS hT hfund hp hpS
      exact ⟨(mem_starLeaves.mp hp).2.2.2.2.trans hh.le,hfund⟩
  by_cases htwo : 2 ≤ (starLeaves v x y r 0 \ S).card
  · apply h.ordinary_cutter h10 hS.subset hS.card hboth.2 ?_ htwo
    intro a ha
    have haV := (Finset.mem_sdiff.mp ha).1
    have haS := (Finset.mem_sdiff.mp ha).2
    have hna : a ∉ starLeaves v x y r 1 := by
      rw [h.singleton_eq hq]
      intro he
      exact haS ((Finset.mem_singleton.mp he).symm ▸ h.top_one_mem hq hS)
    exact (h.unpaid_leaf_pair_lt 1 haV hna).le.trans hboth.2
  · exact h.exceptional_complete hno hq hT hS hboth.1 hboth.2 htwo

/-- All outside triples are capped after the literal allocation exits.
Small sets are included, and every physical three-head remains present. -/
theorem outside_three (h : Context v x y r) (hno : ¬ HasCompleteEFX v) :
    PureCap v (twoClanAnchors x y) (starOutside x y r) 3 := by
  obtain ⟨T,hT⟩ := exists_top_physical_subset v 0 (starOutside x y r) 3
    (by rw [h.outside_card]; decide)
  obtain ⟨S,hS⟩ := exists_top_physical_subset v 1 (starOutside x y r) 3
    (by rw [h.outside_card]; decide)
  intro i U hU hc
  by_cases hsmall : U.card ≤ 2
  · exact h.outside_pairs i U hU hsmall
  have hUc : U.card = 3 := by omega
  fin_cases i
  · by_contra! hbad
    exact hno (h.funded_tops_complete hno hT hS
      (Or.inl (hbad.le.trans (hT.greatest U hU hUc))))
  · by_contra! hbad
    exact hno (h.funded_tops_complete hno hT hS
      (Or.inr (hbad.le.trans (hS.greatest U hU hUc))))
  · exact h.foreign_three hno 2 (by simp) U hU hc
  · exact h.foreign_three hno 3 (by simp) U hU hc

end Context

/-- Normalized source theorem: row 0 has at least three native paid
leaves and row 1 exactly one, with disjoint markets and a common hub.
The outside-three recut, outside-four replacement, and complementary
five-bag terminal allocation are all constructed in this module. -/
theorem complete {v : Valuation} {x y r : Good} (h : Context v x y r) :
    HasCompleteEFX v := by
  classical
  by_contra hno
  obtain ⟨q,hq,_⟩ := h.singleton_leaf
  obtain ⟨p,hp⟩ := Finset.card_pos.mp
    (show 0 < (starLeaves v x y r 0).card by have hh := h.many; omega)
  have hpq : p ≠ q := fun he =>
    Finset.disjoint_left.mp h.disjoint (he ▸ hp) hq
  have hpV := h.leaves_subset 0 hp
  have hqp := (h.singleton_above hq hpV hpq).le
  exact hno (complete_of_outside_three h.nonnegative h.distinct h.favorite
    (mem_starLeaves.mp hq).2.1.symm (mem_starLeaves.mp hp).2.2
    (mem_starLeaves.mp hq).2.2 hqp (h.outside_three hno) h.no_dominant)

end Pro22TwoClans.StarResidual13Plus

/-! ## The single public normalization bridge -/

namespace Pro22TwoClans
open EFXThirdMethod.Foundation EFXFourThird

/-- The one-empty-clan residual with disjoint native paid-leaf markets
of sizes at least three and one. The big row is `i` and its native mate
is the singleton row; hence either original clan and either row order
are covered. There is exactly one row-permutation bridge. No physical
good is renamed, so the checkpoint's fixed physical tie order remains
unchanged. Disjointness follows from the residual's excluded shared-hub
pair and is not an additional completion premise. -/
theorem star_residual_one_three_plus_complete
    (v : Valuation) (x y : Good) (ctx : StrictContext v x y)
    (_hcross : ¬ CrossStaffed v (twoClanAnchors x y) (pureGoods x y))
    (_hown : ∀ j, ¬ OwnInternalMatching v (twoClanAnchors x y) (pureGoods x y) j)
    (_hne : (paidSupport v (twoClanAnchors x y) (pureGoods x y)).Nonempty)
    (_hinter : IntersectingSupport v x y)
    (_hcommon : ¬ CommonPaidEdge v x y)
    (hnd : ∀ a b, ¬ DominantMarks v x y a b)
    (hboth : ¬ BothClansPaid v x y)
    (_hhull : ¬ SharedSmallHull v x y)
    (_hsmall : ¬ SmallSharedStar v x y)
    (hshared : ¬ SharedHubPair v x y)
    (_hrow : ¬ OnePaidRow v x y)
    (r : Good)
    (hstar : ∀ P ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y), r ∈ P)
    (i : Agent)
    (hmany : 3 ≤ (starLeaves v x y r i).card)
    (hsingle : (starLeaves v x y r (clanMate i)).card = 1) :
    HasCompleteEFX v := by
  classical
  obtain ⟨q,hq⟩ := Finset.card_pos.mp
    (show 0 < (starLeaves v x y r i).card by omega)
  obtain ⟨hqL,hqr,hqi⟩ := mem_starLeaves.mp hq
  have hr : r ∈ pureGoods x y := hqi.1 (by simp)
  have hdisjoint :
      Disjoint (starLeaves v x y r i) (starLeaves v x y r (clanMate i)) := by
    apply Finset.disjoint_left.mpr
    intro e hei hem
    obtain ⟨heL,her,hEi⟩ := mem_starLeaves.mp hei
    have hEm := (mem_starLeaves.mp hem).2.2
    exact hshared ⟨i,r,e,hr,heL,her.symm,hEi,hEm,hstar⟩
  let ρ := cutterOrder i
  let w : Valuation := fun j g => v (ρ j) g
  let a := twoClanAnchors x y i
  let b := twoClanAnchors x y (oppositeRow i)
  have hwn : Nonnegative w := fun j g => ctx.nonnegative (ρ j) g
  have hab : a ≠ b := oppositeRow_native ctx.distinct i
  have hnat (j : Agent) : twoClanAnchors x y (ρ j) = twoClanAnchors a b j :=
    congrFun (cutterOrder_native x y i) j
  have hwp : ∀ j, Favorite w j (twoClanAnchors a b j) := by
    intro j g
    change v (ρ j) g ≤ v (ρ j) (twoClanAnchors a b j)
    rw [← hnat j]
    exact ctx.favorite (ρ j) g
  have hsupport : paidSupport w (twoClanAnchors a b) (pureGoods a b) =
      paidSupport v (twoClanAnchors x y) (pureGoods x y) :=
    cutterOrder_support v x y i
  have hleaves (j : Agent) :
      starLeaves w a b r j = starLeaves v x y r (ρ j) := by
    ext g
    rw [mem_starLeaves,mem_starLeaves,
      cutterOrder_paid_iff v x y i j ({r,g} : Finset Good),cutterOrder_pure x y i]
  have hY : ∀ j : Agent, j = 2 ∨ j = 3 →
      ¬ ∃ P, NativePaidPair w (twoClanAnchors a b) (pureGoods a b) j P := by
    intro j hj hP
    obtain ⟨P,hP⟩ := hP
    have hjb : twoClanAnchors a b j = b := by
      rcases hj with rfl | rfl <;> rfl
    have hij : twoClanAnchors x y i ≠ twoClanAnchors x y (ρ j) := by
      rw [hnat j,hjb]
      exact hab
    exact opposite_clan_empty_of_not_both hboth hqi (ρ j) hij
      ⟨P,(cutterOrder_paid_iff v x y i j P).mp hP⟩
  have hnd' : ∀ u t, ¬ DominantMarks w a b u t := by
    intro u t hd
    have hu : u ∈ pureGoods x y := by
      simpa only [a,b,cutterOrder_pure] using hd.left_pure
    have ht : t ∈ pureGoods x y := by
      simpa only [a,b,cutterOrder_pure] using hd.right_pure
    have hM : (Finset.univ : Finset Good) \ {a,b,u,t} =
        (Finset.univ : Finset Good) \ {x,y,u,t} := by
      calc
        _ = pureGoods a b \ {u,t} := by
          ext g
          simp [pureGoods,and_assoc]
        _ = pureGoods x y \ {u,t} := by
          simp only [a,b,cutterOrder_pure]
        _ = _ := by
          ext g
          simp [pureGoods,and_assoc]
    apply hnd u t
    refine ⟨hu,ht,hd.distinct,?_⟩
    intro j
    have hh := hd.dominance (ρ.symm j)
    simpa only [w,value,hM,Equiv.apply_symm_apply] using hh
  have hc : StarResidual13Plus.Context w a b r := by
    refine ⟨hwn,hab,hwp,?_,?_,?_,?_,?_,?_,hnd'⟩
    · simpa only [a,b,cutterOrder_pure] using hr
    · simpa only [hsupport] using hstar
    · intro j hj P hP hc
      have hjb : twoClanAnchors a b j = b := by
        rcases hj with rfl | rfl <;> rfl
      simpa only [hjb] using
        unpaid_row_pure_pair_cap hwn hab j (hY j hj) P hP hc
    · simpa only [hleaves,ρ,cutterOrder_zero,cutterOrder_one] using hdisjoint
    · simpa only [hleaves,ρ,cutterOrder_zero] using hmany
    · simpa only [hleaves,ρ,cutterOrder_one] using hsingle
  exact unpermute_rows_complete_efx ρ (StarResidual13Plus.complete hc)

end Pro22TwoClans

#print axioms Pro22TwoClans.StarResidual13Plus.complete
#print axioms Pro22TwoClans.star_residual_one_three_plus_complete
