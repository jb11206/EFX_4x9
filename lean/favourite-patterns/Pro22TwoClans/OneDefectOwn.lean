import Pro22TwoClans.OneDefectOwnEntrance

/-!
The third physical market and final Y-scalar of the capped-D own-disjoint
sector. This closes its original-price endpoint without a theorem callback.
UNCHECKED pending the pinned Lean/Mathlib replay.
-/

set_option maxHeartbeats 6000000
set_option maxRecDepth 5000

namespace Pro22TwoClans
open EFXThirdMethod.Foundation EFXFourThird

namespace OneDefect

/-- C chooses a greater whole of a D-scalar pure partition. The two X
rows keep bare physical x and y, with their actual head guards stated. -/
theorem bare_scalar_Y_complete
    {v : Valuation} {x y : Good} {V W : Finset Good}
    (h : Context v x y) (stock : ScalarStock (pureGoods x y) V W)
    (scalar : ScalarEFX v 3 V W)
    (hA : HeadBound v 0 V (v 0 y) ∧ HeadBound v 0 W (v 0 y))
    (hB : HeadBound v 1 V (v 1 x) ∧ HeadBound v 1 W (v 1 x)) :
    HasCompleteEFX v := by
  have hc : Complete (![({y} : Finset Good),{x},V,W] : Agent → Finset Good) :=
    complete_swap_active (complete_swap_last
      (complete_swap_first (pure_partition_complete h.distinct stock)))
  have verify (C D : Finset Good)
      (hs : Complete (![({y} : Finset Good),{x},C,D] : Agent → Finset Good))
      (hCD : value v 2 D ≤ value v 2 C) (hDC : Buys v 3 D C)
      (hAC : HeadBound v 0 C (v 0 y)) (hAD : HeadBound v 0 D (v 0 y))
      (hBC : HeadBound v 1 C (v 1 x)) (hBD : HeadBound v 1 D (v 1 x)) :
      HasCompleteEFX v := by
    apply all_literal h.nonnegative
      (![({y} : Finset Good),{x},C,D] : Agent → Finset Good) hs
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first | exact False.elim (hij rfl) | skip
    · exact singleton_buys h.nonnegative 0 {y} x
    · simpa [HeadBound,Buys,value] using hAC
    · simpa [HeadBound,Buys,value] using hAD
    · exact singleton_buys h.nonnegative 1 {x} y
    · simpa [HeadBound,Buys,value] using hBC
    · simpa [HeadBound,Buys,value] using hBD
    · exact singleton_buys h.nonnegative 2 C y
    · exact singleton_buys h.nonnegative 2 C x
    · exact buys_of_whole_le h.nonnegative 2 hCD
    · exact singleton_buys h.nonnegative 3 D y
    · exact singleton_buys h.nonnegative 3 D x
    · exact hDC
  by_cases hvw : value v 2 W ≤ value v 2 V
  · exact verify V W hc hvw scalar.1 hA.1 hA.2 hB.1 hB.2
  · exact verify W V (complete_swap_last hc) (lt_of_not_ge hvw).le
      scalar.2 hA.2 hA.1 hB.2 hB.1

theorem own_D_ordered_top_complete
    {v : Valuation} {x y b a c : Good} {G K : Finset Good}
    (h : Context v x y) (m : OwnDMarket v x y G K b)
    (hno : ¬ HasCompleteEFX v)
    (ha : SoleInternal.BestHead v 3 (insert b G) a)
    (hc : SoleInternal.BestHead v 3 (insert b K) c)
    (horder : value v 3 ((insert b K).erase c) ≤
      value v 3 ((insert b G).erase a)) : HasCompleteEFX v := by
  classical
  let V := (insert b G).erase a
  let W := insert a K
  have hVsubset : V ⊆ insert b G := Finset.erase_subset _ _
  have hVpure : V ⊆ pureGoods x y :=
    hVsubset.trans (Finset.insert_subset_iff.mpr ⟨m.stock.spare_pure,m.stock.left_pure⟩)
  have hVc : V.card = 3 := by
    rw [Finset.card_erase_of_mem ha.omitted,
      Finset.card_insert_of_notMem m.stock.spare_left,m.stock.left_card]
  have haL : a ∈ pureGoods x y := by
    rcases Finset.mem_insert.mp ha.omitted with he | he
    · simpa only [he] using m.stock.spare_pure
    · exact m.stock.left_pure he
  have haK : a ∉ K := by
    rcases Finset.mem_insert.mp ha.omitted with he | he
    · simpa only [he] using m.stock.spare_right
    · exact Finset.disjoint_left.mp m.stock.disjoint he
  have haV : a ∉ V := by simp [V]
  have hVK : Disjoint V K := by
    apply Finset.disjoint_left.mpr
    intro g hg hgK
    rcases Finset.mem_insert.mp (hVsubset hg) with he | he
    · exact m.stock.spare_right (he ▸ hgK)
    · exact Finset.disjoint_left.mp m.stock.disjoint he hgK
  have hnewStock : TripleStock x y V K a := by
    refine ⟨hVpure,m.stock.right_pure,hVc,m.stock.right_card,hVK,
      haL,haV,haK,?_⟩
    have hrestore : insert a V = insert b G := Finset.insert_erase ha.omitted
    have hold := m.stock.union_eq
    ext g
    have hwhole : g ∈ G ∪ K ∪ ({b} : Finset Good) ↔ g ∈ pureGoods x y := by rw [hold]
    have hmove : g ∈ insert a V ↔ g ∈ insert b G := by rw [hrestore]
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hwhole hmove ⊢
    tauto
  have haB : v 3 a ≤ v 3 b := ha.minimum b (Finset.mem_insert_self _ _)
  have hVpaid : v 3 y < value v 3 V := by
    have hval := value_erase v 3 a (insert b G) ha.omitted
    have hbg := value_insert v 3 b G m.stock.spare_left
    change value v 3 (insert b G) = v 3 a + value v 3 V at hval
    linarith [m.paid_first]
  have hfirst := own_market_restricted_heads h m hno
  have hVsmall (i : Agent) (hi : i ≠ 3) : value v i V < v i y :=
    hfirst i hi a ha.omitted
  have hasmall (i : Agent) (hi : i ≠ 3) : v i a ≤ v i y := by
    rcases Finset.mem_insert.mp ha.omitted with he | he
    · simpa only [he] using (m.side i hi).2.2
    · exact (atom_le h.nonnegative i he).trans (m.side i hi).1.le
  have m' : OwnDMarket v x y K V a :=
    ⟨hnewStock.symm,m.paid_second,hVpaid,fun i hi =>
      ⟨(m.side i hi).2.1,hVsmall i hi,hasmall i hi⟩⟩
  have hwidth := own_market_restricted_heads h m' hno
  have hVW : ScalarStock (pureGoods x y) V W := by
    constructor
    · simpa [W,haV] using hVK
    · have hh := hnewStock.union_eq
      ext g
      have hm : g ∈ V ∪ K ∪ ({a} : Finset Good) ↔ g ∈ pureGoods x y := by rw [hh]
      simpa only [W,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
        or_assoc,or_left_comm,or_comm] using hm
  have hscalar : ScalarEFX v 3 V W := by
    constructor
    · have hnative : HeadBound v 3 V (v 3 y) :=
        (h.pairCap 3 (by decide)).head hVpure (by rw [hVc])
      have hKwide : value v 3 K ≤ value v 3 W :=
        value_subset_monotone h.nonnegative 3 (Finset.subset_insert _ _)
      exact fun g hg => (hnative g hg).trans (m.paid_second.le.trans hKwide)
    · intro g hg
      by_cases hga : g = a
      · subst g
        have hKb : value v 3 K ≤ value v 3 ((insert b K).erase c) := by
          have hh := hc.bound b (Finset.mem_insert_self _ _)
          simpa [m.stock.spare_right] using hh
        simpa [W,haK] using hKb.trans horder
      · have hgK : g ∈ K := (Finset.mem_insert.mp hg).resolve_left hga
        have hgb : g ≠ b := fun he => m.stock.spare_right (he ▸ hgK)
        have heraseA : W.erase g = insert a (K.erase g) := by
          ext z
          simp only [W,Finset.mem_erase,Finset.mem_insert]
          aesop
        have hAabs : a ∉ K.erase g := fun hh => haK (Finset.mem_of_mem_erase hh)
        have hBabs : b ∉ K.erase g := fun hh => m.stock.spare_right (Finset.mem_of_mem_erase hh)
        have hEraseB : (insert b K).erase g = insert b (K.erase g) := by
          ext z
          simp only [Finset.mem_erase,Finset.mem_insert]
          aesop
        have hhead := hc.bound g (Finset.mem_insert_of_mem hgK)
        rw [hEraseB,value_insert v 3 b (K.erase g) hBabs] at hhead
        rw [heraseA,value_insert v 3 a (K.erase g) hAabs]
        change v 3 a + value v 3 (K.erase g) ≤ value v 3 V
        change value v 3 ((insert b K).erase c) ≤ value v 3 V at horder
        linarith
  have hA : HeadBound v 0 V (v 0 y) ∧ HeadBound v 0 W (v 0 y) := by
    constructor
    · exact fun g hg => (value_erase_le v h.nonnegative 0 V g hg).trans
        (hVsmall 0 (by decide)).le
    · exact fun g hg => (hwidth 0 (by decide) g hg).le
  have hB : HeadBound v 1 V (v 1 x) ∧ HeadBound v 1 W (v 1 x) := by
    constructor
    · exact fun g hg => (value_erase_le v h.nonnegative 1 V g hg).trans
        ((hVsmall 1 (by decide)).le.trans (h.favorite 1 y))
    · exact fun g hg => (hwidth 1 (by decide) g hg).le.trans (h.favorite 1 y)
  exact bare_scalar_Y_complete h hVW hscalar hA hB

/-- Complete original-price exit for two disjoint paid triples owned by
the capped mate D. This is the last own-row synthetic disjoint sector. -/
theorem own_D_paid_complete
    {v : Valuation} {x y : Good} {T U : Finset Good}
    (h : Context v x y)
    (hT : PairCaps.PaidTriple v x y 3 T)
    (hU : PairCaps.PaidTriple v x y 3 U)
    (hd : Disjoint T U) : HasCompleteEFX v := by
  classical
  by_contra hno
  obtain ⟨t,s⟩ := triple_stock_exists h.distinct hT.1 hU.1 hT.2.1 hU.2.1 hd
  have m := own_D_entrance h s hT.2.2 hU.2.2 hno
  obtain ⟨a,ha⟩ := SoleInternal.exists_best_head v 3 (insert t T)
    ⟨t,Finset.mem_insert_self _ _⟩
  obtain ⟨b,hb⟩ := SoleInternal.exists_best_head v 3 (insert t U)
    ⟨t,Finset.mem_insert_self _ _⟩
  by_cases hab : value v 3 ((insert t U).erase b) ≤ value v 3 ((insert t T).erase a)
  · exact hno (own_D_ordered_top_complete h m hno ha hb hab)
  · exact hno (own_D_ordered_top_complete h m.symm hno hb ha (lt_of_not_ge hab).le)

end OneDefect
end Pro22TwoClans

