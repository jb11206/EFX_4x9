import Pro22TwoClans.SoleInternalScalarCut

/-!
The literal three/four pure-pool spending protocol used by both scalar
orientations in the internally matched route. UNCHECKED pending replay.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

namespace SoleInternal

structure ThreeFourPools (v : Valuation) (x y : Good) (S Q : Finset Good) : Prop where
  stock : ScalarStock (pureGoods x y) S Q
  cardS : S.card = 3
  cardQ : Q.card = 4
  floorS : v 0 x ≤ value v 0 S
  floorQ : v 0 x ≤ value v 0 Q
  pairsQ : ∀ T : Finset Good, T ⊆ Q → T.card ≤ 2 → value v 0 T ≤ value v 0 S
  headsB : HeadBound v 1 S (v 1 x) ∧ HeadBound v 1 Q (v 1 x)
  pairsY : ∀ j, (j = 2 ∨ j = 3) → ∀ T : Finset Good,
    (T ⊆ S ∨ T ⊆ Q) → T.card ≤ 2 → value v j T ≤ v j y
  owners : (Buys v 0 S Q ∧ Buys v 1 Q S) ∨ (Buys v 0 Q S ∧ Buys v 1 S Q)

theorem ThreeFourPools.swapY {v : Valuation} {x y : Good} {S Q : Finset Good}
    (p : ThreeFourPools v x y S Q) :
    ThreeFourPools (fun i g => v (Equiv.swap 2 3 i) g) x y S Q := by
  refine ⟨p.stock,p.cardS,p.cardQ,p.floorS,p.floorQ,p.pairsQ,p.headsB,?_,p.owners⟩
  intro j hj T hT hc
  rcases hj with rfl | rfl
  · simpa [value] using p.pairsY 3 (Or.inr rfl) T hT hc
  · simpa [value] using p.pairsY 2 (Or.inl rfl) T hT hc

theorem ThreeFourPools.headsS_Y {v : Valuation} {x y : Good} {S Q : Finset Good}
    (p : ThreeFourPools v x y S Q) (j : Agent) (hj : j = 2 ∨ j = 3) :
    HeadBound v j S (v j y) := by
  intro g hg
  apply p.pairsY j hj (S.erase g) (Or.inl (Finset.erase_subset _ _))
  rw [Finset.card_erase_of_mem hg,p.cardS]

theorem crop_second_to_anchor
    {A B : Finset Good} {x y r : Good}
    (hc : Complete (![A,B,{x},{y}] : Agent → Finset Good)) (hr : r ∈ B) :
    Complete (![A,{x,r},B.erase r,{y}] : Agent → Finset Good) := by
  have hh := complete_move_middle_atom (complete_swap_middle hc) hr
  have he : insert r ({x} : Finset Good) = {x,r} := by
    ext g
    simp [or_comm]
  simpa only [he] using hh

theorem pools_crop_Q_C
    {v : Valuation} {x y : Good} {E F S Q : Finset Good}
    (h : Context v x y E F) (p : ThreeFourPools v x y S Q)
    {r : Good} (hr : r ∈ Q)
    (hCx : v 2 x ≤ value v 2 (Q.erase r))
    (hCr : v 2 r ≤ value v 2 (Q.erase r))
    (hCS : HeadBound v 2 S (value v 2 (Q.erase r))) : HasCompleteEFX v := by
  let N : Finset Good := {x,r}
  let V := Q.erase r
  have hbase := complete_cycle_three (pure_partition_complete h.distinct p.stock)
  have hstock := crop_second_to_anchor hbase hr
  have hVc : V.card = 3 := by rw [Finset.card_erase_of_mem hr,p.cardQ]
  have hrx := (mem_pureGoods.mp (p.stock.right_subset hr)).1
  have floorN : v 1 x ≤ value v 1 N := native_anchor_floor h.nonnegative 1 (by simp [N])
  have h0SV : Buys v 0 S V := by
    intro g hg
    apply p.pairsQ (V.erase g) ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
    rw [Finset.card_erase_of_mem hg,hVc]
  have h1NV : Buys v 1 N V := fun g hg =>
    (head_subset_bound h.nonnegative p.headsB.2 (Finset.erase_subset _ _) g hg).trans floorN
  have hDV : HeadBound v 3 V (v 3 y) := by
    intro g hg
    apply p.pairsY 3 (Or.inr rfl) (V.erase g)
      (Or.inr ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))
    rw [Finset.card_erase_of_mem hg,hVc]
  exact complete_literal_market h.nonnegative S N V y hstock
    (buys_pair_from_native_floor h.nonnegative 0 x (h.favorite 0) Finset.card_le_two p.floorS)
    h0SV (fun g hg => (p.headsB.1 g hg).trans floorN) h1NV hCS
    (pair_head_bound 2 hrx.symm hCx hCr)
    (p.headsS_Y 3 (Or.inr rfl))
    (small_bundle_head_le_favorite v h.nonnegative 3 y (h.favorite 3) N Finset.card_le_two) hDV

theorem pools_native_Q_caps
    {v : Valuation} {x y : Good} {E F S Q : Finset Good}
    (h : Context v x y E F) (p : ThreeFourPools v x y S Q)
    (j : Agent) (hj : j = 2 ∨ j = 3) : HeadBound v j Q (v j y) := by
  intro r hr
  by_contra! hdebt
  apply h.noComplete
  rcases hj with rfl | rfl
  · apply pools_crop_Q_C h p hr
    · exact (h.favorite 2 x).trans hdebt.le
    · exact (h.favorite 2 r).trans hdebt.le
    · exact fun g hg => (p.headsS_Y 2 (Or.inl rfl) g hg).trans hdebt.le
  · apply unpermute_rows_complete_efx (Equiv.swap 2 3)
    apply pools_crop_Q_C h.swapY p.swapY hr
    · simpa [value] using (h.favorite 3 x).trans hdebt.le
    · simpa [value] using (h.favorite 3 r).trans hdebt.le
    · intro g hg
      simpa [value] using (p.headsS_Y 3 (Or.inr rfl) g hg).trans hdebt.le

theorem pools_crop_S_C
    {v : Valuation} {x y : Good} {E F S Q : Finset Good}
    (h : Context v x y E F) (p : ThreeFourPools v x y S Q)
    {r : Good} (hr : r ∈ S)
    (hCx : v 2 x ≤ value v 2 (S.erase r))
    (hCr : v 2 r ≤ value v 2 (S.erase r))
    (hCQ : HeadBound v 2 Q (value v 2 (S.erase r))) : HasCompleteEFX v := by
  let N : Finset Good := {x,r}
  let V := S.erase r
  have hbase := complete_cycle_three (pure_partition_complete h.distinct p.stock)
  have hstock := crop_second_to_anchor (complete_swap_first hbase) hr
  have hVc : V.card = 2 := by rw [Finset.card_erase_of_mem hr,p.cardS]
  have hrx := (mem_pureGoods.mp (p.stock.left_subset hr)).1
  have floorN : v 1 x ≤ value v 1 N := native_anchor_floor h.nonnegative 1 (by simp [N])
  exact complete_literal_market h.nonnegative Q N V y hstock
    (buys_pair_from_native_floor h.nonnegative 0 x (h.favorite 0) Finset.card_le_two p.floorQ)
    (buys_pair_from_native_floor h.nonnegative 0 x (h.favorite 0) hVc.le p.floorQ)
    (fun g hg => (p.headsB.2 g hg).trans floorN)
    (buys_pair_from_native_floor h.nonnegative 1 x (h.favorite 1) hVc.le floorN)
    hCQ (pair_head_bound 2 hrx.symm hCx hCr)
    (pools_native_Q_caps h p 3 (Or.inr rfl))
    (small_bundle_head_le_favorite v h.nonnegative 3 y (h.favorite 3) N Finset.card_le_two)
    (small_bundle_head_le_favorite v h.nonnegative 3 y (h.favorite 3) V hVc.le)

theorem bare_pool_owners
    {v : Valuation} {x y : Good} {E F S Q : Finset Good}
    (h : Context v x y E F) (p : ThreeFourPools v x y S Q)
    (hCS : HeadBound v 2 S (v 2 x)) (hCQ : HeadBound v 2 Q (v 2 x)) :
    HasCompleteEFX v := by
  have hbase := complete_cycle_three (pure_partition_complete h.distinct p.stock)
  have hDS := p.headsS_Y 3 (Or.inr rfl)
  have hDQ := pools_native_Q_caps h p 3 (Or.inr rfl)
  rcases p.owners with ⟨hSQ,hQS⟩ | ⟨hQS,hSQ⟩
  · apply complete_of_two_pure_heads h.nonnegative x y S Q
      (![S,Q,{x},{y}]) hbase
    · intro i
      fin_cases i <;> simp
    · intro i g hg
      fin_cases i
      · exact value_erase_le v h.nonnegative 0 S g hg
      · exact hQS g hg
      · simpa [value] using hCS g hg
      · simpa [value] using hDS g hg
    · intro i g hg
      fin_cases i
      · exact hSQ g hg
      · exact value_erase_le v h.nonnegative 1 Q g hg
      · simpa [value] using hCQ g hg
      · simpa [value] using hDQ g hg
  · apply complete_of_two_pure_heads h.nonnegative x y S Q
      (![Q,S,{x},{y}]) (complete_swap_first hbase)
    · intro i
      fin_cases i <;> simp
    · intro i g hg
      fin_cases i
      · exact hQS g hg
      · exact value_erase_le v h.nonnegative 1 S g hg
      · simpa [value] using hCS g hg
      · simpa [value] using hDS g hg
    · intro i g hg
      fin_cases i
      · exact value_erase_le v h.nonnegative 0 Q g hg
      · exact hSQ g hg
      · simpa [value] using hCQ g hg
      · simpa [value] using hDQ g hg

/-- Full literal 3/4 pool protocol: native y debts are physically spent,
then an actual greatest foreign-x debt determines which pool is cropped. -/
theorem three_four_pools_complete
    {v : Valuation} {x y : Good} {E F S Q : Finset Good}
    (h : Context v x y E F) (p : ThreeFourPools v x y S Q) : HasCompleteEFX v := by
  obtain ⟨a,ha⟩ := exists_best_head v 2 S
    (Finset.card_pos.mp (by rw [p.cardS]; decide))
  obtain ⟨b,hb⟩ := exists_best_head v 2 Q
    (Finset.card_pos.mp (by rw [p.cardQ]; decide))
  by_cases hS : value v 2 (S.erase a) ≤ v 2 x
  · by_cases hQ : value v 2 (Q.erase b) ≤ v 2 x
    · exact bare_pool_owners h p (fun g hg => (ha.bound g hg).trans hS)
        (fun g hg => (hb.bound g hg).trans hQ)
    · exact pools_crop_Q_C h p hb.omitted (lt_of_not_ge hQ).le
        (hb.omitted_le h.nonnegative (by rw [p.cardQ]; decide))
        (fun g hg => (ha.bound g hg).trans (hS.trans (lt_of_not_ge hQ).le))
  · by_cases horder : value v 2 (S.erase a) ≤ value v 2 (Q.erase b)
    · exact pools_crop_Q_C h p hb.omitted ((lt_of_not_ge hS).le.trans horder)
        (hb.omitted_le h.nonnegative (by rw [p.cardQ]; decide))
        (fun g hg => (ha.bound g hg).trans horder)
    · exact pools_crop_S_C h p ha.omitted (lt_of_not_ge hS).le
        (ha.omitted_le h.nonnegative (by rw [p.cardS]; decide))
        (fun g hg => (hb.bound g hg).trans (lt_of_not_ge horder).le)

end SoleInternal

end Pro22TwoClans
