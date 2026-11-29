import Pro22TwoClans.SoleInternalPools

/-!
Close the fixed-E scalar shapes after all residual native B-triple
markets have been spent. UNCHECKED pending pinned Lean replay.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

namespace SoleInternal

theorem E_outside_pair_caps
    {v : Valuation} {x y : Good} {E F : Finset Good} (h : Context v x y E F)
    (i : Agent) (hi : i ≠ 0) {P : Finset Good}
    (hP : P ⊆ E ∪ outside x y E F) (hcP : P.card ≤ 2) :
    value v i P ≤ v i (twoClanAnchors x y i) := by
  have hdis : Disjoint E (outside x y E F) := by
    apply Finset.disjoint_left.mpr
    intro g hg hg'
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hg').1).2 hg
  have hsize : 2 ≤ (E ∪ outside x y E F).card := by
    rw [Finset.card_union_of_disjoint hdis,h.paidE.2.1,h.outside_card]
    decide
  obtain ⟨Q,hPQ,hQP,hQc⟩ := Finset.exists_subsuperset_card_eq hP hcP hsize
  have hQp : Q ⊆ pureGoods x y := hQP.trans (Finset.union_subset h.paidE.1 h.outside_pure)
  apply (value_subset_monotone h.nonnegative i hPQ).trans
  by_cases hQE : Q ⊆ E
  · exact (value_subset_monotone h.nonnegative i hQE).trans (raw_E_cap_other h i hi).le
  · obtain ⟨t,ht,htE⟩ : ∃ t ∈ Q, t ∉ E := by
      by_contra! hh
      exact hQE hh
    have htO : t ∈ outside x y E F := (Finset.mem_union.mp (hQP ht)).resolve_left htE
    exact (exterior_pair_cap_other h i hi hQp hQc ht htO).le

theorem residual_four_heads_B
    {v : Valuation} {x y : Good} {E F : Finset Good} (h : Context v x y E F)
    {T : Finset Good} (hT : T ⊆ residual x y E) (hcT : T.card ≤ 4) :
    HeadBound v 1 T (v 1 x) := by
  intro g hg
  apply residual_three_caps_B h ((Finset.erase_subset _ _).trans hT)
  rw [Finset.card_erase_of_mem hg]
  omega

theorem scalar_pool_owners
    {v : Valuation} (hn : Nonnegative v) {S Q : Finset Good}
    (hscalar : ScalarEFX v 0 S Q) :
    (Buys v 0 S Q ∧ Buys v 1 Q S) ∨ (Buys v 0 Q S ∧ Buys v 1 S Q) := by
  by_cases h : value v 1 S ≤ value v 1 Q
  · exact Or.inl ⟨hscalar.2,buys_of_whole_le hn 1 h⟩
  · exact Or.inr ⟨hscalar.1,buys_of_whole_le hn 1 (lt_of_not_ge h).le⟩

theorem one_pad_scalar_complete
    {v : Valuation} {x y t : Good} {E F Q : Finset Good} (h : Context v x y E F)
    (ht : t ∈ outside x y E F)
    (c : FixedCut v x y E F (insert t E) Q)
    (hQ : Q = (residual x y E).erase t) : HasCompleteEFX v := by
  have htR := (Finset.mem_sdiff.mp ht).1
  have htE := (Finset.mem_sdiff.mp htR).2
  have hcS : (insert t E).card = 3 := by rw [Finset.card_insert_of_notMem htE,h.paidE.2.1]
  have hQR : Q ⊆ residual x y E := by rw [hQ]; exact Finset.erase_subset _ _
  have hcQ : Q.card = 4 := by rw [hQ,Finset.card_erase_of_mem htR,h.residual_card]
  have hES : value v 0 E ≤ value v 0 (insert t E) :=
    value_subset_monotone h.nonnegative 0 (Finset.subset_insert _ _)
  have hSO : insert t E ⊆ E ∪ outside x y E F := Finset.insert_subset_iff.mpr
    ⟨Finset.mem_union_right E ht,Finset.subset_union_left⟩
  apply three_four_pools_complete h
  refine ⟨c.stock,hcS,hcQ,c.floorP,c.floorQ,?_,?_,?_,scalar_pool_owners h.nonnegative c.scalar⟩
  · intro T hT hc
    exact (residual_pair_caps h (hT.trans hQR) hc).1.trans hES
  · exact ⟨(E_padded_heads h ht).2 1 (by decide),residual_four_heads_B h hQR hcQ.le⟩
  · intro j hj T hT hc
    have hj0 : j ≠ 0 := by rcases hj with rfl | rfl <;> decide
    have hjy : twoClanAnchors x y j = y := by rcases hj with rfl | rfl <;> rfl
    rcases hT with hT | hT
    · simpa only [hjy] using E_outside_pair_caps h j hj0 (hT.trans hSO) hc
    · simpa only [hjy] using (residual_pair_caps h (hT.trans hQR) hc).2 j hj0

theorem two_pad_core_omission_heads
    {v : Valuation} {x y d e b : Good} {E F : Finset Good} (h : Context v x y E F)
    (hd : d ∈ outside x y E F) (he : e ∈ outside x y E F) (hde : d ≠ e)
    (hb : b ∈ E) :
    HeadBound v 0 ((insert e (insert d E)).erase b) (value v 0 E) ∧
      value v 0 E ≤ value v 0 ({x,b} : Finset Good) := by
  have hrem : (E.erase b).card = 1 := by rw [Finset.card_erase_of_mem hb,h.paidE.2.1]
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hrem
  have ham : a ∈ E.erase b := by rw [ha]; simp
  have haE := Finset.mem_of_mem_erase ham
  have hab := (Finset.mem_erase.mp ham).1
  have hE : E = {b,a} := by
    calc E = insert b (E.erase b) := (Finset.insert_erase hb).symm
         _ = {b,a} := by rw [ha]
  have hdE := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hd).1).2
  have heE := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp he).1).2
  have hdb : d ≠ b := fun hh => hdE (hh.symm ▸ hb)
  have heb : e ≠ b := fun hh => heE (hh.symm ▸ hb)
  have hda : d ≠ a := fun hh => hdE (hh.symm ▸ haE)
  have hea : e ≠ a := fun hh => heE (hh.symm ▸ haE)
  have hW : (insert e (insert d E)).erase b = insert a ({d,e} : Finset Good) := by
    rw [hE]
    ext g
    simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
    aesop
  have hEv : value v 0 E = v 0 b + v 0 a := by rw [hE]; simp [value,hab.symm]
  have hdbv := exterior_below_E h hd hb
  have hebv := exterior_below_E h he hb
  have hdav := exterior_below_E h hd haE
  have heav := exterior_below_E h he haE
  constructor
  · rw [hW]
    apply head_insert_pair_le 0
      (show ({d,e} : Finset Good).card = 2 by simp [Finset.card_insert_of_notMem,hde])
      a (by simp [hda.symm,hea.symm]) _
    · rw [hEv]
      simp only [value,Finset.sum_pair hde]
      linarith
    · intro t ht
      rw [hEv]
      rcases Finset.mem_insert.mp ht with hh | hh
      · subst t
        linarith
      · have hh' : t = e := Finset.mem_singleton.mp hh
        subst t
        linarith
  · have hbx := (mem_pureGoods.mp (h.paidE.1 hb)).1
    rw [hEv]
    simp only [value,Finset.sum_pair hbx.symm]
    have hfa := h.favorite 0 a
    change v 0 a ≤ v 0 x at hfa
    linarith

theorem two_pad_core_debt_complete
    {v : Valuation} {x y d e b : Good} {E F S : Finset Good} (h : Context v x y E F)
    (hd : d ∈ outside x y E F) (he : e ∈ outside x y E F) (hde : d ≠ e)
    (c : FixedCut v x y E F (insert e (insert d E)) S)
    (hS : S = ((residual x y E).erase d).erase e)
    (hb : b ∈ E) (hpaid : v 1 x ≤ value v 1 ((insert e (insert d E)).erase b)) :
    HasCompleteEFX v := by
  let P := insert e (insert d E)
  let W := P.erase b
  let N : Finset Good := {x,b}
  have hdR := (Finset.mem_sdiff.mp hd).1
  have heR := (Finset.mem_sdiff.mp he).1
  have hdE := (Finset.mem_sdiff.mp hdR).2
  have heE := (Finset.mem_sdiff.mp heR).2
  have hbP : b ∈ P := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hb)
  have hPc : P.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [heE,hde.symm]),
      Finset.card_insert_of_notMem hdE,h.paidE.2.1]
  have hSc : S.card = 3 := by
    rw [hS,Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hde.symm,heR⟩),
      Finset.card_erase_of_mem hdR,h.residual_card]
  have hSR : S ⊆ residual x y E := by
    rw [hS]
    exact (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hPO : P ⊆ E ∪ outside x y E F := Finset.insert_subset_iff.mpr
    ⟨Finset.mem_union_right E he,Finset.insert_subset_iff.mpr
      ⟨Finset.mem_union_right E hd,Finset.subset_union_left⟩⟩
  have hWc : W.card = 3 := by rw [Finset.card_erase_of_mem hbP,hPc]
  have hbase := complete_cycle_three (pure_partition_complete h.distinct c.stock)
  have hstock : Complete (![S,W,N,{y}] : Agent → Finset Good) :=
    complete_swap_middle (crop_second_to_anchor (complete_swap_first hbase) hbP)
  have hWN := two_pad_core_omission_heads h hd he hde hb
  have floorN (i : Agent) : v i x ≤ value v i N := native_anchor_floor h.nonnegative i (by simp [N])
  have hSW : Buys v 0 S W := head_subset_bound h.nonnegative c.scalar.1 (Finset.erase_subset _ _)
  have hSN : Buys v 0 S N := buys_pair_from_native_floor h.nonnegative 0 x
    (h.favorite 0) Finset.card_le_two c.floorQ
  have hNS : Buys v 0 N S := fun g hg =>
    ((residual_heads h hSR hSc.le).1 g hg).trans hWN.2
  have hNW : Buys v 0 N W := fun g hg => (hWN.1 g hg).trans hWN.2
  have hWcaps (i : Agent) (hi : i ≠ 0) : HeadBound v i W (v i (twoClanAnchors x y i)) := by
    intro g hg
    apply E_outside_pair_caps h i hi
      (((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)).trans hPO)
    rw [Finset.card_erase_of_mem hg,hWc]
  have h1WS : Buys v 1 W S := fun g hg =>
    ((residual_heads h hSR hSc.le).2 1 (by decide) g hg).trans hpaid
  have h1WN : Buys v 1 W N := buys_pair_from_native_floor h.nonnegative 1 x
    (h.favorite 1) Finset.card_le_two hpaid
  have h1NS : Buys v 1 N S := fun g hg =>
    ((residual_heads h hSR hSc.le).2 1 (by decide) g hg).trans (floorN 1)
  have h1NW : Buys v 1 N W := fun g hg => (hWcaps 1 (by decide) g hg).trans (floorN 1)
  apply three_packet_market h.nonnegative S W N y hstock
  · exact Or.inr ⟨hNW,hNS,h1WN,h1WS⟩
  · exact Or.inl ⟨hSN,hSW,h1NS,h1NW⟩
  · exact Or.inl ⟨hSW,hSN,h1WS,h1WN⟩
  · exact (residual_heads h hSR hSc.le).2 3 (by decide)
  · exact hWcaps 3 (by decide)
  · exact small_bundle_head_le_favorite v h.nonnegative 3 y (h.favorite 3) N Finset.card_le_two

theorem external_omission_market
    {v : Valuation} {x y b t : Good} {E F P S : Finset Good} (h : Context v x y E F)
    (hst : ScalarStock (pureGoods x y) P S) (hcP : P.card = 4) (hcS : S.card = 3)
    (hSR : S ⊆ residual x y E) (hEP : E ⊆ P)
    (hPS : HeadBound v 0 P (value v 0 S)) (hfloorS : v 0 x ≤ value v 0 S)
    (hb : b ∈ P) (hbE : b ∉ E) (ht : t ∈ outside x y E F)
    (hW : P.erase b = insert t E) (hpaid : v 1 x ≤ value v 1 (P.erase b)) :
    HasCompleteEFX v := by
  let W := insert t E
  let V := insert b S
  have htE := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ht).1).2
  have hbR : b ∈ residual x y E := Finset.mem_sdiff.mpr ⟨hst.left_subset hb,hbE⟩
  have hbS : b ∉ S := Finset.disjoint_left.mp hst.disjoint hb
  have hWc : W.card = 3 := by rw [Finset.card_insert_of_notMem htE,h.paidE.2.1]
  have hVc : V.card = 4 := by rw [Finset.card_insert_of_notMem hbS,hcS]
  have hVR : V ⊆ residual x y E := Finset.insert_subset_iff.mpr ⟨hbR,hSR⟩
  have hWst : ScalarStock (pureGoods x y) W V := by
    simpa only [hW] using (hst.symm.transfer hb).symm
  have hEW : value v 0 E ≤ value v 0 W :=
    value_subset_monotone h.nonnegative 0 (Finset.subset_insert _ _)
  have hES : value v 0 E ≤ value v 0 S := proper_subset_head_bound h.nonnegative hPS hEP
    (by rw [h.paidE.2.1,hcP]; decide)
  have hSV : value v 0 S ≤ value v 0 V :=
    value_subset_monotone h.nonnegative 0 (Finset.subset_insert _ _)
  have hWO : W ⊆ E ∪ outside x y E F := Finset.insert_subset_iff.mpr
    ⟨Finset.mem_union_right E ht,Finset.subset_union_left⟩
  have hWpaid : v 1 x ≤ value v 1 W := by simpa only [hW] using hpaid
  have hWH := E_padded_heads h ht
  have hVH := residual_four_heads_B h hVR hVc.le
  apply three_four_pools_complete h
  refine ⟨hWst,hWc,hVc,h.paidE.2.2.trans hEW,hfloorS.trans hSV,?_,?_,?_,?_⟩
  · intro T hT hc
    exact (residual_pair_caps h (hT.trans hVR) hc).1.trans hEW
  · exact ⟨hWH.2 1 (by decide),hVH⟩
  · intro j hj T hT hc
    have hj0 : j ≠ 0 := by rcases hj with rfl | rfl <;> decide
    have hjy : twoClanAnchors x y j = y := by rcases hj with rfl | rfl <;> rfl
    rcases hT with hT | hT
    · simpa only [hjy] using E_outside_pair_caps h j hj0 (hT.trans hWO) hc
    · simpa only [hjy] using (residual_pair_caps h (hT.trans hVR) hc).2 j hj0
  · exact Or.inr ⟨fun g hg => ((hWH.1 g hg).trans hES).trans hSV,
      fun g hg => (hVH g hg).trans hWpaid⟩

theorem two_pad_scalar_complete
    {v : Valuation} {x y d e : Good} {E F S : Finset Good} (h : Context v x y E F)
    (hd : d ∈ outside x y E F) (he : e ∈ outside x y E F) (hde : d ≠ e)
    (c : FixedCut v x y E F (insert e (insert d E)) S)
    (hS : S = ((residual x y E).erase d).erase e) : HasCompleteEFX v := by
  let P := insert e (insert d E)
  have hdR := (Finset.mem_sdiff.mp hd).1
  have heR := (Finset.mem_sdiff.mp he).1
  have hdE := (Finset.mem_sdiff.mp hdR).2
  have heE := (Finset.mem_sdiff.mp heR).2
  have heEd : e ∉ insert d E := by simp [heE,hde.symm]
  have hPc : P.card = 4 := by
    rw [Finset.card_insert_of_notMem heEd,Finset.card_insert_of_notMem hdE,h.paidE.2.1]
  have hSc : S.card = 3 := by
    rw [hS,Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hde.symm,heR⟩),
      Finset.card_erase_of_mem hdR,h.residual_card]
  have hSR : S ⊆ residual x y E := by
    rw [hS]
    exact (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hEP : E ⊆ P := (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  have hPO : P ⊆ E ∪ outside x y E F := Finset.insert_subset_iff.mpr
    ⟨Finset.mem_union_right E he,Finset.insert_subset_iff.mpr
      ⟨Finset.mem_union_right E hd,Finset.subset_union_left⟩⟩
  by_cases hBP : HeadBound v 1 P (v 1 x)
  · apply three_four_pools_complete h
    refine ⟨c.stock.symm,hSc,hPc,c.floorQ,c.floorP,?_,?_,?_,
      scalar_pool_owners h.nonnegative ⟨c.scalar.2,c.scalar.1⟩⟩
    · intro T hT hc
      exact proper_subset_head_bound h.nonnegative c.scalar.1 hT (by rw [hPc]; omega)
    · exact ⟨(residual_heads h hSR hSc.le).2 1 (by decide),hBP⟩
    · intro j hj T hT hc
      have hj0 : j ≠ 0 := by rcases hj with rfl | rfl <;> decide
      have hjy : twoClanAnchors x y j = y := by rcases hj with rfl | rfl <;> rfl
      rcases hT with hT | hT
      · simpa only [hjy] using (residual_pair_caps h (hT.trans hSR) hc).2 j hj0
      · simpa only [hjy] using E_outside_pair_caps h j hj0 (hT.trans hPO) hc
  · obtain ⟨b,hb⟩ := exists_best_head v 1 P
      (Finset.card_pos.mp (by rw [hPc]; decide))
    have hpaid : v 1 x ≤ value v 1 (P.erase b) := by
      by_contra! hbad
      exact hBP (fun g hg => (hb.bound g hg).trans hbad.le)
    by_cases hbE : b ∈ E
    · exact two_pad_core_debt_complete h hd he hde c hS hbE hpaid
    · rcases Finset.mem_insert.mp hb.omitted with hbe | hbd
      · subst b
        have hW : P.erase e = insert d E := Finset.erase_insert heEd
        exact external_omission_market h c.stock hPc hSc hSR hEP c.scalar.1 c.floorQ
          hb.omitted heE hd hW hpaid
      · rcases Finset.mem_insert.mp hbd with hbd | hb'
        · subst b
          have hW : P.erase d = insert e E := by
            ext g
            simp only [P,Finset.mem_erase,Finset.mem_insert]
            aesop
          exact external_omission_market h c.stock hPc hSc hSR hEP c.scalar.1 c.floorQ
            hb.omitted hdE he hW hpaid
        · exact False.elim (hbE hb')

end SoleInternal

end Pro22TwoClans
