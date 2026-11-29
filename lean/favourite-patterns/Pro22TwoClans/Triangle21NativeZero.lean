import Pro22TwoClans.Triangle21Prices

/-! Native hub-row clean triples in the same-clan 2+1 triangle.
The unique-edge row's possible wide overage is resolved by a physical
mark replacement and the proved high-funding market. UNCHECKED. -/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

theorem swapNative_favorite {v : Valuation} {x y : Good}
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i)) :
    ∀ i, Favorite (swapNativeVal v) i (twoClanAnchors x y i) := by
  intro i
  fin_cases i
  · change Favorite v 1 x
    exact hp 1
  · change Favorite v 0 x
    exact hp 0
  · change Favorite v 2 y
    exact hp 2
  · change Favorite v 3 y
    exact hp 3

namespace SameClanTriangle21

variable {v : Valuation} {x y r p q : Good}

theorem native_mirror_high (h : SameClanTriangle21 v x y r p q)
    {T : Finset Good} {u w : Good} (s : FundedTripleStock v x y T {p,q} u w)
    (hT : T ⊆ pureGoods x y \ ({p,q} : Finset Good)) (hrT : r ∈ T)
    (hlarge : value v 1 ({p,q} : Finset Good) < value v 1 T)
    (hu : v 1 x + v 1 u < value v 1 ({p,q} : Finset Good))
    (hw : v 1 x + v 1 w < value v 1 ({p,q} : Finset Good)) :
    HasCompleteEFX v := by
  let T' := insert p (T.erase r)
  have hpT : p ∉ T := fun ht => (Finset.mem_sdiff.mp (hT ht)).2 (by simp)
  have hqT : q ∉ T := fun ht => (Finset.mem_sdiff.mp (hT ht)).2 (by simp)
  have hpErase : p ∉ T.erase r := fun ht => hpT (Finset.mem_of_mem_erase ht)
  have hT'c : T'.card = 3 := by
    rw [Finset.card_insert_of_notMem hpErase,Finset.card_erase_of_mem hrT,s.triple_card]
  have hT'price : value v 1 T < value v 1 T' := by
    have hOld := value_erase v 1 r T hrT
    have hNew := value_insert v 1 p (T.erase r) hpErase
    change value v 1 T < value v 1 (insert p (T.erase r))
    linarith [h.p_dominates_r_one]
  have hT' : T' ⊆ pureGoods x y \ ({r,q} : Finset Good) := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact Finset.mem_sdiff.mpr ⟨h.p_pure,by simp [h.rp_ne.symm,h.pq_ne]⟩
    · have haT := Finset.mem_of_mem_erase ha
      refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hT haT)).1,?_⟩
      simp only [Finset.mem_insert,Finset.mem_singleton]
      intro hh
      rcases hh with he | he
      · exact (Finset.mem_erase.mp ha).1 he
      · exact hqT (he ▸ haT)
  have hpu : p ≠ u := fun he => s.left_free (by simp [← he])
  have hpw : p ≠ w := fun he => s.right_free (by simp [← he])
  have hstock : ScalarStock (pureGoods x y) T' (insert u (insert w ({r,q} : Finset Good))) := by
    have hP : p ∈ insert u (insert w ({p,q} : Finset Good)) := by simp
    have hh := ((s.stock.transfer hP).symm.transfer (Finset.mem_insert_of_mem hrT)).symm
    have ht : (insert p T).erase r = T' := by
      ext a
      simp only [T',Finset.mem_erase,Finset.mem_insert]
      aesop
    have he : insert r ((insert u (insert w ({p,q} : Finset Good))).erase p) =
        insert u (insert w ({r,q} : Finset Good)) := by
      ext a
      simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
      have hqp := h.pq_ne.symm
      aesop
    simpa only [ht,he] using hh
  have hfree := h.spare_tail_of_r_mem s hrT
  have huF : u ∉ ({r,q} : Finset Good) := by
    have hh := (Finset.mem_sdiff.mp hfree.1).2
    intro hm
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    exact hh (by simp only [Finset.mem_insert,Finset.mem_singleton]; tauto)
  have hwF : w ∉ ({r,q} : Finset Good) := by
    have hh := (Finset.mem_sdiff.mp hfree.2).2
    intro hm
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    exact hh (by simp only [Finset.mem_insert,Finset.mem_singleton]; tauto)
  have hcap := h.clean_pair_caps (mem_paidSupport.mpr ⟨0,h.rq_paid⟩)
  have hpay' : v 1 x ≤ value v 1 T' := h.pq_paid.2.2.trans (hlarge.trans hT'price).le
  have s' : FundedTripleStock (swapNativeVal v) x y T' {r,q} u w := by
    refine ⟨fun i g => h.nonnegative ((Equiv.swap (0 : Agent) 1) i) g,
      h.distinct,swapNative_favorite h.favorite,hT'c,h.rq_paid.2.1,
      s.pads_ne,huF,hwF,hstock,?_,?_,?_,?_⟩
    · simpa [swapNativeVal,value] using hpay'
    · simpa [swapNativeVal,value] using h.rq_paid.2.2
    · intro i
      fin_cases i
      · change HeadBound v 1 T' (v 1 x)
        exact hcap.head 1 T' hT' (by omega)
      · change HeadBound v 0 T' (v 0 x)
        exact hcap.head 0 T' hT' (by omega)
      · change HeadBound v 2 T' (v 2 y)
        exact hcap.head 2 T' hT' (by omega)
      · change HeadBound v 3 T' (v 3 y)
        exact hcap.head 3 T' hT' (by omega)
    · intro i
      fin_cases i
      · change value v 1 ({u,w} : Finset Good) ≤ v 1 x
        exact s.spare_pair 1
      · change value v 0 ({u,w} : Finset Good) ≤ v 0 x
        exact s.spare_pair 0
      · change value v 2 ({u,w} : Finset Good) ≤ v 2 y
        exact s.spare_pair 2
      · change value v 3 ({u,w} : Finset Good) ≤ v 3 y
        exact s.spare_pair 3
  apply unpermute_rows_complete_efx (Equiv.swap (0 : Agent) 1)
  apply s'.high_funding_complete
  · simpa [swapNativeVal,value] using h.rq_below_one.le.trans hpay'
  · intro a ha
    have haLow : v 1 x + v 1 a < value v 1 ({p,q} : Finset Good) := by
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hu
      · have he : a = w := Finset.mem_singleton.mp ha
        simpa only [he] using hw
    have hh : v 1 x + v 1 a ≤ value v 1 T' := haLow.le.trans (hlarge.trans hT'price).le
    simpa [swapNativeVal,value] using hh
  · intro a ha g hg
    have haL : a ∈ pureGoods x y := by
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact s.left_pure
      · exact (Finset.mem_singleton.mp ha).symm ▸ s.right_pure
    have haF : a ∉ ({r,q} : Finset Good) := by
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact huF
      · exact (Finset.mem_singleton.mp ha).symm ▸ hwF
    have hh := h.foreign_pair_caps 3 (by simp) ((insert a ({r,q} : Finset Good)).erase g)
      (fun z hz => by
        rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hz) with rfl | hz
        · exact haL
        · exact h.rq_paid.1 hz)
      (by rw [Finset.card_erase_of_mem hg,Finset.card_insert_of_notMem haF,h.rq_paid.2.1])
    change value v 3 ((insert a ({r,q} : Finset Good)).erase g) ≤ v 3 y
    exact hh

theorem funded_r_top_complete (h : SameClanTriangle21 v x y r p q)
    (hno : ¬ HasCompleteEFX v) {T : Finset Good}
    (hT : TopPhysicalSubset v 0 (pureGoods x y \ ({p,q} : Finset Good)) 3 T)
    (hpay : v 0 x ≤ value v 0 T) : HasCompleteEFX v := by
  classical
  have hEs := mem_paidSupport.mpr (show ∃ i,
    NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i {p,q} from ⟨1,h.pq_paid⟩)
  obtain ⟨u,w,s⟩ := exists_funded_triple_stock h.nonnegative h.distinct h.favorite
    hT.subset hT.card h.pq_paid hpay (h.clean_pair_caps hEs)
  have hrT := h.top_r_mem hT
  have hspare := h.spare_tail_of_r_mem s hrT
  have hQzero (a : Good) (ha : a ∈ ({u,w} : Finset Good)) :
      HeadBound v 0 (insert a ({p,q} : Finset Good)) (value v 0 T) := by
    have haO : a ∈ tails x y r p q := by
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hspare.1
      · exact (Finset.mem_singleton.mp ha).symm ▸ hspare.2
    have haE : a ∉ ({p,q} : Finset Good) := by
      have hh := (Finset.mem_sdiff.mp haO).2
      intro he
      exact hh (Finset.mem_insert_of_mem he)
    intro g hg
    apply (h.hub_free_zero_cap ((insert a ({p,q} : Finset Good)).erase g) ?_ ?_ ?_).trans hpay
    · intro z hz
      rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hz) with rfl | hz
      · exact (Finset.mem_sdiff.mp haO).1
      · exact h.pq_paid.1 hz
    · rw [Finset.card_erase_of_mem hg,Finset.card_insert_of_notMem haE,h.pq_paid.2.1]
    · intro hr
      have hr' := Finset.mem_of_mem_erase hr
      rcases Finset.mem_insert.mp hr' with he | he
      · exact (Finset.mem_sdiff.mp haO).2 (by simp [← he])
      · simpa [h.rp_ne,h.rq_ne] using he
  have hQthree (a : Good) (ha : a ∈ ({u,w} : Finset Good)) :
      HeadBound v 3 (insert a ({p,q} : Finset Good)) (v 3 y) := by
    have haM : a ∈ (pureGoods x y \ ({p,q} : Finset Good)) \ T := by
      rw [SharedReserveContext.pool_omission_pair s]
      exact ha
    have haE := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp haM).1).2
    intro g hg
    apply h.foreign_pair_caps 3 (by simp) ((insert a ({p,q} : Finset Good)).erase g)
    · intro z hz
      rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hz) with rfl | hz
      · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp haM).1).1
      · exact h.pq_paid.1 hz
    · rw [Finset.card_erase_of_mem hg,Finset.card_insert_of_notMem haE,h.pq_paid.2.1]
  have hWideThree (a : Good) (ha : a ∈ ({u,w} : Finset Good)) :
      HeadBound v 3 (insert a T) (v 3 y) := by
    have haM : a ∈ (pureGoods x y \ ({p,q} : Finset Good)) \ T := by
      rw [SharedReserveContext.pool_omission_pair s]
      exact ha
    intro g hg
    apply h.native_three_cap_foreign hno hEs 3 (by simp) ((insert a T).erase g)
    · intro z hz
      rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hz) with rfl | hz
      · exact (Finset.mem_sdiff.mp haM).1
      · exact hT.subset hz
    · rw [Finset.card_erase_of_mem hg,
        Finset.card_insert_of_notMem (Finset.mem_sdiff.mp haM).2,s.triple_card]
  by_cases hu3 : v 3 y ≤ value v 3 ({u,x} : Finset Good)
  · exact s.foreign_funded hu3
  by_cases hw3 : v 3 y ≤ value v 3 ({w,x} : Finset Good)
  · exact s.swapPads.foreign_funded hw3
  by_cases hu1 : value v 1 ({p,q} : Finset Good) ≤ v 1 x + v 1 u
  · by_cases ho : v 1 w ≤ v 1 u
    · exact s.padding_complete hu1 ho (hQzero w (by simp)) (hQthree w (by simp))
    · exact s.swapPads.padding_complete
        (hu1.trans (add_le_add_right (lt_of_not_ge ho).le (v 1 x))) (lt_of_not_ge ho).le
        (hQzero u (by simp)) (hQthree u (by simp))
  by_cases hw1 : value v 1 ({p,q} : Finset Good) ≤ v 1 x + v 1 w
  · by_cases ho : v 1 u ≤ v 1 w
    · exact s.swapPads.padding_complete hw1 ho (hQzero u (by simp)) (hQthree u (by simp))
    · exact s.padding_complete
        (hw1.trans (add_le_add_right (lt_of_not_ge ho).le (v 1 x))) (lt_of_not_ge ho).le
        (hQzero w (by simp)) (hQthree w (by simp))
  have huLow := lt_of_not_ge hu1
  have hwLow := lt_of_not_ge hw1
  by_cases hT1 : value v 1 T ≤ value v 1 ({p,q} : Finset Good)
  · have width1 (a : Good) (ha : a ∈ ({u,w} : Finset Good)) :
        HeadBound v 1 (insert a T) (value v 1 ({p,q} : Finset Good)) := by
      have haM : a ∈ (pureGoods x y \ ({p,q} : Finset Good)) \ T := by
        rw [SharedReserveContext.pool_omission_pair s]
        exact ha
      have haLow : v 1 x + v 1 a < value v 1 ({p,q} : Finset Good) := by
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact huLow
        · exact (Finset.mem_singleton.mp ha).symm ▸ hwLow
      exact h.unique_pair_small_spare_width hT.subset hT.card
        (Finset.mem_sdiff.mp haM).2 haLow _ h.pq_paid.2.2 hT1
    by_cases hu0 : v 0 x + v 0 u ≤ value v 0 T
    · by_cases hw0 : v 0 x + v 0 w ≤ value v 0 T
      · apply s.native_three_complete
        · intro a ha
          rcases Finset.mem_insert.mp ha with rfl | ha
          · exact hu0
          · exact (Finset.mem_singleton.mp ha).symm ▸ hw0
        · intro a ha
          rcases Finset.mem_insert.mp ha with rfl | ha
          · exact huLow.le
          · exact (Finset.mem_singleton.mp ha).symm ▸ hwLow.le
        · intro a ha
          rcases Finset.mem_insert.mp ha with rfl | ha
          · simpa [value,(mem_pureGoods.mp s.left_pure).1,add_comm] using (lt_of_not_ge hu3).le
          · have he : a = w := Finset.mem_singleton.mp ha
            subst a
            simpa [value,(mem_pureGoods.mp s.right_pure).1,add_comm] using (lt_of_not_ge hw3).le
      · exact s.swapPads.thin_complete (lt_of_not_ge hw0).le
          (hT.wide_heads (Finset.mem_sdiff.mp (SharedReserveContext.spare_in_pool s).1).1
            (Finset.mem_sdiff.mp (SharedReserveContext.spare_in_pool s).1).2)
          (width1 u (by simp)) (hWideThree u (by simp))
    · exact s.thin_complete (lt_of_not_ge hu0).le
        (hT.wide_heads (Finset.mem_sdiff.mp (SharedReserveContext.spare_in_pool s).2).1
          (Finset.mem_sdiff.mp (SharedReserveContext.spare_in_pool s).2).2)
        (width1 w (by simp)) (hWideThree w (by simp))
  · exact h.native_mirror_high s hT.subset hrT (lt_of_not_ge hT1) huLow hwLow

end SameClanTriangle21
end Pro22TwoClans

