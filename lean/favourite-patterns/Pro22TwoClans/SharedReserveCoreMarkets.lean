import Pro22TwoClans.SharedReserveCore

/-! The complete shared-reserve top-three selector, including its
single nonrecursive mirror, with only the cutter's conditional raw
padding invoice. UNCHECKED. -/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

namespace SharedReserveCore

variable {v : Valuation} {x y : Good} {E : Finset Good}

theorem thin_escape (h : SharedReserveCore v x y E)
    (hno : ¬ HasCompleteEFX v) {T : Finset Good} {u w : Good}
    (s : FundedTripleStock v x y T E u w)
    (hT : TopPhysicalSubset v 0 (pureGoods x y \ E) 3 T)
    (hu : v 1 x + v 1 u < value v 1 E)
    (hw : v 1 x + v 1 w < value v 1 E)
    (hthin : value v 0 T ≤ v 0 x + v 0 u) : HasCompleteEFX v := by
  classical
  have hws := (spare_in_pool s).2
  by_cases hTE : value v 1 T ≤ value v 1 E
  · apply s.thin_complete hthin
      (hT.wide_heads (Finset.mem_sdiff.mp hws).1 (Finset.mem_sdiff.mp hws).2)
    · apply wide_heads_from_pair_cap 1 s.triple_card (Finset.mem_sdiff.mp hws).2
        (v 1 x) _ ?_ hTE hw.le
      intro P hP hc
      exact h.pair_caps 1 P (hP.trans hT.subset) hc
    · exact h.wide_foreign_heads hno s w (by simp)
  · obtain ⟨T',hT'⟩ := exists_top_physical_subset v 1 (pureGoods x y \ E) 3
      (by rw [h.pool_card]; decide)
    have hlarge : value v 1 E < value v 1 T' :=
      (lt_of_not_ge hTE).trans_le (hT'.greatest T hT.subset hT.card)
    have hpay : v 1 x ≤ value v 1 T' := (h.paid 1 (by simp)).2.2.trans hlarge.le
    have hnop : ¬ HasCompleteEFX (swapNativeVal v) := by
      intro hc
      exact hno (unpermute_rows_complete_efx (Equiv.swap (0 : Agent) 1) hc)
    have hpay' : swapNativeVal v 0 x ≤ value (swapNativeVal v) 0 T' := by
      simpa [swapNativeVal,value] using hpay
    obtain ⟨a,b,s'⟩ := exists_funded_triple_stock h.swap.nonnegative h.distinct
      h.swap.favorite hT'.subset hT'.card (h.swap.paid 1 (by simp)) hpay' h.swap.pair_caps
    have hraw' : value (swapNativeVal v) 0 E ≤ value (swapNativeVal v) 0 T' := by
      simpa [swapNativeVal,value] using hlarge.le
    have hmargin' : ∀ c ∈ ({a,b} : Finset Good),
        swapNativeVal v 0 x + swapNativeVal v 0 c ≤ value (swapNativeVal v) 0 T' := by
      intro c hc
      have hcM : c ∈ (pureGoods x y \ E) \ T' := by
        rw [pool_omission_pair s']
        exact hc
      obtain ⟨d,hd,hprice⟩ := hT'.omitted_le_old_omission hT.subset hT.card
        (Finset.mem_sdiff.mp hcM).1 (Finset.mem_sdiff.mp hcM).2
      rw [pool_omission_pair s] at hd
      have hdLow : v 1 x + v 1 d < value v 1 E := by
        rcases Finset.mem_insert.mp hd with rfl | hd
        · exact hu
        · have he : d = w := Finset.mem_singleton.mp hd
          simpa only [he] using hw
      have hh : v 1 x + v 1 c ≤ value v 1 T' := by linarith
      simpa [swapNativeVal,value] using hh
    apply unpermute_rows_complete_efx (Equiv.swap (0 : Agent) 1)
    exact s'.high_funding_complete hraw' hmargin' (h.swap.padded_foreign_heads s')

/-- The exact generalized short selector. Its priority is the hand
proof's choice of a row whose physical top-three exceeds its raw reserve,
if such a row exists. The mirror below is a proved terminal, not recursion. -/
theorem funded_top_complete (h : SharedReserveCore v x y E)
    (hno : ¬ HasCompleteEFX v) {T : Finset Good}
    (hT : TopPhysicalSubset v 0 (pureGoods x y \ E) 3 T)
    (hpay : v 0 x ≤ value v 0 T)
    (hpriority : value v 0 T ≤ value v 0 E →
      ∀ U : Finset Good, U ⊆ pureGoods x y \ E → U.card = 3 → value v 1 U ≤ value v 1 E)
    (hpad : value v 0 E < value v 0 T → ∀ a ∈ (pureGoods x y \ E) \ T,
      HeadBound v 0 (insert a E) (value v 0 E)) :
    HasCompleteEFX v := by
  classical
  obtain ⟨u,w,s⟩ := exists_funded_triple_stock h.nonnegative h.distinct h.favorite
    hT.subset hT.card (h.paid 1 (by simp)) hpay h.pair_caps
  by_cases hu3 : v 3 y ≤ value v 3 ({u,x} : Finset Good)
  · exact s.foreign_funded hu3
  by_cases hw3 : v 3 y ≤ value v 3 ({w,x} : Finset Good)
  · exact s.swapPads.foreign_funded hw3
  by_cases hu1 : value v 1 E ≤ v 1 x + v 1 u
  · by_cases horder : v 1 w ≤ v 1 u
    · exact h.padding_escape hno s hT hpriority hpad hu1 horder
    · exact h.padding_escape hno s.swapPads hT hpriority hpad
        (hu1.trans (by linarith [(lt_of_not_ge horder).le])) (lt_of_not_ge horder).le
  by_cases hw1 : value v 1 E ≤ v 1 x + v 1 w
  · by_cases horder : v 1 u ≤ v 1 w
    · exact h.padding_escape hno s.swapPads hT hpriority hpad hw1 horder
    · exact h.padding_escape hno s hT hpriority hpad
        (hw1.trans (by linarith [(lt_of_not_ge horder).le])) (lt_of_not_ge horder).le
  have huLow := lt_of_not_ge hu1
  have hwLow := lt_of_not_ge hw1
  by_cases hu0 : v 0 x + v 0 u ≤ value v 0 T
  · by_cases hw0 : v 0 x + v 0 w ≤ value v 0 T
    · apply s.native_three_complete
      · intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact hu0
        · have he : a = w := Finset.mem_singleton.mp ha
          simpa only [he] using hw0
      · intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact huLow.le
        · have he : a = w := Finset.mem_singleton.mp ha
          simpa only [he] using hwLow.le
      · intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · simpa [value,(mem_pureGoods.mp s.left_pure).1,add_comm] using (lt_of_not_ge hu3).le
        · have he : a = w := Finset.mem_singleton.mp ha
          subst a
          simpa [value,(mem_pureGoods.mp s.right_pure).1,add_comm] using (lt_of_not_ge hw3).le
    · exact h.thin_escape hno s.swapPads hT hwLow huLow (lt_of_not_ge hw0).le
  · exact h.thin_escape hno s hT huLow hwLow (lt_of_not_ge hu0).le

end SharedReserveCore
end Pro22TwoClans

