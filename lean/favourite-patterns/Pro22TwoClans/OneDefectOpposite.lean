import Pro22TwoClans.OneDefectOppositeReserve

/-!
Complete original-price opposite-disjoint exit, including its underfunded
X-holder entrance. The sole altered hand step is the proved whole-D-bank
exchange; no original X native floor is assumed in the general theorem.
                                                
-/

set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

namespace Pro22TwoClans
open EFXThirdMethod.Foundation EFXFourThird

namespace OneDefect

/-- Literal generalized entrance used by all three pinned one-defect
routers. T can be below x at its current X holder: its two actual
incoming guards are the assumptions, while U is strictly paid at D. -/
theorem opposite_guarded_complete
    {v : Valuation} {x y t : Good} {T U : Finset Good}
    (h : Context v x y) (s : TripleStock x y T U t)
    (hpaid : v 3 y < value v 3 U)
    (hAU : Buys v 0 T U)
    (hAN : Buys v 0 T ({y,t} : Finset Good)) :
    HasCompleteEFX v := by
  classical
  obtain ⟨a,ha⟩ := SoleInternal.exists_best_head v 2 T
    (Finset.card_pos.mp (by rw [s.left_card]; decide))
  obtain ⟨b,hb⟩ := SoleInternal.exists_best_head v 2 U
    (Finset.card_pos.mp (by rw [s.right_card]; decide))
  let P := T.erase a
  let E := U.erase b
  have hPhead : HeadBound v 2 T (value v 2 P) := ha.bound
  have hEhead : HeadBound v 2 U (value v 2 E) := hb.bound
  have hty := (mem_pureGoods.mp s.spare_pure).2
  have hN : value v 2 ({y,t} : Finset Good) = v 2 y + v 2 t := by
    simp [value,hty.symm]
  by_cases hPE : value v 2 P ≤ value v 2 E
  · by_cases hEN : value v 2 E ≤ value v 2 ({y,t} : Finset Good)
    · apply complete_bare_X h T {y,t} U (s.complete h.distinct)
        (Or.inl ⟨s.left_pure,s.left_card.le⟩)
        (Or.inr Finset.card_le_two)
        (Or.inl ⟨s.right_pure,s.right_card.le⟩) hpaid.le hAN hAU
      · exact fun g hg => (hPhead g hg).trans (hPE.trans hEN)
      · exact fun g hg => (hEhead g hg).trans hEN
    · exact greatest_D_head_exchange h s hAU hAN
        (Finset.erase_subset _ _) (fun g hg => (hPhead g hg).trans hPE)
        (by rw [← hN]; exact lt_of_not_ge hEN)
  · have hEP : value v 2 E ≤ value v 2 P := (lt_of_not_ge hPE).le
    by_cases hPN : value v 2 P ≤ value v 2 ({y,t} : Finset Good)
    · apply complete_bare_X h T {y,t} U (s.complete h.distinct)
        (Or.inl ⟨s.left_pure,s.left_card.le⟩)
        (Or.inr Finset.card_le_two)
        (Or.inl ⟨s.right_pure,s.right_card.le⟩) hpaid.le hAN hAU
      · exact fun g hg => (hPhead g hg).trans hPN
      · exact fun g hg => (hEhead g hg).trans (hEP.trans hPN)
    · have hT : insert a P = T := Finset.insert_erase ha.omitted
      have hstock : TripleStock x y (insert a P) U t := by
        rw [hT]
        exact s
      have hreserve : DebtReserve v x y P U a t := by
        refine ⟨?_,by simp [P],hstock,?_,?_,?_⟩
        · rw [Finset.card_erase_of_mem ha.omitted,s.left_card]
        · intro p hp
          exact ha.minimum p (Finset.mem_of_mem_erase hp)
        · exact fun g hg => (hEhead g hg).trans hEP
        · rw [← hN]
          exact lt_of_not_ge hPN
      exact debt_reserve_complete h hreserve hpaid

/-- The ordinary two native-funded opposite triples satisfy the
general entrance without any synthetic valuation or receipt assumption. -/
theorem opposite_paid_complete
    {v : Valuation} {x y : Good} {T U : Finset Good}
    (h : Context v x y)
    (hT : PairCaps.PaidTriple v x y 0 T)
    (hU : PairCaps.PaidTriple v x y 3 U)
    (hd : Disjoint T U) : HasCompleteEFX v := by
  obtain ⟨t,s⟩ := triple_stock_exists h.distinct hT.1 hU.1 hT.2.1 hU.2.1 hd
  apply opposite_guarded_complete h s hU.2.2
  · exact fun g hg =>
      (h.head 0 (by decide) (Or.inl ⟨hU.1,hU.2.1.le⟩) g hg).trans hT.2.2.le
  · exact buys_pair_from_native_floor h.nonnegative 0 x (h.favorite 0)
      Finset.card_le_two hT.2.2.le

/-- When C is a paid owner and literally buys the other triple's
head, its pure receipt and the two native mates complete directly. -/
theorem opposite_C_owner_complete
    {v : Valuation} {x y t : Good} {T U : Finset Good}
    (h : Context v x y) (s : TripleStock x y T U t)
    (hA : v 0 x ≤ value v 0 T) (hC : v 2 y ≤ value v 2 U)
    (hCT : Buys v 2 U T) : HasCompleteEFX v := by
  apply native_D_whole_exchange h s
  · exact fun g hg =>
      (h.head 0 (by decide) (Or.inl ⟨s.right_pure,s.right_card.le⟩) g hg).trans hA
  · exact buys_pair_from_native_floor h.nonnegative 0 x (h.favorite 0)
      Finset.card_le_two hA
  · exact hCT
  · exact hC

end OneDefect
end Pro22TwoClans

