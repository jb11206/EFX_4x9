import Pro22TwoClans.OneDefectOwnMarket

/-!
Original-price entrance reductions for the capped D mate's two disjoint
paid triples. Every rejected entrance is a complete literal allocation.
                                       
-/

set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

namespace Pro22TwoClans
open EFXThirdMethod.Foundation EFXFourThird

namespace OneDefect

theorem own_D_greater_zero
    {v : Valuation} {x y t : Good} {T U : Finset Good}
    (h : Context v x y) (s : TripleStock x y T U t)
    (hT : v 3 y < value v 3 T) (hU : v 3 y < value v 3 U)
    (hprice : max (v 0 y) (v 0 t) ≤ max (value v 0 T) (value v 0 U)) :
    HasCompleteEFX v := by
  have hty := (mem_pureGoods.mp s.spare_pure).2
  by_cases hTU : value v 0 U ≤ value v 0 T
  · have hy : v 0 y ≤ value v 0 T :=
      (le_max_left _ _).trans (by simpa only [max_eq_left hTU] using hprice)
    have ht : v 0 t ≤ value v 0 T :=
      (le_max_right _ _).trans (by simpa only [max_eq_left hTU] using hprice)
    exact opposite_guarded_complete h s hU
      (buys_of_whole_le h.nonnegative 0 hTU) (pair_buys 0 hty.symm hy ht)
  · have hUT := (lt_of_not_ge hTU).le
    have hy : v 0 y ≤ value v 0 U :=
      (le_max_left _ _).trans (by simpa only [max_eq_right hUT] using hprice)
    have ht : v 0 t ≤ value v 0 U :=
      (le_max_right _ _).trans (by simpa only [max_eq_right hUT] using hprice)
    exact opposite_guarded_complete h s.symm hT
      (buys_of_whole_le h.nonnegative 0 hUT) (pair_buys 0 hty.symm hy ht)

theorem own_D_X_maximum
    {v : Valuation} {x y t : Good} {T U : Finset Good}
    (h : Context v x y) (s : TripleStock x y T U t)
    (hT : v 3 y < value v 3 T) (hU : v 3 y < value v 3 U)
    (hno : ¬ HasCompleteEFX v) (i : Agent) (hi : i = 0 ∨ i = 1) :
    max (value v i T) (value v i U) < max (v i y) (v i t) := by
  by_contra! hh
  apply hno
  rcases hi with rfl | rfl
  · exact own_D_greater_zero h s hT hU hh
  · apply unpermute_rows_complete_efx (Equiv.swap 0 1)
    exact own_D_greater_zero h.swapX s
      (by simpa [value,Equiv.swap_apply_def] using hT) (by simpa [value,Equiv.swap_apply_def] using hU)
      (by simpa [value,Equiv.swap_apply_def] using hh)

theorem own_D_C_greater_port
    {v : Valuation} {x y t : Good} {T U : Finset Good}
    (h : Context v x y) (s : TripleStock x y T U t)
    (hU : v 3 y ≤ value v 3 U)
    (hA : max (value v 0 T) (value v 0 U) ≤ max (v 0 y) (v 0 t))
    (hCU : value v 2 U ≤ value v 2 T) (hCy : v 2 y ≤ value v 2 T) :
    HasCompleteEFX v := by
  have hty := (mem_pureGoods.mp s.spare_pure).2
  have hAwhole : max (value v 0 T) (value v 0 U) ≤
      value v 0 ({y,t} : Finset Good) := by
    have hy : v 0 y ≤ value v 0 ({y,t} : Finset Good) :=
      atom_le h.nonnegative 0 (by simp)
    have ht : v 0 t ≤ value v 0 ({y,t} : Finset Good) :=
      atom_le h.nonnegative 0 (by simp)
    exact hA.trans (max_le hy ht)
  apply complete_bare_X h {y,t} T U
    (complete_swap_active (s.complete h.distinct))
    (Or.inr Finset.card_le_two) (Or.inl ⟨s.left_pure,s.left_card.le⟩)
    (Or.inl ⟨s.right_pure,s.right_card.le⟩) hU
  · exact buys_of_whole_le h.nonnegative 0 ((le_max_left _ _).trans hAwhole)
  · exact buys_of_whole_le h.nonnegative 0 ((le_max_right _ _).trans hAwhole)
  · exact pair_buys 2 hty.symm hCy ((h.favorite 2 t).trans hCy)
  · exact buys_of_whole_le h.nonnegative 2 hCU

theorem own_D_C_below
    {v : Valuation} {x y t : Good} {T U : Finset Good}
    (h : Context v x y) (s : TripleStock x y T U t)
    (hT : v 3 y < value v 3 T) (hU : v 3 y < value v 3 U)
    (hno : ¬ HasCompleteEFX v) :
    value v 2 T < v 2 y ∧ value v 2 U < v 2 y := by
  have hA := (own_D_X_maximum h s hT hU hno 0 (Or.inl rfl)).le
  have hmax : max (value v 2 T) (value v 2 U) < v 2 y := by
    by_contra! hh
    apply hno
    by_cases hTU : value v 2 U ≤ value v 2 T
    · exact own_D_C_greater_port h s hU.le hA hTU
        (by simpa [max_eq_left hTU] using hh)
    · have hUT := (lt_of_not_ge hTU).le
      exact own_D_C_greater_port h s.symm hT.le
        (by simpa only [max_comm] using hA) hUT
        (by simpa [max_eq_right hUT] using hh)
  exact ⟨(le_max_left _ _).trans_lt hmax,(le_max_right _ _).trans_lt hmax⟩

/-- A spare dominating foreign y at X supplies a genuine pure triple.
C uses y plus its greatest atom of T to guard every mixed pure head. -/
theorem own_D_tall_spare_zero
    {v : Valuation} {x y t : Good} {T U : Finset Good}
    (h : Context v x y) (s : TripleStock x y T U t)
    (hU : v 3 y ≤ value v 3 U)
    (hAt : max (value v 0 T) (value v 0 U) < v 0 t)
    (hAy : v 0 y ≤ v 0 t)
    (hCT : value v 2 T < v 2 y) (hCU : value v 2 U < v 2 y) :
    HasCompleteEFX v := by
  classical
  obtain ⟨r,hr,hmax⟩ := Finset.exists_max_image T (v 2)
    (Finset.card_pos.mp (by rw [s.left_card]; decide))
  have hty := (mem_pureGoods.mp s.spare_pure).2
  have hry := (mem_pureGoods.mp (s.left_pure hr)).2
  have htE : t ∉ T.erase r := fun hh => s.spare_left (Finset.mem_of_mem_erase hh)
  have hQc : (insert t (T.erase r)).card = 3 := by
    rw [Finset.card_insert_of_notMem htE,Finset.card_erase_of_mem hr,s.left_card]
  have hQp : insert t (T.erase r) ⊆ pureGoods x y :=
    Finset.insert_subset_iff.mpr ⟨s.spare_pure,(Finset.erase_subset _ _).trans s.left_pure⟩
  have hQfloor : v 0 t ≤ value v 0 (insert t (T.erase r)) :=
    atom_le h.nonnegative 0 (Finset.mem_insert_self _ _)
  have hTt : value v 0 T < v 0 t := (le_max_left _ _).trans_lt hAt
  have hUt : value v 0 U < v 0 t := (le_max_right _ _).trans_lt hAt
  apply complete_bare_X h (insert t (T.erase r)) {y,r} U
    (s.omission_stock h.distinct hr) (Or.inl ⟨hQp,hQc.le⟩)
    (Or.inr Finset.card_le_two) (Or.inl ⟨s.right_pure,s.right_card.le⟩) hU
  · exact pair_buys 0 hry.symm (hAy.trans hQfloor)
      ((atom_le h.nonnegative 0 hr).trans (hTt.le.trans hQfloor))
  · exact fun g hg => (value_erase_le v h.nonnegative 0 U g hg).trans
      (hUt.le.trans hQfloor)
  · have hc : (T.erase r).card = 2 := by
      rw [Finset.card_erase_of_mem hr,s.left_card]
    apply head_insert_pair_le 2 hc t htE (value v 2 ({y,r} : Finset Good))
    · have hh := value_erase_le v h.nonnegative 2 T r hr
      rw [show value v 2 ({y,r} : Finset Good) = v 2 y + v 2 r by
        simp only [value,Finset.sum_pair hry.symm]]
      linarith [h.nonnegative 2 r]
    · intro g hg
      have hh := hmax g (Finset.mem_of_mem_erase hg)
      have htf : v 2 t ≤ v 2 y := h.favorite 2 t
      simp only [value,Finset.sum_pair hry.symm]
      linarith
  · exact fun g hg => (value_erase_le v h.nonnegative 2 U g hg).trans
      (hCU.le.trans (atom_le h.nonnegative 2 (by simp)))

theorem own_D_entrance
    {v : Valuation} {x y t : Good} {T U : Finset Good}
    (h : Context v x y) (s : TripleStock x y T U t)
    (hT : v 3 y < value v 3 T) (hU : v 3 y < value v 3 U)
    (hno : ¬ HasCompleteEFX v) : OwnDMarket v x y T U t := by
  have hC := own_D_C_below h s hT hU hno
  have htY (i : Agent) (hi : i = 0 ∨ i = 1) : v i t < v i y := by
    by_contra! hy
    have hmax := own_D_X_maximum h s hT hU hno i hi
    rw [max_eq_right hy] at hmax
    apply hno
    rcases hi with rfl | rfl
    · exact own_D_tall_spare_zero h s hU.le hmax hy hC.1 hC.2
    · apply unpermute_rows_complete_efx (Equiv.swap 0 1)
      exact own_D_tall_spare_zero h.swapX s
        (by simpa [value,Equiv.swap_apply_def] using hU.le) (by simpa [value,Equiv.swap_apply_def] using hmax)
        (by simpa using hy) (by simpa [value,Equiv.swap_apply_def] using hC.1) (by simpa [value,Equiv.swap_apply_def] using hC.2)
  refine ⟨s,hT,hU,?_⟩
  intro i hi
  fin_cases i
  · have ht := htY 0 (Or.inl rfl)
    have hh := own_D_X_maximum h s hT hU hno 0 (Or.inl rfl)
    rw [max_eq_left ht.le] at hh
    exact ⟨(le_max_left _ _).trans_lt hh,(le_max_right _ _).trans_lt hh,ht.le⟩
  · have ht := htY 1 (Or.inr rfl)
    have hh := own_D_X_maximum h s hT hU hno 1 (Or.inr rfl)
    rw [max_eq_left ht.le] at hh
    exact ⟨(le_max_left _ _).trans_lt hh,(le_max_right _ _).trans_lt hh,ht.le⟩
  · exact ⟨hC.1,hC.2,h.favorite 2 t⟩
  · exact False.elim (hi rfl)

end OneDefect
end Pro22TwoClans

