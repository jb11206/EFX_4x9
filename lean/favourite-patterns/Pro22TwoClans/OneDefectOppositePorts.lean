import Pro22TwoClans.OneDefectReserveScalar

/-!
Literal original-price ports of the pinned opposite-disjoint reserve proof.
The native-D offending-head branch is handled by the corrected whole-bank
exchange in OneDefectSetup, preserving every incoming X-row guard.
                                       
-/

set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

namespace Pro22TwoClans
open EFXThirdMethod.Foundation EFXFourThird

namespace OneDefect

theorem complete_swap_active {A B C D : Finset Good}
    (h : Complete (![A,B,C,D] : Agent → Finset Good)) :
    Complete (![C,B,A,D] : Agent → Finset Good) :=
  complete_swap_first (complete_swap_middle (complete_swap_first h))

theorem complete_swap_ends {A B C D : Finset Good}
    (h : Complete (![A,B,C,D] : Agent → Finset Good)) :
    Complete (![D,B,C,A] : Agent → Finset Good) := by
  have he : (![D,B,C,A] : Agent → Finset Good) =
      (fun i => (![A,B,C,D] : Agent → Finset Good) (Equiv.swap 0 3 i)) := by
    funext i
    fin_cases i <;> simp [Equiv.swap_apply_def]
  rw [he]
  exact complete_row_permutation h (Equiv.swap 0 3)

/-- The actual exceptional-row greatest pair P is exposed in the X bank;
a is its omitted atom and t is the seventh pure good. -/
structure DebtReserve (v : Valuation) (x y : Good)
    (P U : Finset Good) (a t : Good) : Prop where
  pair_card : P.card = 2
  omitted_not : a ∉ P
  stock : TripleStock x y (insert a P) U t
  omitted_cheapest : ∀ p ∈ P, v 2 a ≤ v 2 p
  other_head : HeadBound v 2 U (value v 2 P)
  strict_debt : v 2 y + v 2 t < value v 2 P

theorem DebtReserve.pure_pair {v : Valuation} {x y a t : Good} {P U : Finset Good}
    (s : DebtReserve v x y P U a t) : P ⊆ pureGoods x y :=
  (Finset.subset_insert _ _).trans s.stock.left_pure

theorem DebtReserve.pure_a {v : Valuation} {x y a t : Good} {P U : Finset Good}
    (s : DebtReserve v x y P U a t) : a ∈ pureGoods x y :=
  s.stock.left_pure (Finset.mem_insert_self _ _)

theorem DebtReserve.spare_not_pair {v : Valuation} {x y a t : Good} {P U : Finset Good}
    (s : DebtReserve v x y P U a t) : t ∉ P :=
  fun hh => s.stock.spare_left (Finset.mem_insert_of_mem hh)

theorem DebtReserve.spare_ne {v : Valuation} {x y a t : Good} {P U : Finset Good}
    (s : DebtReserve v x y P U a t) : t ≠ a :=
  fun he => s.stock.spare_left (by simp [he])

theorem DebtReserve.omitted_not_U {v : Valuation} {x y a t : Good} {P U : Finset Good}
    (s : DebtReserve v x y P U a t) : a ∉ U :=
  Finset.disjoint_left.mp s.stock.disjoint (Finset.mem_insert_self _ _)

theorem DebtReserve.pair_disjoint_U {v : Valuation} {x y a t : Good} {P U : Finset Good}
    (s : DebtReserve v x y P U a t) : Disjoint P U :=
  s.stock.disjoint.mono_left (Finset.subset_insert _ _)

theorem DebtReserve.original_floor
    {v : Valuation} {x y a t : Good} {P U : Finset Good}
    (h : Context v x y) (s : DebtReserve v x y P U a t) :
    v 2 y < value v 2 P := by
  linarith [s.strict_debt,h.nonnegative 2 t]

theorem DebtReserve.spare_cheapest
    {v : Valuation} {x y a t : Good} {P U : Finset Good}
    (h : Context v x y) (s : DebtReserve v x y P U a t) :
    ∀ p ∈ P, v 2 t < v 2 p := by
  intro p hp
  have hc : (P.erase p).card = 1 := by
    rw [Finset.card_erase_of_mem hp,s.pair_card]
  obtain ⟨q,hq⟩ := Finset.card_eq_one.mp hc
  have hval := value_erase v 2 p P hp
  have hqv : value v 2 (P.erase p) ≤ v 2 y := by
    rw [hq]
    simpa [value] using h.favorite 2 q
  linarith [s.strict_debt]

theorem DebtReserve.head_pad_a
    {v : Valuation} {x y a t : Good} {P U : Finset Good}
    (s : DebtReserve v x y P U a t) :
    HeadBound v 2 (insert a P) (value v 2 P) :=
  SoleInternal.insert_heads_of_low_pad 2 s.omitted_not s.omitted_cheapest

theorem DebtReserve.head_pad_t
    {v : Valuation} {x y a t : Good} {P U : Finset Good}
    (h : Context v x y) (s : DebtReserve v x y P U a t) :
    HeadBound v 2 (insert t P) (value v 2 P) :=
  SoleInternal.insert_heads_of_low_pad 2 s.spare_not_pair
    (fun p hp => (s.spare_cheapest h p hp).le)

theorem DebtReserve.swapX
    {v : Valuation} {x y a t : Good} {P U : Finset Good}
    (s : DebtReserve v x y P U a t) :
    DebtReserve (fun i g => v ((Equiv.swap 0 1 : Equiv.Perm Agent) i) g)
      x y P U a t := by
  refine ⟨s.pair_card,s.omitted_not,s.stock,?_,?_,?_⟩
  · simpa [Equiv.swap_apply_def] using s.omitted_cheapest
  · simpa [HeadBound,value,Equiv.swap_apply_def] using s.other_head
  · simpa [value,Equiv.swap_apply_def] using s.strict_debt

theorem DebtReserve.recut_stock
    {v : Valuation} {x y a t : Good} {P U A C : Finset Good}
    (h : Context v x y) (s : DebtReserve v x y P U a t)
    (hdis : Disjoint A C)
    (hcover : A ∪ C = insert a P ∪ ({y,t} : Finset Good)) :
    Complete (![A,{x},C,U] : Agent → Finset Good) := by
  have hs := s.stock.complete h.distinct
  have hold : ScalarStock (insert a P ∪ ({y,t} : Finset Good))
      (insert a P) {y,t} :=
    ⟨complete_row_disjoint hs (by decide : (0 : Agent) ≠ 2),rfl⟩
  exact complete_recut_first_third hs hold ⟨hdis,hcover⟩

theorem DebtReserve.pad_t_stock
    {v : Valuation} {x y a t : Good} {P U : Finset Good}
    (h : Context v x y) (s : DebtReserve v x y P U a t) :
    Complete (![insert t P,{x},{y,a},U] : Agent → Finset Good) := by
  apply s.recut_stock h
  · have hyP := pure_not_y s.pure_pair
    have hty := (mem_pureGoods.mp s.stock.spare_pure).2
    simp [hyP,s.omitted_not,s.spare_ne.symm,hty.symm]
  · ext g
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
    tauto

theorem DebtReserve.first_port_stock
    {v : Valuation} {x y a t p q : Good} {P U : Finset Good}
    (h : Context v x y) (s : DebtReserve v x y P U a t)
    (hpq : p ≠ q) (hP : P = {p,q}) :
    Complete (![({q,a,t} : Finset Good),{x},{y,p},U] : Agent → Finset Good) := by
  have hpP : p ∈ P := by simp [hP]
  have hqP : q ∈ P := by simp [hP]
  have hpa : p ≠ a := fun he => s.omitted_not (he ▸ hpP)
  have hpt : p ≠ t := fun he => s.spare_not_pair (he ▸ hpP)
  have hqy := (mem_pureGoods.mp (s.pure_pair hqP)).2
  have hay := (mem_pureGoods.mp s.pure_a).2
  have hty := (mem_pureGoods.mp s.stock.spare_pure).2
  apply s.recut_stock h
  · simp [Finset.disjoint_left,hpq,hpq.symm,hpa,hpa.symm,hpt,hpt.symm,hqy,hay,hty]
  · ext g
    simp only [hP,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
    tauto

/-- First original-price port, with the dearer P atom retained by X. -/
theorem first_port
    {v : Valuation} {x y a t p q : Good} {P U : Finset Good}
    (h : Context v x y) (s : DebtReserve v x y P U a t)
    (hpq : p ≠ q) (hP : P = {p,q})
    (hpaid : v 3 y ≤ value v 3 U)
    (hy : v 0 y ≤ value v 0 ({q,a,t} : Finset Good))
    (hp : v 0 p ≤ value v 0 ({q,a,t} : Finset Good))
    (hU : HeadBound v 0 U (value v 0 ({q,a,t} : Finset Good))) :
    HasCompleteEFX v := by
  have hpP : p ∈ P := by simp [hP]
  have hqP : q ∈ P := by simp [hP]
  have hqa : q ≠ a := fun he => s.omitted_not (he ▸ hqP)
  have hqt : q ≠ t := fun he => s.spare_not_pair (he ▸ hqP)
  have hpy := (mem_pureGoods.mp (s.pure_pair hpP)).2
  have hQp : ({q,a,t} : Finset Good) ⊆ pureGoods x y := by
    intro g hg
    simp only [Finset.mem_insert,Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl
    · exact s.pure_pair hqP
    · exact s.pure_a
    · exact s.stock.spare_pure
  have hCfloor : value v 2 P ≤ value v 2 ({y,p} : Finset Good) := by
    have hq : v 2 q ≤ v 2 y := h.favorite 2 q
    simp only [hP,value,Finset.sum_pair hpq,Finset.sum_pair hpy.symm]
    linarith
  apply complete_bare_X h {q,a,t} {y,p} U
    (s.first_port_stock h hpq hP)
    (Or.inl ⟨hQp,by
      simp [Finset.card_insert_of_notMem,hqa,hqt,s.spare_ne.symm]⟩)
    (Or.inr Finset.card_le_two)
    (Or.inl ⟨s.stock.right_pure,s.stock.right_card.le⟩) hpaid
    (pair_buys 0 hpy.symm hy hp) hU
  · have hh := triple_heads_of_two_atom_caps 2 y q a t (h.favorite 2)
      hqa hqt s.spare_ne.symm (v 2 p)
      (s.omitted_cheapest p hpP) (s.spare_cheapest h p hpP).le
    simpa [HeadBound,Buys,value,hpy.symm] using hh
  · exact fun g hg => (s.other_head g hg).trans hCfloor

/-- Second port: the X row holds the foreign favorite and the old
omitted atom; C receives its paid pair with the original spare. -/
theorem foreign_pair_port
    {v : Valuation} {x y a t : Good} {P U : Finset Good}
    (h : Context v x y) (s : DebtReserve v x y P U a t)
    (hpaid : v 3 y ≤ value v 3 U)
    (hP : Buys v 0 ({y,a} : Finset Good) (insert t P))
    (hU : Buys v 0 ({y,a} : Finset Good) U) : HasCompleteEFX v := by
  have hay := (mem_pureGoods.mp s.pure_a).2
  have hCP : value v 2 P ≤ value v 2 (insert t P) :=
    value_subset_monotone h.nonnegative 2 (Finset.subset_insert _ _)
  have hCfloor := (s.original_floor h).le.trans hCP
  apply complete_bare_X h {y,a} (insert t P) U
    (complete_swap_active (s.pad_t_stock h))
    (Or.inr Finset.card_le_two)
    (Or.inl ⟨Finset.insert_subset_iff.mpr ⟨s.stock.spare_pure,s.pure_pair⟩,
      by rw [Finset.card_insert_of_notMem s.spare_not_pair,s.pair_card]⟩)
    (Or.inl ⟨s.stock.right_pure,s.stock.right_card.le⟩) hpaid hP hU
  · exact pair_buys 2 hay.symm hCfloor ((h.favorite 2 a).trans hCfloor)
  · exact fun g hg => (s.other_head g hg).trans hCP

/-- Third port: the other pure bank goes to X and D keeps its actual
native favorite paired with the old omitted atom. -/
theorem opposite_bank_port
    {v : Valuation} {x y a t : Good} {P U : Finset Good}
    (h : Context v x y) (s : DebtReserve v x y P U a t)
    (hP : Buys v 0 U (insert t P))
    (hy : v 0 y ≤ value v 0 U) (ha : v 0 a ≤ value v 0 U) :
    HasCompleteEFX v := by
  have hay := (mem_pureGoods.mp s.pure_a).2
  have hCP : value v 2 P ≤ value v 2 (insert t P) :=
    value_subset_monotone h.nonnegative 2 (Finset.subset_insert _ _)
  have hCfloor := (s.original_floor h).le.trans hCP
  apply complete_bare_X h U (insert t P) {y,a}
    (complete_swap_ends (complete_swap_active (s.pad_t_stock h)))
    (Or.inl ⟨s.stock.right_pure,s.stock.right_card.le⟩)
    (Or.inl ⟨Finset.insert_subset_iff.mpr ⟨s.stock.spare_pure,s.pure_pair⟩,
      by rw [Finset.card_insert_of_notMem s.spare_not_pair,s.pair_card]⟩)
    (Or.inr Finset.card_le_two)
    (atom_le h.nonnegative 3 (by simp)) hP (pair_buys 0 hay.symm hy ha)
  · exact fun g hg => (s.other_head g hg).trans hCP
  · exact pair_buys 2 hay.symm hCfloor ((h.favorite 2 a).trans hCfloor)

/-- The symmetry port uses the original physical X bank and pairs y
with the original spare. -/
theorem symmetric_foreign_pair_port
    {v : Valuation} {x y a t : Good} {P U : Finset Good}
    (h : Context v x y) (s : DebtReserve v x y P U a t)
    (hpaid : v 3 y ≤ value v 3 U)
    (hP : Buys v 0 ({y,t} : Finset Good) (insert a P))
    (hU : Buys v 0 ({y,t} : Finset Good) U) : HasCompleteEFX v := by
  have hty := (mem_pureGoods.mp s.stock.spare_pure).2
  have hCP : value v 2 P ≤ value v 2 (insert a P) :=
    value_subset_monotone h.nonnegative 2 (Finset.subset_insert _ _)
  have hCfloor := (s.original_floor h).le.trans hCP
  apply complete_bare_X h {y,t} (insert a P) U
    (complete_swap_active (s.stock.complete h.distinct))
    (Or.inr Finset.card_le_two)
    (Or.inl ⟨s.stock.left_pure,s.stock.left_card.le⟩)
    (Or.inl ⟨s.stock.right_pure,s.stock.right_card.le⟩) hpaid hP hU
  · exact pair_buys 2 hty.symm hCfloor ((h.favorite 2 t).trans hCfloor)
  · exact fun g hg => (s.other_head g hg).trans hCP

/-- Exact hard prices forced by failure of the displayed literal ports. -/
theorem reserve_hard_prices_zero
    {v : Valuation} {x y a t : Good} {P U : Finset Good}
    (h : Context v x y) (s : DebtReserve v x y P U a t)
    (hno : ¬ HasCompleteEFX v) (hpaid : v 3 y ≤ value v 3 U) :
    (∀ p ∈ P, v 0 a + v 0 t < v 0 p) ∧
    value v 0 U < value v 0 P ∧
    v 0 y + v 0 a < value v 0 P ∧
    v 0 y + v 0 t < value v 0 P := by
  classical
  obtain ⟨p,q,hpq,hP⟩ := Finset.card_eq_two.mp s.pair_card
  obtain ⟨p,q,hpq,hP,hpqv⟩ :
      ∃ p q : Good, p ≠ q ∧ P = {p,q} ∧ v 0 p ≤ v 0 q := by
    by_cases hp : v 0 p ≤ v 0 q
    · exact ⟨p,q,hpq,hP,hp⟩
    · exact ⟨q,p,hpq.symm,by simpa only [Finset.pair_comm] using hP,
        (lt_of_not_ge hp).le⟩
  have hpP : p ∈ P := by simp [hP]
  have hqP : q ∈ P := by simp [hP]
  have hqa : q ≠ a := fun he => s.omitted_not (he ▸ hqP)
  have hqt : q ≠ t := fun he => s.spare_not_pair (he ▸ hqP)
  have hvalP : value v 0 P = v 0 p + v 0 q := by simp [hP,value,hpq]
  have hvalQ : value v 0 ({q,a,t} : Finset Good) =
      v 0 q + v 0 a + v 0 t := by
    simp [value,hqa,hqt,s.spare_ne.symm,add_assoc]
  obtain ⟨u,hu⟩ := SoleInternal.exists_best_head v 0 U
    (Finset.card_pos.mp (by rw [s.stock.right_card]; decide))
  let H := value v 0 (U.erase u)
  let M := max (v 0 y) H
  have hHM : H ≤ M := le_max_right _ _
  have hyM : v 0 y ≤ M := le_max_left _ _
  have hHU : HeadBound v 0 U H := hu.bound
  have hHwhole : H ≤ value v 0 U := value_erase_le v h.nonnegative 0 U u hu.omitted
  have hM : v 0 q + v 0 a + v 0 t < M := by
    by_contra! hh
    apply hno
    apply first_port h s hpq hP hpaid
    · rw [hvalQ]
      exact hyM.trans hh
    · rw [hvalQ]
      linarith [h.nonnegative 0 a,h.nonnegative 0 t]
    · intro g hg
      rw [hvalQ]
      exact (hHU g hg).trans (hHM.trans hh)
  have hfail : ¬ HeadBound v 0 (insert t P) M := by
    intro hpM
    by_cases hHy : H ≤ v 0 y
    · have hMe : M = v 0 y := max_eq_left hHy
      apply hno
      apply foreign_pair_port h s hpaid
      · intro g hg
        have hh := hpM g hg
        rw [hMe] at hh
        have hay := (mem_pureGoods.mp s.pure_a).2
        have hya : v 0 y ≤ v 0 y + v 0 a := by linarith [h.nonnegative 0 a]
        simpa [value,hay.symm] using hh.trans hya
      · intro g hg
        have hay := (mem_pureGoods.mp s.pure_a).2
        simpa [value,hay.symm] using (hHU g hg).trans
          (by linarith [h.nonnegative 0 a])
    · have hyH : v 0 y ≤ H := (lt_of_not_ge hHy).le
      have hMe : M = H := max_eq_right hyH
      apply hno
      apply opposite_bank_port h s
      · intro g hg
        rw [hMe] at hpM
        exact (hpM g hg).trans hHwhole
      · exact hyH.trans hHwhole
      · rw [hMe] at hM
        linarith [h.nonnegative 0 q,h.nonnegative 0 t]
  have hPM : M < value v 0 P := by
    by_contra! hpM
    apply hfail
    apply head_insert_pair_le 0 s.pair_card t s.spare_not_pair M hpM
    intro r hr
    rw [hP] at hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · linarith [h.nonnegative 0 a]
    · obtain rfl := Finset.mem_singleton.mp hr
      linarith [h.nonnegative 0 a]
  have hmin : ∀ r ∈ P, v 0 a + v 0 t < v 0 r := by
    intro r hr
    rw [hP] at hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · linarith
    · obtain rfl := Finset.mem_singleton.mp hr
      linarith
  have hheadT : HeadBound v 0 (insert t P) (value v 0 P) :=
    SoleInternal.insert_heads_of_low_pad 0 s.spare_not_pair
      (fun r hr => by linarith [hmin r hr,h.nonnegative 0 a])
  have hheadA : HeadBound v 0 (insert a P) (value v 0 P) :=
    SoleInternal.insert_heads_of_low_pad 0 s.omitted_not
      (fun r hr => by linarith [hmin r hr,h.nonnegative 0 t])
  have hyP : v 0 y < value v 0 P := hyM.trans_lt hPM
  have haP : v 0 a < value v 0 P := by
    have hpprice := atom_le h.nonnegative 0 hpP
    linarith [hmin p hpP,h.nonnegative 0 t]
  have hUP : value v 0 U < value v 0 P := by
    by_contra! hPU
    exact hno (opposite_bank_port h s
      (fun g hg => (hheadT g hg).trans hPU)
      (hyP.le.trans hPU) (haP.le.trans hPU))
  have hya : v 0 y + v 0 a < value v 0 P := by
    by_contra! hPy
    apply hno
    have hay := (mem_pureGoods.mp s.pure_a).2
    apply foreign_pair_port h s hpaid
    · intro g hg
      simpa [value,hay.symm] using (hheadT g hg).trans hPy
    · intro g hg
      simpa [value,hay.symm] using
        (value_erase_le v h.nonnegative 0 U g hg).trans (hUP.le.trans hPy)
  have hyt : v 0 y + v 0 t < value v 0 P := by
    by_contra! hPy
    apply hno
    have hty := (mem_pureGoods.mp s.stock.spare_pure).2
    apply symmetric_foreign_pair_port h s hpaid
    · intro g hg
      simpa [value,hty.symm] using (hheadA g hg).trans hPy
    · intro g hg
      simpa [value,hty.symm] using
        (value_erase_le v h.nonnegative 0 U g hg).trans (hUP.le.trans hPy)
  exact ⟨hmin,hUP,hya,hyt⟩

theorem reserve_hard_prices
    {v : Valuation} {x y a t : Good} {P U : Finset Good}
    (h : Context v x y) (s : DebtReserve v x y P U a t)
    (hno : ¬ HasCompleteEFX v) (hpaid : v 3 y ≤ value v 3 U)
    (i : Agent) (hi : i = 0 ∨ i = 1) :
    (∀ p ∈ P, v i a + v i t < v i p) ∧
    value v i U < value v i P ∧
    v i y + v i a < value v i P ∧
    v i y + v i t < value v i P := by
  rcases hi with rfl | rfl
  · exact reserve_hard_prices_zero h s hno hpaid
  · have hn : ¬ HasCompleteEFX
        (fun i g => v ((Equiv.swap 0 1 : Equiv.Perm Agent) i) g) :=
      fun hh => hno (unpermute_rows_complete_efx (Equiv.swap 0 1) hh)
    have hp : (fun i g => v ((Equiv.swap 0 1 : Equiv.Perm Agent) i) g) 3 y ≤
        value (fun i g => v ((Equiv.swap 0 1 : Equiv.Perm Agent) i) g) 3 U := by
      simpa [value,Equiv.swap_apply_def] using hpaid
    simpa [value] using reserve_hard_prices_zero h.swapX s.swapX hn hp

end OneDefect
end Pro22TwoClans

