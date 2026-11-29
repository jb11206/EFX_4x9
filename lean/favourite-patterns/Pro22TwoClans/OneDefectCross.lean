import Pro22TwoClans.OneDefectOpposite

/-!
All synthetic cross-row paid-triple exits at original prices. The X-clan
head-spend proof is the same physical recut as PairCaps, with only the
three nonexceptional pair caps used. UNCHECKED pending the pinned replay.
-/

set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

namespace Pro22TwoClans
open EFXThirdMethod.Foundation EFXFourThird

namespace OneDefect

theorem same_X_crop {v : Valuation} {x y : Good}
    (h : Context v x y) {T U E : Finset Good}
    (hT : PairCaps.PaidTriple v x y 0 T) (hU : PairCaps.PaidTriple v x y 1 U)
    (hd : Disjoint T U) (t : Good) (htL : t ∈ pureGoods x y)
    (htT : t ∉ T) (htU : t ∉ U)
    (hE : E ⊆ T) (hEc : E.card = 2)
    (hET : HeadBound v 2 T (value v 2 E))
    (hEU : HeadBound v 2 U (value v 2 E))
    (hhigh : v 2 x + v 2 t < value v 2 E) : HasCompleteEFX v := by
  classical
  have hrem : (T \ E).card = 1 := by
    rw [Finset.card_sdiff_of_subset hE,hT.2.1,hEc]
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hrem
  have ham : a ∈ T \ E := by rw [ha]; simp
  have haT := (Finset.mem_sdiff.mp ham).1
  have haE := (Finset.mem_sdiff.mp ham).2
  have hEL : E ⊆ pureGoods x y := hE.trans hT.1
  have htE : t ∉ E := fun ht => htT (hE ht)
  have haU : a ∉ U := Finset.disjoint_left.mp hd haT
  have hat : a ≠ t := by intro he; exact htT (he ▸ haT)
  have hEUD : Disjoint E U := hd.mono_left hE
  have hxT := pure_not_x hT.1
  have hyT := pure_not_y hT.1
  have hxU := pure_not_x hU.1
  have hyU := pure_not_y hU.1
  have hxE := pure_not_x hEL
  have hyE := pure_not_y hEL
  have hax := (mem_pureGoods.mp (hT.1 haT)).1
  have hay := (mem_pureGoods.mp (hT.1 haT)).2
  have htx := (mem_pureGoods.mp htL).1
  have hty := (mem_pureGoods.mp htL).2
  let X : Agent → Finset Good := ![{x,a},U,insert t E,{y}]
  have hc : Complete X := by
    apply complete_of_disjoint_card
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp_all [X,Finset.disjoint_insert_left,Finset.disjoint_insert_right,
          h.distinct,h.distinct.symm,hax.symm,hay.symm,htx.symm,hty.symm,
          hat.symm,hEUD.symm]
    · rw [Fin.sum_univ_four]
      simp [X,Finset.card_insert_of_notMem,hax.symm,htE,hEc,hU.2.1]
  have hshape : ∀ j, (X j ⊆ pureGoods x y ∧ (X j).card ≤ 3) ∨ (X j).card ≤ 2 := by
    intro j
    fin_cases j
    · right; simp [X,Finset.card_insert_of_notMem,hax.symm]
    · left; exact ⟨hU.1,by simpa [X,hU.2.1]⟩
    · left
      refine ⟨Finset.insert_subset_iff.mpr ⟨htL,hEL⟩,?_⟩
      simp [X,Finset.card_insert_of_notMem,htE,hEc]
    · right; simp [X]
  have hfloor : ∀ i, i ≠ 2 → v i (twoClanAnchors x y i) ≤ value v i (X i) := by
    intro i hi
    fin_cases i
    · exact atom_le h.nonnegative 0 (by simp [X])
    · simpa [X,twoClanAnchors] using hU.2.2.le
    · exact False.elim (hi rfl)
    · simp [X,twoClanAnchors,value]
  have hEnew : value v 2 E ≤ value v 2 (X 2) :=
    value_subset_monotone h.nonnegative 2 (Finset.subset_insert t E)
  have hxnew : v 2 x ≤ value v 2 (X 2) := by
    have ht0 := h.nonnegative 2 t
    linarith
  have hanew : v 2 a ≤ value v 2 (X 2) := by
    obtain ⟨g,hg⟩ := Finset.card_pos.mp (by rw [hEc]; decide : 0 < E.card)
    have hag : a ≠ g := by intro he; exact haE (he.symm ▸ hg)
    exact (atom_le h.nonnegative 2 (Finset.mem_erase.mpr ⟨hag,haT⟩)).trans
      ((hET g (hE hg)).trans hEnew)
  apply all_native_except h X hc hshape hfloor
  intro j
  fin_cases j
  · exact pair_buys 2 hax.symm hxnew hanew
  · exact fun g hg => (hEU g hg).trans hEnew
  · exact fun g hg => value_erase_le v h.nonnegative 2 (X 2) g hg
  · intro g hg
    have he : g = y := Finset.mem_singleton.mp hg
    subst g
    change value v 2 (({y} : Finset Good).erase y) ≤ value v 2 (X 2)
    simpa using value_nonnegative v h.nonnegative 2 (X 2)

/-- All two distinct same-clan paid triples, including the nonnative
observer's head-spending repair. -/
theorem same_X_paid_complete {v : Valuation} {x y : Good}
    (h : Context v x y) {T U : Finset Good}
    (hT : PairCaps.PaidTriple v x y 0 T) (hU : PairCaps.PaidTriple v x y 1 U)
    (hd : Disjoint T U) : HasCompleteEFX v := by
  classical
  obtain ⟨t,s⟩ := triple_stock_exists h.distinct hT.1 hU.1 hT.2.1 hU.2.1 hd
  have htL := s.spare_pure
  have htT := s.spare_left
  have htU := s.spare_right
  have hstock := s.union_eq
  let F := (Finset.univ : Finset (Finset Good)).filter
    (fun E => E.card = 2 ∧ (E ⊆ T ∨ E ⊆ U))
  have memF (E : Finset Good) : E ∈ F ↔ E.card = 2 ∧ (E ⊆ T ∨ E ⊆ U) := by
    simp [F]
  have hFn : F.Nonempty := by
    obtain ⟨g,hg⟩ := Finset.card_pos.mp (by rw [hT.2.1]; decide : 0 < T.card)
    refine ⟨T.erase g,(memF _).mpr ⟨?_,Or.inl (Finset.erase_subset _ _)⟩⟩
    rw [Finset.card_erase_of_mem hg,hT.2.1]
  obtain ⟨E,hEm,hmax⟩ := Finset.exists_max_image F (value v 2) hFn
  obtain ⟨hEc,hEplace⟩ := (memF E).mp hEm
  have hET : HeadBound v 2 T (value v 2 E) := by
    intro g hg
    apply hmax _ ((memF _).mpr ⟨?_,Or.inl (Finset.erase_subset _ _)⟩)
    rw [Finset.card_erase_of_mem hg,hT.2.1]
  have hEU : HeadBound v 2 U (value v 2 E) := by
    intro g hg
    apply hmax _ ((memF _).mpr ⟨?_,Or.inr (Finset.erase_subset _ _)⟩)
    rw [Finset.card_erase_of_mem hg,hU.2.1]
  by_cases hh : value v 2 E ≤ v 2 x + v 2 t
  · have hxT := pure_not_x hT.1
    have hyT := pure_not_y hT.1
    have hxU := pure_not_x hU.1
    have hyU := pure_not_y hU.1
    have htx := (mem_pureGoods.mp htL).1
    have hty := (mem_pureGoods.mp htL).2
    let X : Agent → Finset Good := ![T,U,{x,t},{y}]
    have hc : Complete X := by
      apply complete_of_disjoint_card
      · intro i j hij
        fin_cases i <;> fin_cases j <;>
          simp_all [X,Finset.disjoint_insert_left,Finset.disjoint_insert_right,
            h.distinct,h.distinct.symm,htx.symm,hty.symm,hd.symm]
      · rw [Fin.sum_univ_four]
        simp [X,hT.2.1,hU.2.1,Finset.card_insert_of_notMem,htx.symm]
    have hshape : ∀ j, (X j ⊆ pureGoods x y ∧ (X j).card ≤ 3) ∨ (X j).card ≤ 2 := by
      intro j
      fin_cases j
      · exact Or.inl ⟨hT.1,by simpa [X,hT.2.1]⟩
      · exact Or.inl ⟨hU.1,by simpa [X,hU.2.1]⟩
      · right; simp [X,Finset.card_insert_of_notMem,htx.symm]
      · right; simp [X]
    apply all_native_except h X hc hshape
    · intro i hi
      fin_cases i
      · simpa [X,twoClanAnchors] using hT.2.2.le
      · simpa [X,twoClanAnchors] using hU.2.2.le
      · exact False.elim (hi rfl)
      · simp [X,twoClanAnchors,value]
    · intro j
      fin_cases j
      · intro g hg
        simpa [X,value,htx.symm] using (hET g hg).trans hh
      · intro g hg
        simpa [X,value,htx.symm] using (hEU g hg).trans hh
      · exact fun g hg => value_erase_le v h.nonnegative 2 (X 2) g hg
      · intro g hg
        have he : g = y := Finset.mem_singleton.mp hg
        subst g
        change value v 2 (({y} : Finset Good).erase y) ≤ value v 2 (X 2)
        simpa using value_nonnegative v h.nonnegative 2 (X 2)
  have hhigh := lt_of_not_ge hh
  rcases hEplace with hE | hE
  · exact same_X_crop h hT hU hd t htL htT htU hE hEc hET hEU hhigh
  · let e : Equiv.Perm Agent := Equiv.swap 0 1
    have he : ∀ k, twoClanAnchors x y (e k) = twoClanAnchors x y k := by
      intro k; fin_cases k <;> simp [e,twoClanAnchors,Equiv.swap_apply_def]
    have hnew := h.swapX
    have hU' := hU.revalue e rfl he (show e 0 = 1 by simp [e,Equiv.swap_apply_def])
    have hT' := hT.revalue e rfl he (show e 1 = 0 by simp [e,Equiv.swap_apply_def])
    apply unpermute_rows_complete_efx e
    apply same_X_crop hnew hU' hT' hd.symm t htL htU htT hE hEc
    · simpa [value,e,HeadBound,Equiv.swap_apply_def] using hEU
    · simpa [value,e,HeadBound,Equiv.swap_apply_def] using hET
    · simpa [value,e,Equiv.swap_apply_def] using hhigh


theorem Promotion.paid_other
    {v w : Valuation} {x y : Good} (p : Promotion v w x y)
    {i : Agent} (hi : i ≠ 2) {T : Finset Good}
    (hT : PairCaps.PaidTriple w x y i T) : PairCaps.PaidTriple v x y i T := by
  refine ⟨hT.1,hT.2.1,?_⟩
  have hh := hT.2.2
  rw [p.pure_value i hT.1,p.away i (twoClanAnchors x y i) (Or.inl hi)] at hh
  exact hh

theorem Promotion.C_floor
    {v w : Valuation} {x y : Good} (p : Promotion v w x y)
    {T : Finset Good} (hT : PairCaps.PaidTriple w x y 2 T) :
    v 2 y < value v 2 T := by
  have hh := hT.2.2
  rw [p.pure_value 2 hT.1] at hh
  exact (p.lower 2 y).trans_lt hh

theorem Promotion.C_pair_ceiling
    {v w : Valuation} {x y : Good} (p : Promotion v w x y)
    {T : Finset Good} (hT : PairCaps.PaidTriple w x y 2 T)
    {S : Finset Good} (hS : S ⊆ pureGoods x y) (hc : S.card ≤ 2) :
    value v 2 S < value v 2 T := by
  have hh := (p.promoted.pairCap 2 S hS hc).trans_lt hT.2.2
  rw [p.pure_value 2 hS,p.pure_value 2 hT.1] at hh
  exact hh

theorem Promotion.C_pure_head
    {v w : Valuation} {x y : Good} (p : Promotion v w x y)
    {T : Finset Good} (hT : PairCaps.PaidTriple w x y 2 T)
    {S : Finset Good} (hS : S ⊆ pureGoods x y) (hc : S.card ≤ 3) :
    Buys v 2 T S := by
  intro g hg
  exact (p.C_pair_ceiling hT ((Finset.erase_subset _ _).trans hS)
    (by rw [Finset.card_erase_of_mem hg]; omega)).le

theorem Promotion.swapX
    {v w : Valuation} {x y : Good} (p : Promotion v w x y) :
    Promotion
      (fun i g => v ((Equiv.swap 0 1 : Equiv.Perm Agent) i) g)
      (fun i g => w ((Equiv.swap 0 1 : Equiv.Perm Agent) i) g) x y := by
  let e : Equiv.Perm Agent := Equiv.swap 0 1
  have he (i : Agent) : twoClanAnchors x y (e i) = twoClanAnchors x y i := by
    fin_cases i <;> simp [e,twoClanAnchors,Equiv.swap_apply_def]
  refine ⟨?_,?_,p.original.swapX,?_⟩
  · exact fun i g => p.lower _ g
  · intro i g hg
    apply p.away
    rcases hg with hi | hg
    · left
      intro hh
      apply hi
      have he2 : e 2 = 2 := by simp [e,Equiv.swap_apply_def]
      exact e.injective (hh.trans he2.symm)
    · exact Or.inr hg
  · exact p.promoted.revalue e p.original.distinct rfl he

/-- The original-price same-Y market needs only the displayed C
native floor and its incoming guard of U. When X owes the D bank,
exchanging whole U with y+t preserves those exact incoming packets. -/
theorem same_Y_guarded_complete
    {v : Valuation} {x y t : Good} {T U : Finset Good}
    (h : Context v x y) (s : TripleStock x y T U t)
    (hpay : v 3 y < value v 3 U)
    (hCfloor : v 2 y ≤ value v 2 T) (hCU : Buys v 2 T U) :
    HasCompleteEFX v := by
  classical
  obtain ⟨a,ha⟩ := SoleInternal.exists_best_head v 0 T
    (Finset.card_pos.mp (by rw [s.left_card]; decide))
  obtain ⟨b,hb⟩ := SoleInternal.exists_best_head v 0 U
    (Finset.card_pos.mp (by rw [s.right_card]; decide))
  let ET := T.erase a
  let EU := U.erase b
  have hHT : HeadBound v 0 T (value v 0 ET) := ha.bound
  have hHU : HeadBound v 0 U (value v 0 EU) := hb.bound
  have hCN : Buys v 2 T ({y,t} : Finset Good) :=
    pair_buys 2 (mem_pureGoods.mp s.spare_pure).2.symm hCfloor
      ((h.favorite 2 t).trans hCfloor)
  have hstock : Complete (![({y,t} : Finset Good),{x},T,U] : Agent → Finset Good) :=
    complete_swap_active (s.complete h.distinct)
  have initial (hAT : Buys v 0 ({y,t} : Finset Good) T)
      (hAU : Buys v 0 ({y,t} : Finset Good) U) : HasCompleteEFX v :=
    complete_bare_X h {y,t} T U hstock (Or.inr Finset.card_le_two)
      (Or.inl ⟨s.left_pure,s.left_card.le⟩) (Or.inl ⟨s.right_pure,s.right_card.le⟩)
      hpay.le hAT hAU hCN hCU
  by_cases hTU : value v 0 ET ≤ value v 0 EU
  · by_cases hEN : value v 0 EU ≤ value v 0 ({y,t} : Finset Good)
    · exact initial (fun g hg => (hHT g hg).trans (hTU.trans hEN))
        (fun g hg => (hHU g hg).trans hEN)
    · have hhigh := lt_of_not_ge hEN
      have hEU : value v 0 EU ≤ value v 0 U :=
        value_subset_monotone h.nonnegative 0 (Finset.erase_subset _ _)
      have hNfloor : v 0 y ≤ value v 0 ({y,t} : Finset Good) :=
        atom_le h.nonnegative 0 (by simp)
      have htN : v 0 t ≤ value v 0 ({y,t} : Finset Good) :=
        atom_le h.nonnegative 0 (by simp)
      apply complete_bare_X h U T {y,t}
        (complete_swap_ends hstock)
        (Or.inl ⟨s.right_pure,s.right_card.le⟩) (Or.inl ⟨s.left_pure,s.left_card.le⟩)
        (Or.inr Finset.card_le_two) (atom_le h.nonnegative 3 (by simp))
      · exact fun g hg => (hHT g hg).trans (hTU.trans hEU)
      · exact pair_buys 0 (mem_pureGoods.mp s.spare_pure).2.symm
          (hNfloor.trans (hhigh.le.trans hEU)) (htN.trans (hhigh.le.trans hEU))
      · exact hCU
      · exact hCN
  · have hUT : value v 0 EU ≤ value v 0 ET := (lt_of_not_ge hTU).le
    by_cases hEN : value v 0 ET ≤ value v 0 ({y,t} : Finset Good)
    · exact initial (fun g hg => (hHT g hg).trans hEN)
        (fun g hg => (hHU g hg).trans (hUT.trans hEN))
    · have hhigh := lt_of_not_ge hEN
      have hET : value v 0 ET ≤ value v 0 T :=
        value_subset_monotone h.nonnegative 0 (Finset.erase_subset _ _)
      apply opposite_guarded_complete h s hpay
      · exact fun g hg => (hHU g hg).trans (hUT.trans hET)
      · exact pair_buys 0 (mem_pureGoods.mp s.spare_pure).2.symm
          ((atom_le h.nonnegative 0 (by simp : y ∈ ({y,t} : Finset Good))).trans
            (hhigh.le.trans hET))
          ((atom_le h.nonnegative 0 (by simp : t ∈ ({y,t} : Finset Good))).trans
            (hhigh.le.trans hET))

/-- Synthetic C funding is one sufficient instance of the stronger
original-price guarded same-Y market. -/
theorem same_Y_paid_complete
    {v w : Valuation} {x y : Good} (p : Promotion v w x y)
    {T U : Finset Good} (hT : PairCaps.PaidTriple w x y 2 T)
    (hU : PairCaps.PaidTriple w x y 3 U) (hd : Disjoint T U) :
    HasCompleteEFX v := by
  obtain ⟨t,s⟩ := triple_stock_exists p.original.distinct hT.1 hU.1 hT.2.1 hU.2.1 hd
  exact same_Y_guarded_complete p.original s (p.paid_other (by decide) hU).2.2
    (p.C_floor hT).le (p.C_pure_head hT hU.1 hU.2.1.le)

theorem opposite_XC_paid
    {v w : Valuation} {x y : Good} (p : Promotion v w x y)
    {T U : Finset Good} (hT : PairCaps.PaidTriple w x y 0 T)
    (hU : PairCaps.PaidTriple w x y 2 U) (hd : Disjoint T U) :
    HasCompleteEFX v := by
  have hT' := p.paid_other (by decide : (0 : Agent) ≠ 2) hT
  obtain ⟨t,s⟩ := triple_stock_exists p.original.distinct hT.1 hU.1 hT.2.1 hU.2.1 hd
  exact opposite_C_owner_complete p.original s hT'.2.2.le (p.C_floor hU).le
    (p.C_pure_head hU hT.1 hT.2.1.le)

theorem opposite_XD_paid
    {v w : Valuation} {x y : Good} (p : Promotion v w x y)
    {T U : Finset Good} (hT : PairCaps.PaidTriple w x y 0 T)
    (hU : PairCaps.PaidTriple w x y 3 U) (hd : Disjoint T U) :
    HasCompleteEFX v :=
  opposite_paid_complete p.original
    (p.paid_other (by decide) hT) (p.paid_other (by decide) hU) hd

theorem opposite_XC_paid_at
    {v w : Valuation} {x y : Good} (p : Promotion v w x y)
    {i : Agent} (hi : i = 0 ∨ i = 1) {T U : Finset Good}
    (hT : PairCaps.PaidTriple w x y i T)
    (hU : PairCaps.PaidTriple w x y 2 U) (hd : Disjoint T U) :
    HasCompleteEFX v := by
  rcases hi with rfl | rfl
  · exact opposite_XC_paid p hT hU hd
  · let e : Equiv.Perm Agent := Equiv.swap 0 1
    have he (k : Agent) : twoClanAnchors x y (e k) = twoClanAnchors x y k := by
      fin_cases k <;> simp [e,twoClanAnchors,Equiv.swap_apply_def]
    apply unpermute_rows_complete_efx e
    exact opposite_XC_paid p.swapX
      (hT.revalue e rfl he (by simp [e,Equiv.swap_apply_def])) (hU.revalue e rfl he (by simp [e,Equiv.swap_apply_def])) hd

theorem opposite_XD_paid_at
    {v w : Valuation} {x y : Good} (p : Promotion v w x y)
    {i : Agent} (hi : i = 0 ∨ i = 1) {T U : Finset Good}
    (hT : PairCaps.PaidTriple w x y i T)
    (hU : PairCaps.PaidTriple w x y 3 U) (hd : Disjoint T U) :
    HasCompleteEFX v := by
  rcases hi with rfl | rfl
  · exact opposite_XD_paid p hT hU hd
  · let e : Equiv.Perm Agent := Equiv.swap 0 1
    have he (k : Agent) : twoClanAnchors x y (e k) = twoClanAnchors x y k := by
      fin_cases k <;> simp [e,twoClanAnchors,Equiv.swap_apply_def]
    apply unpermute_rows_complete_efx e
    exact opposite_XD_paid p.swapX
      (hT.revalue e rfl he (by simp [e,Equiv.swap_apply_def])) (hU.revalue e rfl he (by simp [e,Equiv.swap_apply_def])) hd

/-- All distinct-row synthetic paid triples are now genuine complete
original-price exits. Only row permutations inside the X clan are used. -/
theorem cross_paid_complete
    {v w : Valuation} {x y : Good} (p : Promotion v w x y)
    {i j : Agent} (hij : i ≠ j) {T U : Finset Good}
    (hT : PairCaps.PaidTriple w x y i T)
    (hU : PairCaps.PaidTriple w x y j U) (hd : Disjoint T U) :
    HasCompleteEFX v := by
  fin_cases i <;> fin_cases j
  all_goals first | exact False.elim (hij rfl) | skip
  · exact same_X_paid_complete p.original (p.paid_other (by decide) hT)
      (p.paid_other (by decide) hU) hd
  · exact opposite_XC_paid p hT hU hd
  · exact opposite_XD_paid p hT hU hd
  · exact same_X_paid_complete p.original (p.paid_other (by decide) hU)
      (p.paid_other (by decide) hT) hd.symm
  · exact opposite_XC_paid_at p (Or.inr rfl) hT hU hd
  · exact opposite_XD_paid_at p (Or.inr rfl) hT hU hd
  · exact opposite_XC_paid p hU hT hd.symm
  · exact opposite_XC_paid_at p (Or.inr rfl) hU hT hd.symm
  · exact same_Y_paid_complete p hT hU hd
  · exact opposite_XD_paid p hU hT hd.symm
  · exact opposite_XD_paid_at p (Or.inr rfl) hU hT hd.symm
  · exact same_Y_paid_complete p hU hT hd.symm

end OneDefect
end Pro22TwoClans
