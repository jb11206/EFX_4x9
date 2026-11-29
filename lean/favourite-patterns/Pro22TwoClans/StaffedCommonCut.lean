import Pro22TwoClans.StaffedCommonOrder

/-!
The complete A-debt scalar recut of the common-order quartet.
Every changed anchor head is protected by a displayed physical matching.
                                                
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

theorem CommonDebtCut.left_scalar
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r e b q : Good}
    (hc : CommonDebtCut v x b F t r q) (h : CommonCrossedContext v x y E F t s r e b) :
    ScalarIsEFX v 0 ((commonQuartet F t r).erase q) (insert q (commonAnchor x b)) := by
  constructor
  · intro c hcW
    have hpair := h.quartet_pair_cap_zero (T := ((commonQuartet F t r).erase q).erase c)
      ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
      (by rw [Finset.card_erase_of_mem hcW,Finset.card_erase_of_mem hc.mem,h.quartet_card])
    exact (hpair.trans h.anchor_above_left).trans
      (value_subset_monotone h.base.nonnegative 0 (Finset.subset_insert _ _))
  · apply head_insert_pair_le 0 h.anchor_card q (hc.not_anchor h) _ hc.debt.le
    intro c hcL
    have hqb := hc.below_spare h
    have hL := hc.debt
    rw [h.anchor_value] at hL
    linarith [show v 0 c ≤ v 0 x from h.base.favorite 0 c]

theorem CommonDebtCut.right_guards
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r e b q : Good}
    (hc : CommonDebtCut v x b F t r q) (h : CommonCrossedContext v x y E F t s r e b) :
    Buys v 1 (commonBank e s) ((commonQuartet F t r).erase q) := by
  intro c hcW
  apply h.quartet_pair_cap_one ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
  rw [Finset.card_erase_of_mem hcW,Finset.card_erase_of_mem hc.mem,h.quartet_card]

theorem CommonDebtCut.y_heads
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r e b q : Good}
    (hc : CommonDebtCut v x b F t r q) (h : CommonCrossedContext v x y E F t s r e b)
    (hno : ¬ HasCompleteEFX v) (j : Agent) (hj : j = 2 ∨ j = 3) :
    HeadBound v j ((commonQuartet F t r).erase q) (v j y) := by
  intro c hcW
  apply h.quartet_pair_cap_y hno j hj ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
  rw [Finset.card_erase_of_mem hcW,Finset.card_erase_of_mem hc.mem,h.quartet_card]

theorem CommonDebtCut.padded_bank_y
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r e b q : Good}
    (hc : CommonDebtCut v x b F t r q) (h : CommonCrossedContext v x y E F t s r e b)
    (hno : ¬ HasCompleteEFX v) (j : Agent) (hj : j = 2 ∨ j = 3) :
    HeadBound v j (insert q (commonBank e s)) (v j y) := by
  have hes : e ≠ s := fun hh => h.base.not_left h.base.mate_mem (hh ▸ h.offender_mem)
  have hqs : q ≠ s := fun hh => hc.not_bank h (by simp [commonBank,hh])
  have raw : value v j (commonBank e s) ≤ v j y := by
    exact (staffed_opposite_exterior_pair_cap h.base.nonnegative h.base.distinct h.base.favorite
      hno h.base.pareto.1 h.base.pareto.2.1 h.base.pareto.2.2.1 j hj h.bank_paid.1 h.bank_card
      (by simp [commonBank]) h.base.mate_mem).le
  have hqsCap : v j q + v j s ≤ v j y := by
    have hh := staffed_opposite_exterior_pair_cap h.base.nonnegative h.base.distinct h.base.favorite
      hno h.base.pareto.1 h.base.pareto.2.1 h.base.pareto.2.2.1 j hj
      (Finset.insert_subset_iff.mpr ⟨h.quartet_pure hc.mem,
        Finset.singleton_subset_iff.mpr (h.base.pure h.base.mate_mem)⟩)
      (by simp [Finset.card_insert_of_notMem,hqs] : ({q,s} : Finset Good).card = 2)
      (by simp) h.base.mate_mem
    simpa [value,hqs] using hh.le
  apply head_insert_pair_le j h.bank_card q (hc.not_bank h) _ raw
  intro c hcG
  rcases Finset.mem_insert.mp hcG with he | he
  · subst c
    linarith [hc.offender_pair_y h hno j hj]
  · have he := Finset.mem_singleton.mp he
    subst c
    exact hqsCap

theorem CommonDebtCut.padded_bank_zero
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r e b q : Good}
    (hc : CommonDebtCut v x b F t r q) (h : CommonCrossedContext v x y E F t s r e b) :
    HeadBound v 0 (insert q (commonBank e s)) (value v 0 (commonAnchor x b)) := by
  have hes : e ≠ s := fun hh => h.base.not_left h.base.mate_mem (hh ▸ h.offender_mem)
  have heq : e ≠ q := fun hh => hc.not_left h (hh ▸ h.offender_mem)
  have hsq : s ≠ q := fun hh => hc.not_bank h (by simp [commonBank,hh.symm])
  have hset : insert q (commonBank e s) = ({e,s,q} : Finset Good) := by
    ext c
    simp only [commonBank,Finset.mem_insert,Finset.mem_singleton]
    aesop
  rw [hset,h.anchor_value]
  exact triple_heads_of_two_atom_caps 0 x e s q (h.base.favorite 0) hes heq hsq (v 0 b)
    (h.base.left_rank h.base.mate_mem h.spare_mem) (hc.below_spare h)

/-- A fully guarded new anchor triple completes the first scalar cut. -/
theorem staffed_common_cut_guard
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r e b q : Good}
    (h : CommonCrossedContext v x y E F t s r e b) (hc : CommonDebtCut v x b F t r q)
    (hguard : Buys v 1 (commonBank e s) (insert q (commonAnchor x b))) : HasCompleteEFX v := by
  by_contra hno
  let W := (commonQuartet F t r).erase q
  let G := commonBank e s
  let M := insert q (commonAnchor x b)
  have hW0 : v 0 x ≤ value v 0 W := (h.anchor_floor 0).trans hc.debt.le
  have hMfloor (i : Agent) : v i x ≤ value v i M := (h.anchor_floor i).trans
    (value_subset_monotone h.base.nonnegative i (Finset.subset_insert _ _))
  have hscalar := hc.left_scalar h
  apply hno
  exact right_pair_market h.base.nonnegative W G M y (hc.stock h)
    hscalar.2 (buys_pair_from_native_floor h.base.nonnegative 0 x (h.base.favorite 0) h.bank_card.le hW0)
    hscalar.1 (buys_pair_from_native_floor h.base.nonnegative 0 x (h.base.favorite 0) h.bank_card.le (hMfloor 0))
    (hc.right_guards h) hguard
    (buys_pair_from_native_floor h.base.nonnegative 1 x (h.base.favorite 1) h.bank_card.le (hMfloor 1))
    (hc.y_heads h hno 3 (Or.inr rfl))
    (small_bundle_head_le_favorite v h.base.nonnegative 3 y (h.base.favorite 3) G h.bank_card.le)
    (hc.padded_anchor_y h hno 3 (Or.inr rfl))

/-- The failed anchor head is x+b when b is the B-dearer remaining
label. Moving q to the actual paid pair gives a complete three-packet market. -/
theorem staffed_common_cut_spare_dearer
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r e b q : Good}
    (h : CommonCrossedContext v x y E F t s r e b) (hc : CommonDebtCut v x b F t r q)
    (hqb : v 1 q ≤ v 1 b) (hGL : value v 1 (commonBank e s) ≤ value v 1 (commonAnchor x b)) :
    HasCompleteEFX v := by
  by_contra hno
  let W := (commonQuartet F t r).erase q
  let V := insert q (commonBank e s)
  let L := commonAnchor x b
  have hstock : Complete (![W,V,L,{y}] : Agent → Finset Good) := by
    have hh := complete_move_middle_atom (hc.stock h) (g := q) (by simp)
    simpa [hc.not_anchor h] using hh
  have hW0 : v 0 x ≤ value v 0 W := (h.anchor_floor 0).trans hc.debt.le
  have hV1 : v 1 x ≤ value v 1 V := h.bank_paid.2.2.trans
    (value_subset_monotone h.base.nonnegative 1 (Finset.subset_insert _ _))
  have h0LW : Buys v 0 L W := by
    intro c hcW
    apply (h.quartet_pair_cap_zero ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) ?_).trans h.anchor_above_left
    rw [Finset.card_erase_of_mem hcW,Finset.card_erase_of_mem hc.mem,h.quartet_card]
  have h0WL : Buys v 0 W L := buys_pair_from_native_floor h.base.nonnegative 0 x
    (h.base.favorite 0) h.anchor_card.le hW0
  have h0LV : Buys v 0 L V := hc.padded_bank_zero h
  have h0WV : Buys v 0 W V := buys_mono_receipt h0LV hc.debt.le
  have h1LW : Buys v 1 L W := buys_mono_receipt (hc.right_guards h) hGL
  have h1VW : Buys v 1 V W := buys_mono_receipt (hc.right_guards h)
    (value_subset_monotone h.base.nonnegative 1 (Finset.subset_insert _ _))
  have h1LV : Buys v 1 L V := by
    apply head_insert_pair_le 1 h.bank_card q (hc.not_bank h) _ hGL
    intro c hcG
    rw [h.anchor_value]
    linarith [show v 1 c ≤ v 1 x from h.base.favorite 1 c]
  have h1VL : Buys v 1 V L := buys_pair_from_native_floor h.base.nonnegative 1 x
    (h.base.favorite 1) h.anchor_card.le hV1
  apply hno
  apply three_packet_market h.base.nonnegative W V L y hstock
  · exact Or.inr ⟨h0LV,h0LW,h1VL,h1VW⟩
  · exact Or.inl ⟨h0WL,h0WV,h1LW,h1LV⟩
  · exact Or.inl ⟨h0WV,h0WL,h1VW,h1VL⟩
  · exact hc.y_heads h hno 3 (Or.inr rfl)
  · exact hc.padded_bank_y h hno 3 (Or.inr rfl)
  · exact small_bundle_head_le_favorite v h.base.nonnegative 3 y (h.base.favorite 3) L h.anchor_card.le

/-- If q is B-dearer, the other new triple is the original native E+s,
whose A head is paid by E itself. -/
theorem staffed_common_cut_atom_dearer
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r e b q : Good}
    (h : CommonCrossedContext v x y E F t s r e b) (hc : CommonDebtCut v x b F t r q)
    (hbq : v 1 b ≤ v 1 q) (hGQ : value v 1 (commonBank e s) ≤ v 1 x + v 1 q) :
    HasCompleteEFX v := by
  by_contra hno
  let W := (commonQuartet F t r).erase q
  let V := insert s E
  let N : Finset Good := {x,q}
  have hqx : q ≠ x := (mem_pureGoods.mp (h.quartet_pure hc.mem)).1
  have hqb : q ≠ b := fun hh => hc.not_left h (hh.symm ▸ h.spare_mem)
  have hbx : b ≠ x := (mem_pureGoods.mp (h.base.pareto.1.1 h.spare_mem)).1
  have hNc : N.card = 2 := by simp [N,Finset.card_insert_of_notMem,hqx.symm]
  have hNv (i : Agent) : value v i N = v i x + v i q := by simp [N,value,hqx.symm]
  have hVeq : insert b (commonBank e s) = V := by
    change insert b (commonBank e s) = insert s E
    rw [h.left_eq]
    ext c
    simp only [commonBank,Finset.mem_insert,Finset.mem_singleton]
    aesop
  have hstock : Complete (![W,V,N,{y}] : Agent → Finset Good) := by
    have hh := complete_move_middle_atom (hc.stock h) (g := b) (by simp [commonAnchor])
    have hN : (insert q (commonAnchor x b)).erase b = N := by
      ext c
      simp only [commonAnchor,N,Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
      aesop
    simpa only [hVeq,hN] using hh
  have hW0 : v 0 x ≤ value v 0 W := (h.anchor_floor 0).trans hc.debt.le
  have hV0 : v 0 x ≤ value v 0 V := h.base.pareto.1.2.2.trans
    (value_subset_monotone h.base.nonnegative 0 (Finset.subset_insert _ _))
  have hGV : commonBank e s ⊆ V := by rw [← hVeq]; exact Finset.subset_insert _ _
  have hV1 : v 1 x ≤ value v 1 V := h.bank_paid.2.2.trans
    (value_subset_monotone h.base.nonnegative 1 hGV)
  have h0WV : Buys v 0 W V := by
    have hh := native_pair_pad_heads 0 h.base.pareto.1.2.1 s (h.base.not_left h.base.mate_mem)
      (fun c hcE => h.base.left_rank h.base.mate_mem hcE)
    exact fun c hcV => (hh c hcV).trans (h.anchor_above_left.trans hc.debt.le)
  have h0VW : Buys v 0 V W := by
    intro c hcW
    have hpair := h.quartet_pair_cap_zero (T := ((commonQuartet F t r).erase q).erase c)
      ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
      (by rw [Finset.card_erase_of_mem hcW,Finset.card_erase_of_mem hc.mem,h.quartet_card])
    exact hpair.trans (value_subset_monotone h.base.nonnegative 0 (Finset.subset_insert _ _))
  have h1NW : Buys v 1 N W := buys_mono_receipt (hc.right_guards h) (by simpa only [hNv] using hGQ)
  have h1NV : Buys v 1 N V := by
    rw [← hVeq]
    have hbG : b ∉ commonBank e s := by
      have hbs : b ≠ s := fun hh => h.base.not_left h.base.mate_mem (hh ▸ h.spare_mem)
      simp [commonBank,h.left_distinct.symm,hbs]
    apply head_insert_pair_le 1 h.bank_card b hbG _ (by simpa only [hNv] using hGQ)
    intro c hcG
    rw [hNv]
    linarith [show v 1 c ≤ v 1 x from h.base.favorite 1 c]
  apply hno
  exact scalar_pair_market_from_receipt_guards h.base.nonnegative x y
    (h.base.favorite 0) (h.base.favorite 1) (h.base.favorite 3) W V N hstock hNc.le hW0 hV0
    ⟨h0VW,h0WV⟩ (hV1.trans (le_max_right _ _)) h1NW h1NV
    (hc.y_heads h hno 3 (Or.inr rfl)) (h.base.y_left hno h.base.mate_mem 3 (Or.inr rfl))

/-- The complete A-debt branch of the common-order quartet. -/
theorem complete_staffed_common_cut
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r e b q : Good}
    (h : CommonCrossedContext v x y E F t s r e b) (hc : CommonDebtCut v x b F t r q) :
    HasCompleteEFX v := by
  by_cases hguard : Buys v 1 (commonBank e s) (insert q (commonAnchor x b))
  · exact staffed_common_cut_guard h hc hguard
  by_cases hqb : v 1 q ≤ v 1 b
  · apply staffed_common_cut_spare_dearer h hc hqb
    by_contra! hdebt
    apply hguard
    apply head_insert_pair_le 1 h.anchor_card q (hc.not_anchor h) _ hdebt.le
    intro c hcL
    have hv := hdebt.le
    rw [h.anchor_value] at hv
    linarith [show v 1 c ≤ v 1 x from h.base.favorite 1 c]
  · have hbq : v 1 b ≤ v 1 q := (lt_of_not_ge hqb).le
    apply staffed_common_cut_atom_dearer h hc hbq
    by_contra! hdebt
    apply hguard
    apply head_insert_pair_le 1 h.anchor_card q (hc.not_anchor h) _
      (by rw [h.anchor_value]; linarith)
    intro c hcL
    linarith [show v 1 c ≤ v 1 x from h.base.favorite 1 c]

end Pro22TwoClans
