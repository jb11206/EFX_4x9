import Pro22TwoClans.StaffedCommonDominant

/-!
Complete common strict Y ordering in the own-bank two-low staffed route.
                                                
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

theorem staffed_common_neither_debt
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r e b : Good}
    (h : CommonCrossedContext v x y E F t s r e b)
    (hA : Buys v 0 (commonAnchor x b) (commonQuartet F t r))
    (hB : Buys v 1 (commonBank e s) (commonQuartet F t r)) : HasCompleteEFX v := by
  by_contra hno
  let L := commonAnchor x b
  let G := commonBank e s
  let Q := commonQuartet F t r
  have hFQ : F ⊆ Q := (Finset.subset_insert r F).trans (Finset.subset_insert t _)
  have hQ1 : v 1 x ≤ value v 1 Q := h.base.pareto.2.1.2.2.trans
    (value_subset_monotone h.base.nonnegative 1 hFQ)
  by_cases hgate : max (v 2 x) (v 2 b) ≤ max (value v 2 G) (value v 2 Q)
  · have hxb : x ≠ b := (mem_pureGoods.mp (h.base.pareto.1.1 h.spare_mem)).1.symm
    apply hno
    exact left_fixed_two_offer_market h.base.nonnegative L G Q y h.stock
      (buys_pair_from_native_floor h.base.nonnegative 0 x (h.base.favorite 0) h.bank_card.le (h.anchor_floor 0)) hA
      (buys_pair_from_native_floor h.base.nonnegative 1 x (h.base.favorite 1) h.anchor_card.le h.bank_paid.2.2)
      (buys_pair_from_native_floor h.base.nonnegative 1 x (h.base.favorite 1) h.anchor_card.le hQ1)
      hB (buys_pair_from_native_floor h.base.nonnegative 1 x (h.base.favorite 1) h.bank_card.le hQ1)
      (pair_heads_le_of_atoms 2 x b hxb _ ((le_max_left _ _).trans hgate) ((le_max_right _ _).trans hgate))
      (small_bundle_head_le_favorite v h.base.nonnegative 3 y (h.base.favorite 3) L h.anchor_card.le)
      (small_bundle_head_le_favorite v h.base.nonnegative 3 y (h.base.favorite 3) G h.bank_card.le)
      (h.y_quartet_heads hno 3 (Or.inr rfl))
  · have hmax := lt_of_not_ge hgate
    have hWQ : insert t F ⊆ Q := by
      intro c hc
      rcases Finset.mem_insert.mp hc with he | he
      · exact he.symm ▸ (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem he)
    exact hno (complete_staffed_common_dominant h ((le_max_left _ _).trans_lt hmax)
      ((value_subset_monotone h.base.nonnegative 2 hWQ).trans_lt ((le_max_right _ _).trans_lt hmax)))

theorem staffed_common_right_debt
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r e b : Good}
    (h : CommonCrossedContext v x y E F t s r e b)
    (hA : Buys v 0 (commonAnchor x b) (commonQuartet F t r))
    (hB : ¬ Buys v 1 (commonBank e s) (commonQuartet F t r)) : HasCompleteEFX v := by
  classical
  by_contra hno
  let L := commonAnchor x b
  let G := commonBank e s
  let Q := commonQuartet F t r
  let W := insert t F
  let R := insert r G
  have hrG : r ∉ G := by
    have hre : r ≠ e := fun hh => h.base.not_left h.base.last_mem (hh.symm ▸ h.offender_mem)
    simp [G,commonBank,hre,h.base.mate_last.symm]
  have hWv (i : Agent) : value v i W = v i t + value v i F :=
    value_insert v i t F (h.base.not_right h.base.top_mem)
  have hRsub : value v 1 G ≤ value v 1 R :=
    value_subset_monotone h.base.nonnegative 1 (Finset.subset_insert _ _)
  have hhead := native_pair_double_pad_heads 1 (h.base.not_right h.base.top_mem)
    (h.base.not_right h.base.last_mem) h.base.top_last
    (fun f hf => h.base.right_rank h.base.top_mem hf)
  have hGmax : value v 1 G < value v 1 F + max (v 1 t) (v 1 r) := by
    by_contra! hcap
    apply hB
    exact fun c hc => (hhead c hc).trans hcap
  have hrt : v 1 r < v 1 t := by
    by_contra! htr
    rw [max_eq_right htr] at hGmax
    linarith [h.debt]
  have hGW : value v 1 G < value v 1 W := by
    rw [max_eq_left hrt.le] at hGmax
    rw [hWv]
    linarith
  have hQerase : Q.erase r = W := by
    ext c
    simp only [Q,W,commonQuartet,Finset.mem_erase,Finset.mem_insert]
    have htr := h.base.top_last
    have hrF := h.base.not_right h.base.last_mem
    aesop
  have hstock : Complete (![L,R,W,{y}] : Agent → Finset Good) := by
    have hh := complete_move_middle_atom h.stock (g := r) (by simp [commonQuartet])
    change Q.erase r = insert t F at hQerase
    change Complete (![L,R,insert t F,{y}] : Agent → Finset Good)
    change Complete (![L,R,Q.erase r,{y}] : Agent → Finset Good) at hh
    rw [hQerase] at hh
    exact hh
  have h0LW : Buys v 0 L W := buys_of_whole_le h.base.nonnegative 0 (by
    have hh := hA r (by simp [commonQuartet])
    change value v 0 (Q.erase r) ≤ value v 0 L at hh
    rw [hQerase] at hh
    exact hh)
  have hes : e ≠ s := fun hh => h.base.not_left h.base.mate_mem (hh ▸ h.offender_mem)
  have her : e ≠ r := fun hh => h.base.not_left h.base.last_mem (hh ▸ h.offender_mem)
  have hReq : R = ({e,s,r} : Finset Good) := by
    ext c
    simp only [R,G,commonBank,Finset.mem_insert,Finset.mem_singleton]
    aesop
  have h0LR : Buys v 0 L R := by
    change HeadBound v 0 R (value v 0 (commonAnchor x b))
    rw [hReq,h.anchor_value]
    exact triple_heads_of_two_atom_caps 0 x e s r (h.base.favorite 0) hes her h.base.mate_last (v 0 b)
      (h.base.left_rank h.base.mate_mem h.spare_mem) (h.base.left_rank h.base.last_mem h.spare_mem)
  have h1WR : Buys v 1 W R := by
    apply head_insert_pair_le 1 h.bank_card r hrG _ hGW.le
    intro c hcG
    rw [hWv]
    linarith [show v 1 c ≤ v 1 x from h.base.favorite 1 c,
      show v 1 x ≤ value v 1 F from h.base.pareto.2.1.2.2]
  have h1RW : Buys v 1 R W := by
    have hh := native_pair_pad_heads 1 h.base.pareto.2.1.2.1 t (h.base.not_right h.base.top_mem)
      (fun f hf => h.base.right_rank h.base.top_mem hf)
    exact fun c hc => (hh c hc).trans (h.bank_above.le.trans hRsub)
  have hW1 : v 1 x ≤ value v 1 W := h.base.pareto.2.1.2.2.trans
    (value_subset_monotone h.base.nonnegative 1 (Finset.subset_insert _ _))
  have hR1 : v 1 x ≤ value v 1 R := h.bank_paid.2.2.trans hRsub
  have hRc : R.card = 3 := by rw [Finset.card_insert_of_notMem hrG,h.bank_card]
  have hRp : R ⊆ pureGoods x y := Finset.insert_subset_iff.mpr ⟨h.base.pure h.base.last_mem,h.bank_paid.1⟩
  have hRF : Disjoint R F := by
    apply Finset.disjoint_left.mpr
    intro c hc hcF
    rw [hReq] at hc
    rcases Finset.mem_insert.mp hc with he | he
    · exact Finset.disjoint_left.mp h.base.pareto.2.2.1 h.offender_mem (he ▸ hcF)
    rcases Finset.mem_insert.mp he with he | he
    · exact h.base.not_right h.base.mate_mem (he ▸ hcF)
    · exact h.base.not_right h.base.last_mem ((Finset.mem_singleton.mp he) ▸ hcF)
  by_cases hgate : max (v 2 x) (v 2 b) ≤ max (value v 2 R) (value v 2 W)
  · have hxb : x ≠ b := (mem_pureGoods.mp (h.base.pareto.1.1 h.spare_mem)).1.symm
    apply hno
    exact left_fixed_two_offer_market h.base.nonnegative L R W y hstock h0LR h0LW
      (buys_pair_from_native_floor h.base.nonnegative 1 x (h.base.favorite 1) h.anchor_card.le hR1)
      (buys_pair_from_native_floor h.base.nonnegative 1 x (h.base.favorite 1) h.anchor_card.le hW1)
      h1RW h1WR
      (pair_heads_le_of_atoms 2 x b hxb _ ((le_max_left _ _).trans hgate) ((le_max_right _ _).trans hgate))
      (small_bundle_head_le_favorite v h.base.nonnegative 3 y (h.base.favorite 3) L h.anchor_card.le)
      (h.base.y_pure_triple hno 3 (Or.inr rfl) hRp hRc (Or.inr hRF))
      (h.base.y_right hno h.base.top_mem 3 (Or.inr rfl))
  · have hmax := lt_of_not_ge hgate
    have hG2 : value v 2 G ≤ value v 2 R := value_subset_monotone h.base.nonnegative 2 (Finset.subset_insert _ _)
    exact hno (complete_staffed_common_dominant h (hG2.trans_lt ((le_max_left _ _).trans_lt hmax))
      ((le_max_right _ _).trans_lt hmax))

/-- The entire common strict Y-order branch, with no scalar-market
or physical-head repair left as a theorem parameter. -/
theorem complete_staffed_common_order
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r e b : Good}
    (h : CommonCrossedContext v x y E F t s r e b) : HasCompleteEFX v := by
  classical
  by_cases hA : Buys v 0 (commonAnchor x b) (commonQuartet F t r)
  · by_cases hB : Buys v 1 (commonBank e s) (commonQuartet F t r)
    · exact staffed_common_neither_debt h hA hB
    · exact staffed_common_right_debt h hA hB
  · obtain ⟨q,hq,hmin⟩ := Finset.exists_min_image (commonQuartet F t r) (v 0)
      (Finset.card_pos.mp (by rw [h.quartet_card]; decide))
    apply complete_staffed_common_cut h
    refine ⟨hq,hmin,?_⟩
    by_contra! hcap
    apply hA
    intro c hc
    have hqv := value_erase v 0 q (commonQuartet F t r) hq
    have hcv := value_erase v 0 c (commonQuartet F t r) hc
    linarith [hmin c hc]

end Pro22TwoClans
