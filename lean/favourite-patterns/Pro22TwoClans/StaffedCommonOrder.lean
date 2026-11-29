import Pro22TwoClans.StaffedCrossed

/-!
The actual offending E+s head in the common strict Y ordering.
All new no-seed caps come from explicit physical paid pairs.
                                                
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

def commonBank (e s : Good) : Finset Good := {e,s}
def commonAnchor (x b : Good) : Finset Good := {x,b}
def commonQuartet (F : Finset Good) (t r : Good) : Finset Good := insert t (insert r F)

structure CommonCrossedContext (v : Valuation) (x y : Good) (E F : Finset Good)
    (t s r e b : Good) : Prop where
  base : CrossedStaffedContext v x y E F t s r
  left_distinct : e ≠ b
  left_eq : E = {e,b}
  debt : value v 1 F + v 1 r < value v 1 (commonBank e s)
  order : ∀ j : Agent, j = 2 ∨ j = 3 → v j t < v j s

theorem CrossedStaffedContext.exists_common
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r : Good}
    (h : CrossedStaffedContext v x y E F t s r) (hno : ¬ HasCompleteEFX v)
    (hB : ¬ Buys v 1 (insert r F) (insert s E)) :
    ∃ e b : Good, CommonCrossedContext v x y E F t s r e b := by
  classical
  have hA : Buys v 0 (insert r E) (insert t F) := h.variants.resolve_left hB
  have hbad : ¬ (∀ e ∈ E, v 1 s + v 1 e ≤ value v 1 (insert r F)) := by
    intro hall
    exact hB (head_insert_pair_le 1 h.pareto.1.2.1 s (h.not_left h.mate_mem) _
      (h.own1.trans (value_subset_monotone h.nonnegative 1 (Finset.subset_insert _ _))) hall)
  push_neg at hbad
  obtain ⟨e,he,hdebt⟩ := hbad
  have hrem : (E.erase e).card = 1 := by rw [Finset.card_erase_of_mem he,h.pareto.1.2.1]
  obtain ⟨b,hbEq⟩ := Finset.card_eq_one.mp hrem
  have hbR : b ∈ E.erase e := by rw [hbEq]; simp
  have heb : e ≠ b := (Finset.mem_erase.mp hbR).1.symm
  have hE : E = {e,b} := by
    have hh := Finset.insert_erase he
    rw [hbEq] at hh
    exact hh.symm
  have hes : e ≠ s := fun hh => h.not_left h.mate_mem (hh ▸ he)
  refine ⟨e,b,h,heb,hE,?_,?_⟩
  · rw [value_insert v 1 r F (h.not_right h.last_mem)] at hdebt
    have hs : value v 1 (commonBank e s) = v 1 e + v 1 s := by
      simp only [commonBank,value,Finset.sum_pair hes]
    rw [hs]
    linarith
  · intro j hj
    by_contra! horder
    exact hno (h.variant_right hno hA j hj horder)

theorem CommonCrossedContext.offender_mem
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r e b : Good}
    (h : CommonCrossedContext v x y E F t s r e b) : e ∈ E := by simp [h.left_eq]

theorem CommonCrossedContext.spare_mem
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r e b : Good}
    (h : CommonCrossedContext v x y E F t s r e b) : b ∈ E := by simp [h.left_eq]

theorem CommonCrossedContext.bank_value
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r e b : Good}
    (h : CommonCrossedContext v x y E F t s r e b) (i : Agent) :
    value v i (commonBank e s) = v i e + v i s := by
  have hes : e ≠ s := fun hh => h.base.not_left h.base.mate_mem (hh ▸ h.offender_mem)
  simp [commonBank,value,hes]

theorem CommonCrossedContext.anchor_value
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r e b : Good}
    (h : CommonCrossedContext v x y E F t s r e b) (i : Agent) :
    value v i (commonAnchor x b) = v i x + v i b := by
  have hbx : b ≠ x := (mem_pureGoods.mp (h.base.pareto.1.1 h.spare_mem)).1
  simp [commonAnchor,value,hbx.symm]

theorem CommonCrossedContext.bank_card
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r e b : Good}
    (h : CommonCrossedContext v x y E F t s r e b) : (commonBank e s).card = 2 := by
  have hes : e ≠ s := fun hh => h.base.not_left h.base.mate_mem (hh ▸ h.offender_mem)
  simp [commonBank,Finset.card_insert_of_notMem,hes]

theorem CommonCrossedContext.anchor_card
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r e b : Good}
    (h : CommonCrossedContext v x y E F t s r e b) : (commonAnchor x b).card = 2 := by
  have hbx : b ≠ x := (mem_pureGoods.mp (h.base.pareto.1.1 h.spare_mem)).1
  simp [commonAnchor,Finset.card_insert_of_notMem,hbx.symm]

theorem CommonCrossedContext.bank_above
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r e b : Good}
    (h : CommonCrossedContext v x y E F t s r e b) : value v 1 F < value v 1 (commonBank e s) := by
  linarith [h.debt,h.base.nonnegative 1 r]

theorem CommonCrossedContext.bank_paid
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r e b : Good}
    (h : CommonCrossedContext v x y E F t s r e b) :
    NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 1 (commonBank e s) :=
  ⟨Finset.insert_subset_iff.mpr ⟨h.base.pareto.1.1 h.offender_mem,
    Finset.singleton_subset_iff.mpr (h.base.pure h.base.mate_mem)⟩,
    h.bank_card,h.base.pareto.2.1.2.2.trans h.bank_above.le⟩

theorem CommonCrossedContext.anchor_floor
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r e b : Good}
    (h : CommonCrossedContext v x y E F t s r e b) (i : Agent) :
    v i x ≤ value v i (commonAnchor x b) := by
  rw [h.anchor_value]
  linarith [h.base.nonnegative i b]

theorem CommonCrossedContext.anchor_above_left
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r e b : Good}
    (h : CommonCrossedContext v x y E F t s r e b) :
    value v 0 E ≤ value v 0 (commonAnchor x b) := by
  rw [h.anchor_value,h.left_eq]
  simp only [value,Finset.sum_pair h.left_distinct]
  linarith [show v 0 e ≤ v 0 x from h.base.favorite 0 e]

theorem CommonCrossedContext.spare_low
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r e b : Good}
    (h : CommonCrossedContext v x y E F t s r e b) : v 1 b + v 1 r < v 1 s := by
  have hh := h.debt
  rw [h.bank_value] at hh
  have hown := h.base.own1
  rw [show value v 1 E = v 1 e + v 1 b by
    rw [h.left_eq]; simp only [value,Finset.sum_pair h.left_distinct]] at hown
  linarith

theorem CommonCrossedContext.quartet_pure
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r e b : Good}
    (h : CommonCrossedContext v x y E F t s r e b) : commonQuartet F t r ⊆ pureGoods x y :=
  Finset.insert_subset_iff.mpr ⟨h.base.pure h.base.top_mem,
    Finset.insert_subset_iff.mpr ⟨h.base.pure h.base.last_mem,h.base.pareto.2.1.1⟩⟩

theorem CommonCrossedContext.quartet_card
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r e b : Good}
    (h : CommonCrossedContext v x y E F t s r e b) : (commonQuartet F t r).card = 4 := by
  have ht : t ∉ insert r F := by simp [h.base.top_last,h.base.not_right h.base.top_mem]
  rw [commonQuartet,Finset.card_insert_of_notMem ht,
    Finset.card_insert_of_notMem (h.base.not_right h.base.last_mem),h.base.pareto.2.1.2.1]

theorem CommonCrossedContext.quartet_disjoint_left
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r e b : Good}
    (h : CommonCrossedContext v x y E F t s r e b) : Disjoint (commonQuartet F t r) E := by
  apply Finset.disjoint_left.mpr
  intro c hc hcE
  rcases Finset.mem_insert.mp hc with he | he
  · exact h.base.not_left h.base.top_mem (he ▸ hcE)
  rcases Finset.mem_insert.mp he with he | he
  · exact h.base.not_left h.base.last_mem (he ▸ hcE)
  · exact Finset.disjoint_left.mp h.base.pareto.2.2.1 hcE he

theorem CommonCrossedContext.quartet_disjoint_bank
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r e b : Good}
    (h : CommonCrossedContext v x y E F t s r e b) :
    Disjoint (commonQuartet F t r) (commonBank e s) := by
  have heQ : e ∉ commonQuartet F t r := fun hh => Finset.disjoint_left.mp h.quartet_disjoint_left hh h.offender_mem
  have hsQ : s ∉ commonQuartet F t r := by
    simp [commonQuartet,h.base.top_mate.symm,h.base.mate_last,h.base.not_right h.base.mate_mem]
  apply Finset.disjoint_left.mpr
  intro c hc hcG
  rcases Finset.mem_insert.mp hcG with he | he
  · exact heQ (he ▸ hc)
  · exact hsQ ((Finset.mem_singleton.mp he) ▸ hc)

theorem CommonCrossedContext.quartet_pair_cap_zero
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r e b : Good}
    (h : CommonCrossedContext v x y E F t s r e b)
    {T : Finset Good} (hT : T ⊆ commonQuartet F t r) (hTc : T.card = 2) :
    value v 0 T ≤ value v 0 E := by
  by_contra! hdebt
  have hpaid : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 0 T :=
    ⟨hT.trans h.quartet_pure,hTc,h.base.pareto.1.2.2.trans hdebt.le⟩
  have heq := (h.base.pareto.2.2.2 T (commonBank e s) hpaid h.bank_paid
    (h.quartet_disjoint_bank.mono_left hT) hdebt.le h.bank_above.le).2
  exact (ne_of_lt h.bank_above) heq.symm

theorem CommonCrossedContext.quartet_pair_cap_one
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r e b : Good}
    (h : CommonCrossedContext v x y E F t s r e b)
    {T : Finset Good} (hT : T ⊆ commonQuartet F t r) (hTc : T.card = 2) :
    value v 1 T ≤ value v 1 (commonBank e s) := by
  apply pair_cap_of_bank_and_pad_margins h.base.nonnegative 1 x (h.base.favorite 1)
    (E := F) _ h.bank_above.le ?_ hT hTc
  intro c hc hcF
  rcases Finset.mem_insert.mp hc with he | he
  · subst c
    exact h.base.cross1.le.trans h.bank_above.le
  rcases Finset.mem_insert.mp he with he | he
  · subst c
    linarith [h.debt,show v 1 x ≤ value v 1 F from h.base.pareto.2.1.2.2]
  · exact False.elim (hcF he)

theorem CommonCrossedContext.quartet_pair_cap_y
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r e b : Good}
    (h : CommonCrossedContext v x y E F t s r e b) (hno : ¬ HasCompleteEFX v)
    (j : Agent) (hj : j = 2 ∨ j = 3) {T : Finset Good}
    (hT : T ⊆ commonQuartet F t r) (hTc : T.card = 2) : value v j T ≤ v j y :=
  (staffed_opposite_disjoint_pair_cap h.base.nonnegative h.base.distinct h.base.favorite hno
    h.base.pareto.1 h.base.pareto.2.1 j hj (hT.trans h.quartet_pure) hTc
    (Or.inl (h.quartet_disjoint_left.mono_left hT))).le

theorem CommonCrossedContext.paid_y_contains_offender
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r e b : Good}
    (h : CommonCrossedContext v x y E F t s r e b) (hno : ¬ HasCompleteEFX v)
    (j : Agent) (hj : j = 2 ∨ j = 3) {T : Finset Good}
    (hT : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) j T) : e ∈ T := by
  have hcore := staffed_opposite_paid_subset_core h.base.nonnegative h.base.distinct
    h.base.favorite hno h.base.pareto.1 h.base.pareto.2.1 h.base.pareto.2.2.1 j hj hT
  have hsT : s ∉ T := fun hh => (Finset.mem_sdiff.mp h.base.mate_mem).2 (hcore hh)
  by_contra heT
  have hd : Disjoint (commonBank e s) T := by
    apply Finset.disjoint_left.mpr
    intro c hc hcT
    rcases Finset.mem_insert.mp hc with he | he
    · exact heT (he ▸ hcT)
    · exact hsT ((Finset.mem_singleton.mp he) ▸ hcT)
  exact hno (opposite_paid_pairs h.base.nonnegative x y h.base.distinct h.base.favorite
    (Or.inr rfl) hj h.bank_paid hT hd)

theorem CommonCrossedContext.y_pair_cap_omits_offender
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r e b : Good}
    (h : CommonCrossedContext v x y E F t s r e b) (hno : ¬ HasCompleteEFX v)
    (j : Agent) (hj : j = 2 ∨ j = 3) {T : Finset Good}
    (hT : T ⊆ pureGoods x y) (hTc : T.card = 2) (he : e ∉ T) : value v j T ≤ v j y := by
  by_contra! hdebt
  have hjp : twoClanAnchors x y j = y := by rcases hj with rfl | rfl <;> rfl
  exact he (h.paid_y_contains_offender hno j hj ⟨hT,hTc,by simpa only [hjp] using hdebt.le⟩)

theorem CommonCrossedContext.stock
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r e b : Good}
    (h : CommonCrossedContext v x y E F t s r e b) :
    Complete (![commonAnchor x b,commonBank e s,commonQuartet F t r,{y}] : Agent → Finset Good) := by
  have hO : bankExterior x y E F = {s,r,t} := by
    rw [h.base.outside_eq]
    ext c
    simp [or_comm,or_left_comm,or_assoc]
  have old := staffed_padded_split_partition h.base.distinct h.base.pareto.1.1 h.base.pareto.2.1.1
    h.base.pareto.1.2.1 h.base.pareto.2.1.2.1 h.base.pareto.2.2.1
    h.base.mate_mem h.base.last_mem h.base.top_mem h.base.mate_last h.base.top_mate.symm h.base.top_last.symm hO
  have moved := complete_move_first_atom old (g := r) (by simp)
  have step : Complete (![E,commonQuartet F t r,{x,s},{y}] : Agent → Finset Good) := by
    simpa [h.base.not_left h.base.last_mem,commonQuartet,Finset.insert_comm] using moved
  have hd := complete_row_disjoint step (by decide : (0 : Agent) ≠ 2)
  have hold : ScalarStock (E ∪ ({x,s} : Finset Good)) E ({x,s} : Finset Good) := ⟨hd,rfl⟩
  have hbe : b ≠ e := h.left_distinct.symm
  have hbs : b ≠ s := fun hh => h.base.not_left h.base.mate_mem (hh ▸ h.spare_mem)
  have hxe : x ≠ e := (mem_pureGoods.mp (h.base.pareto.1.1 h.offender_mem)).1.symm
  have hxs : x ≠ s := (mem_pureGoods.mp (h.base.pure h.base.mate_mem)).1.symm
  have hnew : ScalarStock (E ∪ ({x,s} : Finset Good)) (commonAnchor x b) (commonBank e s) := by
    constructor
    · apply Finset.disjoint_left.mpr
      intro c hc hc'
      simp only [commonAnchor,commonBank,Finset.mem_insert,Finset.mem_singleton] at hc hc'
      aesop
    · rw [h.left_eq]
      ext c
      simp only [commonAnchor,commonBank,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
      aesop
  exact complete_swap_middle (complete_recut_first_third step hold hnew)

theorem CommonCrossedContext.y_quartet_heads
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r e b : Good}
    (h : CommonCrossedContext v x y E F t s r e b) (hno : ¬ HasCompleteEFX v)
    (j : Agent) (hj : j = 2 ∨ j = 3) : HeadBound v j (commonQuartet F t r) (v j y) := by
  intro q hq
  by_contra! hdebt
  apply hno
  refine staffed_quartet_actual_head_spend h.base.nonnegative x y h.base.favorite
    (commonAnchor x b) (commonBank e s) (commonQuartet F t r) h.stock
    h.anchor_card.le h.bank_card.le h.quartet_card (h.anchor_floor 0) h.bank_paid.2.2
    ?_ ?_ ?_ j hj q hq hdebt.le
  · intro c hc d hd
    apply (h.quartet_pair_cap_zero ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) ?_).trans h.anchor_above_left
    rw [Finset.card_erase_of_mem hd,Finset.card_erase_of_mem hc,h.quartet_card]
  · intro c hc d hd
    apply h.quartet_pair_cap_one ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
    rw [Finset.card_erase_of_mem hd,Finset.card_erase_of_mem hc,h.quartet_card]
  · intro i hi T hT hTc
    exact h.quartet_pair_cap_y hno i hi hT hTc

structure CommonDebtCut (v : Valuation) (x b : Good) (F : Finset Good) (t r q : Good) : Prop where
  mem : q ∈ commonQuartet F t r
  minimum : ∀ c ∈ commonQuartet F t r, v 0 q ≤ v 0 c
  debt : value v 0 (commonAnchor x b) < value v 0 ((commonQuartet F t r).erase q)

theorem CommonDebtCut.below_spare
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r e b q : Good}
    (hc : CommonDebtCut v x b F t r q) (h : CommonCrossedContext v x y E F t s r e b) :
    v 0 q ≤ v 0 b := (hc.minimum t (by simp [commonQuartet])).trans
      (h.base.left_rank h.base.top_mem h.spare_mem)

theorem CommonDebtCut.funded_pair
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r e b q : Good}
    (hc : CommonDebtCut v x b F t r q) (h : CommonCrossedContext v x y E F t s r e b) :
    ∃ P : Finset Good, NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 0 P ∧
      P ⊆ (commonQuartet F t r).erase q := by
  classical
  have choose (z : Good) (hz : z ∈ (commonQuartet F t r).erase q) (hzv : v 0 z ≤ v 0 b) :
      ∃ P : Finset Good, NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 0 P ∧
        P ⊆ (commonQuartet F t r).erase q := by
    let W := (commonQuartet F t r).erase q
    let P := W.erase z
    have hPW : P ⊆ W := Finset.erase_subset _ _
    have hPc : P.card = 2 := by
      rw [Finset.card_erase_of_mem hz,Finset.card_erase_of_mem hc.mem,h.quartet_card]
    refine ⟨P,⟨hPW.trans ((Finset.erase_subset _ _).trans h.quartet_pure),hPc,?_⟩,hPW⟩
    change v 0 x ≤ value v 0 P
    have hh := value_erase v 0 z W hz
    have hdebt := hc.debt
    rw [h.anchor_value] at hdebt
    linarith
  by_cases hqt : q = t
  · subst q
    exact choose r (Finset.mem_erase.mpr ⟨h.base.top_last.symm,by simp [commonQuartet]⟩)
      (h.base.left_rank h.base.last_mem h.spare_mem)
  · exact choose t (Finset.mem_erase.mpr ⟨Ne.symm hqt,by simp [commonQuartet]⟩)
      (h.base.left_rank h.base.top_mem h.spare_mem)

theorem CommonDebtCut.not_left
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r e b q : Good}
    (hc : CommonDebtCut v x b F t r q) (h : CommonCrossedContext v x y E F t s r e b) : q ∉ E :=
  fun hh => Finset.disjoint_left.mp h.quartet_disjoint_left hc.mem hh

theorem CommonDebtCut.not_bank
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r e b q : Good}
    (hc : CommonDebtCut v x b F t r q) (h : CommonCrossedContext v x y E F t s r e b) :
    q ∉ commonBank e s := fun hh => Finset.disjoint_left.mp h.quartet_disjoint_bank hc.mem hh

theorem CommonDebtCut.not_anchor
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r e b q : Good}
    (hc : CommonDebtCut v x b F t r q) (h : CommonCrossedContext v x y E F t s r e b) :
    q ∉ commonAnchor x b := by
  have hqx : q ≠ x := (mem_pureGoods.mp (h.quartet_pure hc.mem)).1
  have hqb : q ≠ b := fun hh => hc.not_left h (hh.symm ▸ h.spare_mem)
  simp [commonAnchor,hqx,hqb]

theorem CommonDebtCut.stock
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r e b q : Good}
    (hc : CommonDebtCut v x b F t r q) (h : CommonCrossedContext v x y E F t s r e b) :
    Complete (![(commonQuartet F t r).erase q,commonBank e s,insert q (commonAnchor x b),{y}] : Agent → Finset Good) :=
  complete_cycle_three (complete_cycle_three (complete_move_middle_atom (complete_swap_first h.stock) hc.mem))

theorem CommonDebtCut.foreign_caps
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r e b q : Good}
    (hc : CommonDebtCut v x b F t r q) (h : CommonCrossedContext v x y E F t s r e b)
    (hno : ¬ HasCompleteEFX v) (j : Agent) (hj : j = 2 ∨ j = 3) :
    v j x + v j b < v j y ∧ v j x + v j q < v j y := by
  obtain ⟨P,hP,hPW⟩ := hc.funded_pair h
  have hPQ : P ⊆ commonQuartet F t r := hPW.trans (Finset.erase_subset _ _)
  have hd := h.quartet_disjoint_bank.mono_left hPQ
  have hbP : b ∉ P := fun hh => Finset.disjoint_left.mp h.quartet_disjoint_left (hPQ hh) h.spare_mem
  have hqP : q ∉ P := fun hh => (Finset.mem_erase.mp (hPW hh)).1 rfl
  have hbs : b ≠ s := fun hh => h.base.not_left h.base.mate_mem (hh ▸ h.spare_mem)
  have hbG : b ∉ commonBank e s := by simp [commonBank,h.left_distinct.symm,hbs]
  have hbO : b ∈ bankExterior x y P (commonBank e s) := by
    apply Finset.mem_sdiff.mpr
    exact ⟨h.base.pareto.1.1 h.spare_mem,by simpa only [Finset.mem_union,not_or] using And.intro hbP hbG⟩
  have hqO : q ∈ bankExterior x y P (commonBank e s) := by
    apply Finset.mem_sdiff.mpr
    exact ⟨h.quartet_pure hc.mem,by simpa only [Finset.mem_union,not_or] using And.intro hqP (hc.not_bank h)⟩
  exact ⟨staffed_opposite_foreign_pad_cap h.base.nonnegative h.base.distinct h.base.favorite hno hP h.bank_paid hd j hj hbO,
    staffed_opposite_foreign_pad_cap h.base.nonnegative h.base.distinct h.base.favorite hno hP h.bank_paid hd j hj hqO⟩

theorem CommonDebtCut.offender_pair_y
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r e b q : Good}
    (hc : CommonDebtCut v x b F t r q) (h : CommonCrossedContext v x y E F t s r e b)
    (hno : ¬ HasCompleteEFX v) (j : Agent) (hj : j = 2 ∨ j = 3) : v j e + v j q ≤ v j y := by
  have heq : e ≠ q := fun hh => hc.not_left h (hh ▸ h.offender_mem)
  by_contra! hpay
  have hjp : twoClanAnchors x y j = y := by rcases hj with rfl | rfl <;> rfl
  have hT : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) j ({e,q} : Finset Good) := by
    refine ⟨Finset.insert_subset_iff.mpr ⟨h.base.pareto.1.1 h.offender_mem,
      Finset.singleton_subset_iff.mpr (h.quartet_pure hc.mem)⟩,
      by simp [Finset.card_insert_of_notMem,heq],?_⟩
    simpa [hjp,value,heq] using hpay.le
  obtain ⟨P,hP,hPW⟩ := hc.funded_pair h
  have heP : e ∉ P := fun hh => Finset.disjoint_left.mp h.quartet_disjoint_left
    (Finset.mem_of_mem_erase (hPW hh)) h.offender_mem
  have hqP : q ∉ P := fun hh => (Finset.mem_erase.mp (hPW hh)).1 rfl
  have hd : Disjoint P ({e,q} : Finset Good) := by
    apply Finset.disjoint_left.mpr
    intro c hcP hcT
    rcases Finset.mem_insert.mp hcT with he | he
    · exact heP (he ▸ hcP)
    · exact hqP ((Finset.mem_singleton.mp he) ▸ hcP)
  exact hno (opposite_paid_pairs h.base.nonnegative x y h.base.distinct h.base.favorite
    (Or.inl rfl) hj hP hT hd)

theorem CommonDebtCut.padded_anchor_y
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r e b q : Good}
    (hc : CommonDebtCut v x b F t r q) (h : CommonCrossedContext v x y E F t s r e b)
    (hno : ¬ HasCompleteEFX v) (j : Agent) (hj : j = 2 ∨ j = 3) :
    HeadBound v j (insert q (commonAnchor x b)) (v j y) := by
  have hqb : q ≠ b := fun hh => hc.not_left h (hh.symm ▸ h.spare_mem)
  have hqe : q ≠ e := fun hh => hc.not_left h (hh.symm ▸ h.offender_mem)
  have hf := hc.foreign_caps h hno j hj
  have hbq : v j b + v j q ≤ v j y := by
    have hh := h.y_pair_cap_omits_offender hno j hj
      (Finset.insert_subset_iff.mpr ⟨h.base.pareto.1.1 h.spare_mem,
        Finset.singleton_subset_iff.mpr (h.quartet_pure hc.mem)⟩)
      (by simp [Finset.card_insert_of_notMem,hqb.symm] : ({b,q} : Finset Good).card = 2)
      (by simp [h.left_distinct,hqe.symm])
    simpa [value,hqb.symm] using hh
  apply head_insert_pair_le j h.anchor_card q (hc.not_anchor h) _
    (by simpa only [h.anchor_value] using hf.1.le)
  intro c hcL
  rcases Finset.mem_insert.mp hcL with he | he
  · subst c
    linarith [hf.2]
  · have he := Finset.mem_singleton.mp he
    subst c
    linarith

end Pro22TwoClans
