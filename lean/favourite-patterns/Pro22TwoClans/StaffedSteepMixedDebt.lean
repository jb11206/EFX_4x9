import Pro22TwoClans.StaffedSteepRawDebt

/-!
The maximal mixed a+r debt in Section 9 of the pinned staffed proof.
All packet predicates retain actual physical deletions.
                                                
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

def mixedBank (a r : Good) : Finset Good := {a,r}
def mixedAnchor (x b : Good) : Finset Good := {x,b}
def mixedOuter (x y p : Good) (E F : Finset Good) : Finset Good :=
  insert p (bankExterior x y E F)

structure MixedSteepDebt (v : Valuation) (x y : Good) (E F : Finset Good)
    (t u w p r a b : Good) : Prop where
  base : SteepStaffedContext v x y E F t u w
  cut : SteepCut v E F u w r
  left_distinct : a ≠ b
  right_distinct : p ≠ r
  left_eq : E = {a,b}
  right_eq : F = {p,r}
  debt : value v 1 (steepNativePair x t) < value v 1 (mixedBank a r)
  maximal : HeadBound v 1 (insert r E) (value v 1 (mixedBank a r))

theorem MixedSteepDebt.left_mem
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w p r a b : Good}
    (h : MixedSteepDebt v x y E F t u w p r a b) : a ∈ E := by simp [h.left_eq]

theorem MixedSteepDebt.spare_mem
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w p r a b : Good}
    (h : MixedSteepDebt v x y E F t u w p r a b) : b ∈ E := by simp [h.left_eq]

theorem MixedSteepDebt.core_mem
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w p r a b : Good}
    (h : MixedSteepDebt v x y E F t u w p r a b) : r ∈ F := by simp [h.right_eq]

theorem MixedSteepDebt.mate_mem
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w p r a b : Good}
    (h : MixedSteepDebt v x y E F t u w p r a b) : p ∈ F := by simp [h.right_eq]

theorem MixedSteepDebt.cross
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w p r a b : Good}
    (h : MixedSteepDebt v x y E F t u w p r a b)
    {c d : Good} (hc : c ∈ E) (hd : d ∈ F) : c ≠ d :=
  fun he => Finset.disjoint_left.mp h.base.pareto.2.2.1 hc (he.symm ▸ hd)

theorem MixedSteepDebt.anchor_value
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w p r a b : Good}
    (h : MixedSteepDebt v x y E F t u w p r a b) (i : Agent) :
    value v i (mixedAnchor x b) = v i x + v i b := by
  have hbx : b ≠ x := (mem_pureGoods.mp (h.base.pareto.1.1 h.spare_mem)).1
  simp [mixedAnchor,value,hbx.symm]

theorem MixedSteepDebt.bank_value
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w p r a b : Good}
    (h : MixedSteepDebt v x y E F t u w p r a b) (i : Agent) :
    value v i (mixedBank a r) = v i a + v i r := by
  simp [mixedBank,value,h.cross h.left_mem h.core_mem]

theorem MixedSteepDebt.anchor_card
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w p r a b : Good}
    (h : MixedSteepDebt v x y E F t u w p r a b) : (mixedAnchor x b).card = 2 := by
  have hbx : b ≠ x := (mem_pureGoods.mp (h.base.pareto.1.1 h.spare_mem)).1
  simp [mixedAnchor,Finset.card_insert_of_notMem,hbx.symm]

theorem MixedSteepDebt.bank_card
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w p r a b : Good}
    (h : MixedSteepDebt v x y E F t u w p r a b) : (mixedBank a r).card = 2 := by
  simp [mixedBank,Finset.card_insert_of_notMem,h.cross h.left_mem h.core_mem]

theorem MixedSteepDebt.anchor_floor
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w p r a b : Good}
    (h : MixedSteepDebt v x y E F t u w p r a b) (i : Agent) :
    v i x ≤ value v i (mixedAnchor x b) := by
  rw [h.anchor_value]
  linarith [h.base.nonnegative i b]

theorem MixedSteepDebt.anchor_above_left
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w p r a b : Good}
    (h : MixedSteepDebt v x y E F t u w p r a b) :
    value v 0 E ≤ value v 0 (mixedAnchor x b) := by
  rw [h.anchor_value,h.left_eq]
  simp only [value,Finset.sum_pair h.left_distinct]
  linarith [(show v 0 a ≤ v 0 x from h.base.favorite 0 a)]

theorem MixedSteepDebt.bank_paid
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w p r a b : Good}
    (h : MixedSteepDebt v x y E F t u w p r a b) :
    NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 1 (mixedBank a r) :=
  ⟨Finset.insert_subset_iff.mpr ⟨h.base.pareto.1.1 h.left_mem,
      Finset.singleton_subset_iff.mpr (h.base.pareto.2.1.1 h.core_mem)⟩,
    h.bank_card,(h.base.native_pair_floor 1).trans h.debt.le⟩

theorem MixedSteepDebt.triple_eq
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w p r a b : Good}
    (h : MixedSteepDebt v x y E F t u w p r a b) :
    (steepQuartet F u w).erase r = ({p,u,w} : Finset Good) := by
  have hru : r ≠ u := fun he => h.base.not_right h.base.left_mem (he ▸ h.core_mem)
  have hrw : r ≠ w := fun he => h.base.not_right h.base.right_mem (he ▸ h.core_mem)
  rw [steepQuartet,h.right_eq,Finset.erase_insert_of_ne hru.symm,
    Finset.erase_insert_of_ne hrw.symm,Finset.erase_insert_of_ne h.right_distinct,
    Finset.erase_singleton,Finset.insert_empty]
  ext c
  simp only [Finset.mem_insert,Finset.mem_singleton]
  tauto

theorem MixedSteepDebt.paid_mate_pad
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w p r a b : Good}
    (h : MixedSteepDebt v x y E F t u w p r a b) :
    NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 0 ({p,u} : Finset Good) := by
  have hpu : p ≠ u := fun he => h.base.not_right h.base.left_mem (he ▸ h.mate_mem)
  have hpw : p ≠ w := fun he => h.base.not_right h.base.right_mem (he ▸ h.mate_mem)
  have hv : value v 0 ((steepQuartet F u w).erase r) = v 0 p + v 0 u + v 0 w := by
    rw [h.triple_eq]
    simp [value,hpu,hpw,h.base.left_right]
    ring
  have hd := h.cut.debt
  rw [hv] at hd
  refine ⟨Finset.insert_subset_iff.mpr ⟨h.base.pareto.2.1.1 h.mate_mem,
    Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp h.base.left_mem).1⟩,
    by simp [Finset.card_insert_of_notMem,hpu],?_⟩
  change v 0 x ≤ value v 0 ({p,u} : Finset Good)
  simp only [value,Finset.sum_pair hpu]
  linarith [h.base.high w h.base.right_mem]

theorem MixedSteepDebt.new_disjoint
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w p r a b : Good}
    (h : MixedSteepDebt v x y E F t u w p r a b) :
    Disjoint ({p,u} : Finset Good) (mixedBank a r) := by
  have hpa := (h.cross h.left_mem h.mate_mem).symm
  have hua : u ≠ a := fun he => h.base.not_left h.base.left_mem (he.symm ▸ h.left_mem)
  have hur : u ≠ r := fun he => h.base.not_right h.base.left_mem (he.symm ▸ h.core_mem)
  apply Finset.disjoint_left.mpr
  intro c hc hc'
  simp only [mixedBank,Finset.mem_insert,Finset.mem_singleton] at hc hc'
  have hpr := h.right_distinct
  aesop

theorem MixedSteepDebt.spare_new_outside
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w p r a b : Good}
    (h : MixedSteepDebt v x y E F t u w p r a b) :
    b ∈ bankExterior x y ({p,u} : Finset Good) (mixedBank a r) := by
  have hbp := h.cross h.spare_mem h.mate_mem
  have hbr := h.cross h.spare_mem h.core_mem
  have hbu : b ≠ u := fun he => h.base.not_left h.base.left_mem (he ▸ h.spare_mem)
  apply Finset.mem_sdiff.mpr
  refine ⟨h.base.pareto.1.1 h.spare_mem,?_⟩
  simp [mixedBank,hbp,hbr,hbu,h.left_distinct.symm]

theorem MixedSteepDebt.y_anchor_spare
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w p r a b : Good}
    (h : MixedSteepDebt v x y E F t u w p r a b) (hno : ¬ HasCompleteEFX v)
    (j : Agent) (hj : j = 2 ∨ j = 3) : v j x + v j b < v j y :=
  staffed_opposite_foreign_pad_cap h.base.nonnegative h.base.distinct h.base.favorite hno
    h.paid_mate_pad h.bank_paid h.new_disjoint j hj h.spare_new_outside

theorem MixedSteepDebt.y_bank_cap
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w p r a b : Good}
    (h : MixedSteepDebt v x y E F t u w p r a b) (hno : ¬ HasCompleteEFX v)
    (j : Agent) (hj : j = 2 ∨ j = 3) : value v j (mixedBank a r) < v j y :=
  (staffed_opposite_raw_caps h.base.nonnegative h.base.distinct h.base.favorite hno
    h.paid_mate_pad h.bank_paid h.new_disjoint j hj).2

theorem MixedSteepDebt.rank_spare
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w p r a b : Good}
    (h : MixedSteepDebt v x y E F t u w p r a b) (c : Good)
    (hc : c ∈ bankExterior x y E F) : v 0 c ≤ v 0 b :=
  pareto_staffed_atom_ge_spare h.base.pareto (Finset.mem_sdiff.mp hc).1
    (h.base.not_left hc) (h.base.not_right hc) h.spare_mem

theorem MixedSteepDebt.anchor_pair_caps
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w p r a b : Good}
    (h : MixedSteepDebt v x y E F t u w p r a b)
    {P : Finset Good} (hP : P ⊆ mixedOuter x y p E F) (hPc : P.card = 2) :
    value v 0 P ≤ value v 0 (mixedAnchor x b) := by
  apply pair_cap_of_bank_and_pad_margins h.base.nonnegative 0 x (h.base.favorite 0)
    (E := ({p} : Finset Good)) (value v 0 (mixedAnchor x b)) ?_ ?_ hP hPc
  · have hh := (h.base.favorite 0 p).trans (h.anchor_floor 0)
    simpa [value] using hh
  · intro c hc hcP
    have hcp : c ≠ p := fun he => hcP (by simp [he])
    have hcO : c ∈ bankExterior x y E F := (Finset.mem_insert.mp hc).resolve_left hcp
    rw [h.anchor_value]
    linarith [h.rank_spare c hcO]

theorem MixedSteepDebt.outer_heads
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w p r a b : Good}
    (h : MixedSteepDebt v x y E F t u w p r a b) :
    HeadBound v 1 (mixedOuter x y p E F) (value v 1 (mixedBank a r)) := by
  have hpt : p ≠ t := fun he => h.base.not_right h.base.top_mem (he ▸ h.mate_mem)
  have hpu : p ≠ u := fun he => h.base.not_right h.base.left_mem (he ▸ h.mate_mem)
  have hpw : p ≠ w := fun he => h.base.not_right h.base.right_mem (he ▸ h.mate_mem)
  have hrank (c : Good) (hc : c ∈ bankExterior x y E F) (d : Good) (hd : d ∈ F) : v 1 c ≤ v 1 d :=
    pareto_staffed_atom_ge_spare h.base.pareto.swap (Finset.mem_sdiff.mp hc).1
      (h.base.not_right hc) (h.base.not_left hc) hd
  have hFv : value v 1 F = v 1 p + v 1 r := by simp [h.right_eq,value,h.right_distinct]
  have hsmall : v 1 p + max (v 1 u) (v 1 w) < v 1 x := by
    have hs := h.base.steep
    rw [hFv] at hs
    linarith [hrank t h.base.top_mem r h.core_mem]
  have hQeq : mixedOuter x y p E F = insert u (insert w ({p,t} : Finset Good)) := by
    rw [mixedOuter,h.base.outside_eq]
    ext c
    simp only [Finset.mem_insert,Finset.mem_singleton]
    aesop
  have huPT : u ∉ ({p,t} : Finset Good) := by simp [hpu.symm,h.base.top_left.symm]
  have hwPT : w ∉ ({p,t} : Finset Good) := by simp [hpw.symm,h.base.top_right.symm]
  have hpairVal : value v 1 ({p,t} : Finset Good) = v 1 p + v 1 t := by simp [value,hpt]
  have hhead := native_pair_double_pad_heads 1 huPT hwPT h.base.left_right (by
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact hrank u h.base.left_mem _ h.mate_mem
    · have he := Finset.mem_singleton.mp hc
      subst c
      exact h.base.top u h.base.left_mem)
  intro c hc
  rw [hQeq] at hc ⊢
  have hh := hhead c hc
  rw [hpairVal] at hh
  have hd := h.debt
  rw [h.base.pair_value] at hd
  linarith

theorem MixedSteepDebt.outer_pure
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w p r a b : Good}
    (h : MixedSteepDebt v x y E F t u w p r a b) : mixedOuter x y p E F ⊆ pureGoods x y :=
  Finset.insert_subset_iff.mpr ⟨h.base.pareto.2.1.1 h.mate_mem,
    fun _ hh => (Finset.mem_sdiff.mp hh).1⟩

theorem MixedSteepDebt.outer_disjoint_left
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w p r a b : Good}
    (h : MixedSteepDebt v x y E F t u w p r a b) : Disjoint (mixedOuter x y p E F) E := by
  apply Finset.disjoint_left.mpr
  intro c hc hcE
  rcases Finset.mem_insert.mp hc with he | he
  · exact Finset.disjoint_left.mp h.base.pareto.2.2.1 (he ▸ hcE) h.mate_mem
  · exact (Finset.mem_sdiff.mp he).2 (Finset.mem_union_left F hcE)

theorem MixedSteepDebt.outer_card
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w p r a b : Good}
    (h : MixedSteepDebt v x y E F t u w p r a b) : (mixedOuter x y p E F).card = 4 := by
  have hpO : p ∉ bankExterior x y E F := fun hh => h.base.not_right hh h.mate_mem
  rw [mixedOuter,Finset.card_insert_of_notMem hpO]
  have hOc := staffed_exterior_card h.base.distinct h.base.pareto.1.1 h.base.pareto.2.1.1
    h.base.pareto.1.2.1 h.base.pareto.2.1.2.1 h.base.pareto.2.2.1
  omega

theorem MixedSteepDebt.core_not_outer
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w p r a b : Good}
    (h : MixedSteepDebt v x y E F t u w p r a b) : r ∉ mixedOuter x y p E F := by
  intro hh
  rcases Finset.mem_insert.mp hh with he | he
  · exact h.right_distinct he.symm
  · exact h.base.not_right he h.core_mem

theorem MixedSteepDebt.outer_y_pair_caps
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w p r a b : Good}
    (h : MixedSteepDebt v x y E F t u w p r a b) (hno : ¬ HasCompleteEFX v)
    (j : Agent) (hj : j = 2 ∨ j = 3) (P : Finset Good)
    (hP : P ⊆ mixedOuter x y p E F) (hPc : P.card = 2) : value v j P ≤ v j y :=
  (staffed_opposite_disjoint_pair_cap h.base.nonnegative h.base.distinct h.base.favorite hno
    h.base.pareto.1 h.base.pareto.2.1 j hj (hP.trans h.outer_pure) hPc
    (Or.inl (h.outer_disjoint_left.mono_left hP))).le

theorem MixedSteepDebt.stock
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w p r a b : Good}
    (h : MixedSteepDebt v x y E F t u w p r a b) :
    Complete (![mixedAnchor x b,mixedBank a r,mixedOuter x y p E F,{y}] : Agent → Finset Good) := by
  classical
  let L := mixedAnchor x b
  let P := mixedBank a r
  let Q := mixedOuter x y p E F
  have hPpure : P ⊆ pureGoods x y := h.bank_paid.1
  have hxP : x ∉ P := fun hh => (mem_pureGoods.mp (hPpure hh)).1 rfl
  have hyP : y ∉ P := fun hh => (mem_pureGoods.mp (hPpure hh)).2 rfl
  have hxQ : x ∉ Q := fun hh => (mem_pureGoods.mp (h.outer_pure hh)).1 rfl
  have hyQ : y ∉ Q := fun hh => (mem_pureGoods.mp (h.outer_pure hh)).2 rfl
  have hbQ : b ∉ Q := fun hh => Finset.disjoint_left.mp h.outer_disjoint_left hh h.spare_mem
  have haQ : a ∉ Q := fun hh => Finset.disjoint_left.mp h.outer_disjoint_left hh h.left_mem
  have hbP : b ∉ P := by simp [P,mixedBank,h.left_distinct.symm,h.cross h.spare_mem h.core_mem]
  have hyL : y ∉ L := by
    have hby : b ≠ y := (mem_pureGoods.mp (h.base.pareto.1.1 h.spare_mem)).2
    simp [L,mixedAnchor,h.base.distinct.symm,hby.symm]
  have hLP : Disjoint L P := by
    apply Finset.disjoint_left.mpr
    intro c hc hcP
    rcases Finset.mem_insert.mp hc with he | he
    · exact hxP (he ▸ hcP)
    · exact hbP ((Finset.mem_singleton.mp he) ▸ hcP)
  have hLQ : Disjoint L Q := by
    apply Finset.disjoint_left.mpr
    intro c hc hcQ
    rcases Finset.mem_insert.mp hc with he | he
    · exact hxQ (he ▸ hcQ)
    · exact hbQ ((Finset.mem_singleton.mp he) ▸ hcQ)
  have hPQ : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro c hc hcQ
    rcases Finset.mem_insert.mp hc with he | he
    · exact haQ (he ▸ hcQ)
    · exact h.core_not_outer ((Finset.mem_singleton.mp he) ▸ hcQ)
  have hLY : Disjoint L ({y} : Finset Good) := by simpa using hyL
  have hPY : Disjoint P ({y} : Finset Good) := by simpa using hyP
  have hQY : Disjoint Q ({y} : Finset Good) := by simpa using hyQ
  apply complete_of_disjoint_card
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | contradiction
      | exact hLP
      | exact hLP.symm
      | exact hLQ
      | exact hLQ.symm
      | exact hPQ
      | exact hPQ.symm
      | exact hLY
      | exact hLY.symm
      | exact hPY
      | exact hPY.symm
      | exact hQY
      | exact hQY.symm
  · rw [Fin.sum_univ_four]
    change L.card + P.card + Q.card + ({y} : Finset Good).card = 9
    rw [h.anchor_card,h.bank_card,h.outer_card,Finset.card_singleton]

theorem MixedSteepDebt.outer_erase_top
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w p r a b : Good}
    (h : MixedSteepDebt v x y E F t u w p r a b) :
    (mixedOuter x y p E F).erase t = (steepQuartet F u w).erase r := by
  have hpt : p ≠ t := fun he => h.base.not_right h.base.top_mem (he ▸ h.mate_mem)
  rw [mixedOuter,h.base.outside_eq,h.triple_eq]
  ext c
  simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
  have htu := h.base.top_left
  have htw := h.base.top_right
  aesop

theorem MixedSteepDebt.padded_stock
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w p r a b : Good}
    (h : MixedSteepDebt v x y E F t u w p r a b) :
    Complete (![(steepQuartet F u w).erase r,insert t (mixedBank a r),mixedAnchor x b,{y}] : Agent → Finset Good) := by
  have htQ : t ∈ mixedOuter x y p E F := Finset.mem_insert_of_mem h.base.top_mem
  have moved := complete_swap_first (complete_cycle_three (complete_move_middle_atom h.stock htQ))
  simpa only [h.outer_erase_top] using moved

theorem MixedSteepDebt.recut_stock
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w p r a b : Good}
    (h : MixedSteepDebt v x y E F t u w p r a b) {l : Good}
    (hl : l ∈ mixedOuter x y p E F) :
    Complete (![(mixedOuter x y p E F).erase l,mixedBank a r,insert l (mixedAnchor x b),{y}] : Agent → Finset Good) := by
  exact complete_cycle_three (complete_cycle_three
    (complete_move_middle_atom (complete_swap_first h.stock) hl))

theorem MixedSteepDebt.padded_bank_heads_zero
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w p r a b : Good}
    (h : MixedSteepDebt v x y E F t u w p r a b) :
    HeadBound v 0 (insert t (mixedBank a r)) (value v 0 E) := by
  have htP : t ∉ mixedBank a r := by
    simp only [mixedBank,Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨fun he => h.base.not_left h.base.top_mem (he.symm ▸ h.left_mem),
      fun he => h.base.not_right h.base.top_mem (he.symm ▸ h.core_mem)⟩
  have hru : v 0 r ≤ v 0 u := h.cut.minimum u (by simp [steepQuartet])
  apply head_insert_pair_le 0 h.bank_card t htP (value v 0 E)
  · rw [h.bank_value]
    linarith [(show v 0 a ≤ v 0 x from h.base.favorite 0 a),h.base.high u h.base.left_mem]
  · intro c hc
    linarith [(show v 0 c ≤ v 0 x from h.base.favorite 0 c),h.base.high t h.base.top_mem]

theorem MixedSteepDebt.padded_bank_heads_one
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w p r a b : Good}
    (h : MixedSteepDebt v x y E F t u w p r a b) :
    HeadBound v 1 (insert t (mixedBank a r)) (value v 1 (mixedBank a r)) := by
  have htP : t ∉ mixedBank a r := by
    simp only [mixedBank,Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨fun he => h.base.not_left h.base.top_mem (he.symm ▸ h.left_mem),
      fun he => h.base.not_right h.base.top_mem (he.symm ▸ h.core_mem)⟩
  apply head_insert_pair_le 1 h.bank_card t htP _ le_rfl
  intro c hc
  have hd := h.debt
  rw [h.base.pair_value] at hd
  linarith [(show v 1 c ≤ v 1 x from h.base.favorite 1 c)]

theorem MixedSteepDebt.padded_bank_y_heads
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w p r a b : Good}
    (h : MixedSteepDebt v x y E F t u w p r a b) (hno : ¬ HasCompleteEFX v)
    (j : Agent) (hj : j = 2 ∨ j = 3) :
    HeadBound v j (insert t (mixedBank a r)) (v j y) := by
  have htP : t ∉ mixedBank a r := by
    simp only [mixedBank,Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨fun he => h.base.not_left h.base.top_mem (he.symm ▸ h.left_mem),
      fun he => h.base.not_right h.base.top_mem (he.symm ▸ h.core_mem)⟩
  apply head_insert_pair_le j h.bank_card t htP _ (h.y_bank_cap hno j hj).le
  intro c hc
  have hcL := h.bank_paid.1 hc
  have htc : t ≠ c := fun he => htP (he.symm ▸ hc)
  have hpair : ({t,c} : Finset Good) ⊆ pureGoods x y :=
    Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp h.base.top_mem).1,
      Finset.singleton_subset_iff.mpr hcL⟩
  have hh := staffed_opposite_exterior_pair_cap h.base.nonnegative h.base.distinct
    h.base.favorite hno h.base.pareto.1 h.base.pareto.2.1 h.base.pareto.2.2.1 j hj
    hpair (by simp [Finset.card_insert_of_notMem,htc]) (by simp) h.base.top_mem
  simpa [value,htc] using hh.le

theorem MixedSteepDebt.triple_pair_heads
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w p r a b : Good}
    (h : MixedSteepDebt v x y E F t u w p r a b)
    {l : Good} (hl : l ∈ mixedOuter x y p E F) :
    Buys v 0 (mixedAnchor x b) ((mixedOuter x y p E F).erase l) := by
  intro c hc
  apply h.anchor_pair_caps ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
  rw [Finset.card_erase_of_mem hc,Finset.card_erase_of_mem hl,h.outer_card]

/-- The first mixed-debt switch sells one of the two padded offers or
the physical anchor pair. Every sale leaves two proved native receipts. -/
theorem staffed_steep_mixed_anchor_above_bank
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w p r a b : Good}
    (h : MixedSteepDebt v x y E F t u w p r a b)
    (hPL : value v 1 (mixedBank a r) ≤ value v 1 (mixedAnchor x b)) :
    HasCompleteEFX v := by
  by_contra hno
  let T := (steepQuartet F u w).erase r
  let V := insert t (mixedBank a r)
  let L := mixedAnchor x b
  have hT0 : v 0 x ≤ value v 0 T := h.base.pareto.1.2.2.trans h.cut.debt.le
  have hV1 : v 1 x ≤ value v 1 V := h.bank_paid.2.2.trans
    (value_subset_monotone h.base.nonnegative 1 (Finset.subset_insert _ _))
  have h0TL : Buys v 0 T L := buys_pair_from_native_floor h.base.nonnegative 0 x
    (h.base.favorite 0) h.anchor_card.le hT0
  have h0TV : Buys v 0 T V := fun c hc => (h.padded_bank_heads_zero c hc).trans h.cut.debt.le
  have h0LV : Buys v 0 L V := fun c hc => (h.padded_bank_heads_zero c hc).trans h.anchor_above_left
  have h0LT : Buys v 0 L T := by
    have hh := h.triple_pair_heads (Finset.mem_insert_of_mem h.base.top_mem)
    simpa only [h.outer_erase_top] using hh
  have h1VL : Buys v 1 V L := buys_pair_from_native_floor h.base.nonnegative 1 x
    (h.base.favorite 1) h.anchor_card.le hV1
  have h1LV : Buys v 1 L V := fun c hc => (h.padded_bank_heads_one c hc).trans hPL
  have h1PT : value v 1 T ≤ value v 1 (mixedBank a r) := by
    have hh := h.outer_heads t (Finset.mem_insert_of_mem h.base.top_mem)
    simpa only [h.outer_erase_top] using hh
  have h1LT : Buys v 1 L T := buys_of_whole_le h.base.nonnegative 1 (h1PT.trans hPL)
  have h1VT : Buys v 1 V T := buys_of_whole_le h.base.nonnegative 1
    (h1PT.trans (value_subset_monotone h.base.nonnegative 1 (Finset.subset_insert _ _)))
  apply hno
  apply three_packet_market h.base.nonnegative T V L y h.padded_stock
  · exact Or.inr ⟨h0LV,h0LT,h1VL,h1VT⟩
  · exact Or.inl ⟨h0TL,h0TV,h1LT,h1LV⟩
  · exact Or.inl ⟨h0TV,h0TL,h1VT,h1VL⟩
  · exact h.cut.y_right_heads h.base hno 3 (Or.inr rfl)
  · exact h.padded_bank_y_heads hno 3 (Or.inr rfl)
  · exact small_bundle_head_le_favorite v h.base.nonnegative 3 y (h.base.favorite 3) L h.anchor_card.le

theorem MixedSteepDebt.outer_not_anchor
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w p r a b : Good}
    (h : MixedSteepDebt v x y E F t u w p r a b) {l : Good}
    (hl : l ∈ mixedOuter x y p E F) : l ∉ mixedAnchor x b := by
  have hlx : l ≠ x := (mem_pureGoods.mp (h.outer_pure hl)).1
  have hlb : l ≠ b := fun he => Finset.disjoint_left.mp h.outer_disjoint_left hl (he.symm ▸ h.spare_mem)
  simp [mixedAnchor,hlx,hlb]

theorem MixedSteepDebt.anchor_pad_heads
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w p r a b : Good}
    (h : MixedSteepDebt v x y E F t u w p r a b) {l : Good}
    (hl : l ∈ mixedOuter x y p E F) (i : Agent) (hi : Favorite v i x) (q : ℝ)
    (hL : value v i (mixedAnchor x b) ≤ q) (hlx : v i x + v i l ≤ q) :
    HeadBound v i (insert l (mixedAnchor x b)) q := by
  apply head_insert_pair_le i h.anchor_card l (h.outer_not_anchor hl) q hL
  intro c hc
  linarith [hi c]

theorem MixedSteepDebt.anchor_pad_y_heads
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w p r a b : Good}
    (h : MixedSteepDebt v x y E F t u w p r a b) (hno : ¬ HasCompleteEFX v)
    {l : Good} (hl : l ∈ mixedOuter x y p E F) (j : Agent) (hj : j = 2 ∨ j = 3)
    (hlx : v j x + v j l ≤ v j y) (hlb : v j b + v j l ≤ v j y) :
    HeadBound v j (insert l (mixedAnchor x b)) (v j y) := by
  apply head_insert_pair_le j h.anchor_card l (h.outer_not_anchor hl) _
    (by simpa only [h.anchor_value] using (h.y_anchor_spare hno j hj).le)
  intro c hc
  rcases Finset.mem_insert.mp hc with he | he
  · subst c
    linarith
  · have he := Finset.mem_singleton.mp he
    subst c
    linarith

theorem MixedSteepDebt.anchor_outside_y_heads
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w p r a b : Good}
    (h : MixedSteepDebt v x y E F t u w p r a b) (hno : ¬ HasCompleteEFX v)
    {l : Good} (hl : l ∈ bankExterior x y E F) (j : Agent) (hj : j = 2 ∨ j = 3) :
    HeadBound v j (insert l (mixedAnchor x b)) (v j y) := by
  have hbl : b ≠ l := fun he => h.base.not_left hl (he ▸ h.spare_mem)
  apply h.anchor_pad_y_heads hno (Finset.mem_insert_of_mem hl) j hj
  · exact (staffed_opposite_foreign_pad_cap h.base.nonnegative h.base.distinct h.base.favorite
      hno h.base.pareto.1 h.base.pareto.2.1 h.base.pareto.2.2.1 j hj hl).le
  · have hpair : ({b,l} : Finset Good) ⊆ pureGoods x y :=
      Finset.insert_subset_iff.mpr ⟨h.base.pareto.1.1 h.spare_mem,
        Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hl).1⟩
    have hh := staffed_opposite_exterior_pair_cap h.base.nonnegative h.base.distinct
      h.base.favorite hno h.base.pareto.1 h.base.pareto.2.1 h.base.pareto.2.2.1 j hj
      hpair (by simp [Finset.card_insert_of_notMem,hbl]) (by simp) hl
    simpa [value,hbl] using hh.le

/-- The recut market records both possible native-floor comparisons
and every literal head of the padded physical anchor. -/
theorem staffed_steep_mixed_recut_market
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w p r a b l : Good}
    (h : MixedSteepDebt v x y E F t u w p r a b)
    (hl : l ∈ mixedOuter x y p E F) (hlb : v 0 l ≤ v 0 b)
    (hLU : value v 0 (mixedAnchor x b) ≤ value v 0 ((mixedOuter x y p E F).erase l))
    (hLP : value v 1 (mixedAnchor x b) ≤ value v 1 (mixedBank a r))
    (hlP : v 1 x + v 1 l ≤ value v 1 (mixedBank a r))
    (hD : HeadBound v 3 (insert l (mixedAnchor x b)) (v 3 y)) : HasCompleteEFX v := by
  by_contra hno
  let U := (mixedOuter x y p E F).erase l
  let P := mixedBank a r
  let M := insert l (mixedAnchor x b)
  have hMfloor (i : Agent) : v i x ≤ value v i M := (h.anchor_floor i).trans
    (value_subset_monotone h.base.nonnegative i (Finset.subset_insert _ _))
  have hUfloor : v 0 x ≤ value v 0 U := (h.anchor_floor 0).trans hLU
  have h0UM : Buys v 0 U M := by
    intro c hc
    have hhead := h.anchor_pad_heads hl 0 (h.base.favorite 0)
      (value v 0 (mixedAnchor x b)) le_rfl (by rw [h.anchor_value]; linarith)
    exact (hhead c hc).trans hLU
  have h0MU : Buys v 0 M U := buys_mono_receipt (h.triple_pair_heads hl)
    (value_subset_monotone h.base.nonnegative 0 (Finset.subset_insert _ _))
  have h1PU : Buys v 1 P U := buys_of_whole_le h.base.nonnegative 1 (h.outer_heads l hl)
  have hDU : HeadBound v 3 U (v 3 y) := by
    intro c hc
    apply h.outer_y_pair_caps hno 3 (Or.inr rfl) (U.erase c)
      ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
    rw [Finset.card_erase_of_mem hc,Finset.card_erase_of_mem hl,h.outer_card]
  apply hno
  exact right_pair_market h.base.nonnegative U P M y (h.recut_stock hl)
    h0UM (buys_pair_from_native_floor h.base.nonnegative 0 x (h.base.favorite 0) h.bank_card.le hUfloor)
    h0MU (buys_pair_from_native_floor h.base.nonnegative 0 x (h.base.favorite 0) h.bank_card.le (hMfloor 0))
    h1PU (h.anchor_pad_heads hl 1 (h.base.favorite 1) _ hLP hlP)
    (buys_pair_from_native_floor h.base.nonnegative 1 x (h.base.favorite 1) h.bank_card.le (hMfloor 1))
    hDU (small_bundle_head_le_favorite v h.base.nonnegative 3 y (h.base.favorite 3) P h.bank_card.le) hD

theorem staffed_steep_mixed_triple_above_anchor
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w p r a b : Good}
    (h : MixedSteepDebt v x y E F t u w p r a b)
    (hLP : value v 1 (mixedAnchor x b) ≤ value v 1 (mixedBank a r))
    (hLT : value v 0 (mixedAnchor x b) ≤ value v 0 ((steepQuartet F u w).erase r)) :
    HasCompleteEFX v := by
  by_contra hno
  apply hno
  apply staffed_steep_mixed_recut_market h (Finset.mem_insert_of_mem h.base.top_mem)
    (h.rank_spare t h.base.top_mem)
  · simpa only [h.outer_erase_top] using hLT
  · exact hLP
  · simpa only [h.base.pair_value] using h.debt.le
  · exact h.anchor_outside_y_heads hno h.base.top_mem 3 (Or.inr rfl)

theorem MixedSteepDebt.outer_erase_mate
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w p r a b : Good}
    (h : MixedSteepDebt v x y E F t u w p r a b) :
    (mixedOuter x y p E F).erase p = bankExterior x y E F := by
  have hpO : p ∉ bankExterior x y E F := fun hh => h.base.not_right hh h.mate_mem
  simp [mixedOuter,hpO]

theorem MixedSteepDebt.paid_outside_pair
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w p r a b : Good}
    (h : MixedSteepDebt v x y E F t u w p r a b)
    (hLO : value v 0 (mixedAnchor x b) ≤ value v 0 (bankExterior x y E F)) :
    NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 0 ({u,w} : Finset Good) := by
  have hOval : value v 0 (bankExterior x y E F) = v 0 t + v 0 u + v 0 w := by
    rw [h.base.outside_eq]
    simp [value,h.base.top_left,h.base.top_right,h.base.left_right]
    ring
  refine ⟨Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp h.base.left_mem).1,
    Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp h.base.right_mem).1⟩,
    by simp [Finset.card_insert_of_notMem,h.base.left_right],?_⟩
  change v 0 x ≤ value v 0 ({u,w} : Finset Good)
  rw [h.anchor_value,hOval] at hLO
  simp only [value,Finset.sum_pair h.base.left_right]
  linarith [h.rank_spare t h.base.top_mem]

theorem MixedSteepDebt.outside_pair_disjoint_bank
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w p r a b : Good}
    (h : MixedSteepDebt v x y E F t u w p r a b) :
    Disjoint ({u,w} : Finset Good) (mixedBank a r) := by
  apply Finset.disjoint_left.mpr
  intro c hc hcP
  have hcO : c ∈ bankExterior x y E F := by
    rcases Finset.mem_insert.mp hc with he | he
    · exact he.symm ▸ h.base.left_mem
    · exact (Finset.mem_singleton.mp he).symm ▸ h.base.right_mem
  rcases Finset.mem_insert.mp hcP with he | he
  · exact h.base.not_left hcO (he.symm ▸ h.left_mem)
  · exact h.base.not_right hcO ((Finset.mem_singleton.mp he).symm ▸ h.core_mem)

theorem MixedSteepDebt.mate_new_outside
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w p r a b : Good}
    (h : MixedSteepDebt v x y E F t u w p r a b) :
    p ∈ bankExterior x y ({u,w} : Finset Good) (mixedBank a r) := by
  have hpu : p ≠ u := fun he => h.base.not_right h.base.left_mem (he ▸ h.mate_mem)
  have hpw : p ≠ w := fun he => h.base.not_right h.base.right_mem (he ▸ h.mate_mem)
  apply Finset.mem_sdiff.mpr
  refine ⟨h.base.pareto.2.1.1 h.mate_mem,?_⟩
  simp [mixedBank,hpu,hpw,h.right_distinct,(h.cross h.left_mem h.mate_mem).symm]

theorem MixedSteepDebt.anchor_mate_y_heads
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w p r a b : Good}
    (h : MixedSteepDebt v x y E F t u w p r a b) (hno : ¬ HasCompleteEFX v)
    (hLO : value v 0 (mixedAnchor x b) ≤ value v 0 (bankExterior x y E F))
    (j : Agent) (hj : j = 2 ∨ j = 3) :
    HeadBound v j (insert p (mixedAnchor x b)) (v j y) := by
  apply h.anchor_pad_y_heads hno (by simp [mixedOuter]) j hj
  · exact (staffed_opposite_foreign_pad_cap h.base.nonnegative h.base.distinct
      h.base.favorite hno (h.paid_outside_pair hLO) h.bank_paid h.outside_pair_disjoint_bank
      j hj h.mate_new_outside).le
  · have hbp := h.cross h.spare_mem h.mate_mem
    have hpair : ({b,p} : Finset Good) ⊆ pureGoods x y :=
      Finset.insert_subset_iff.mpr ⟨h.base.pareto.1.1 h.spare_mem,
        Finset.singleton_subset_iff.mpr (h.base.pareto.2.1.1 h.mate_mem)⟩
    have hh := staffed_opposite_exterior_pair_cap h.base.nonnegative h.base.distinct
      h.base.favorite hno (h.paid_outside_pair hLO) h.bank_paid h.outside_pair_disjoint_bank
      j hj hpair (by simp [Finset.card_insert_of_notMem,hbp]) (by simp) h.mate_new_outside
    simpa [value,hbp] using hh.le

/-- If the recut's mate-containing anchor has a newly failed B head,
the three exterior goods and the old E+r scalar offer are sold against
the physical pair x+p. -/
theorem staffed_steep_mixed_mate_anchor_debt
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w p r a b : Good}
    (h : MixedSteepDebt v x y E F t u w p r a b)
    (hLO : value v 0 (mixedAnchor x b) ≤ value v 0 (bankExterior x y E F))
    (hdebt : value v 1 (mixedBank a r) ≤ v 1 x + v 1 p) : HasCompleteEFX v := by
  by_contra hno
  let O := bankExterior x y E F
  let S := insert r E
  let N : Finset Good := {x,p}
  have hpx : p ≠ x := (mem_pureGoods.mp (h.base.pareto.2.1.1 h.mate_mem)).1
  have hbp : b ≠ p := h.cross h.spare_mem h.mate_mem
  have hbx : b ≠ x := (mem_pureGoods.mp (h.base.pareto.1.1 h.spare_mem)).1
  have hNc : N.card = 2 := by simp [N,Finset.card_insert_of_notMem,hpx.symm]
  have hNv (i : Agent) : value v i N = v i x + v i p := by simp [N,value,hpx.symm]
  have hSstock : Complete (![O,S,N,{y}] : Agent → Finset Good) := by
    have hm := complete_move_middle_atom (h.recut_stock (l := p) (by simp [mixedOuter]))
      (g := b) (by simp [mixedAnchor])
    have hS : insert b (mixedBank a r) = S := by
      change insert b (mixedBank a r) = insert r E
      rw [h.left_eq]
      ext c
      simp only [mixedBank,Finset.mem_insert,Finset.mem_singleton]
      aesop
    have hN : (insert p (mixedAnchor x b)).erase b = N := by
      ext c
      simp only [mixedAnchor,N,Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
      aesop
    simpa only [h.outer_erase_mate,hS,hN] using hm
  have hOfloor : v 0 x ≤ value v 0 O := (h.anchor_floor 0).trans hLO
  have hSfloor0 : v 0 x ≤ value v 0 S := h.base.pareto.1.2.2.trans
    (value_subset_monotone h.base.nonnegative 0 (Finset.subset_insert _ _))
  have hPsubS : mixedBank a r ⊆ S := by
    apply Finset.insert_subset_iff.mpr
    exact ⟨Finset.mem_insert_of_mem h.left_mem,Finset.singleton_subset_iff.mpr (by simp [S])⟩
  have hSfloor1 : v 1 x ≤ value v 1 S := h.bank_paid.2.2.trans
    (value_subset_monotone h.base.nonnegative 1 hPsubS)
  have h0OS : Buys v 0 O S := by
    have hrb : v 0 r ≤ v 0 b := (h.cut.minimum u (by simp [steepQuartet])).trans
      (h.rank_spare u h.base.left_mem)
    have hhead : HeadBound v 0 S (value v 0 (mixedAnchor x b)) := by
      apply head_insert_pair_le 0 h.base.pareto.1.2.1 r (h.cut.not_left h.base) _ h.anchor_above_left
      intro c hc
      rw [h.anchor_value]
      linarith [(show v 0 c ≤ v 0 x from h.base.favorite 0 c)]
    exact fun c hc => (hhead c hc).trans hLO
  have h0SO : Buys v 0 S O := by
    intro c hc
    have hOc : O.card = 3 := staffed_exterior_card h.base.distinct h.base.pareto.1.1
      h.base.pareto.2.1.1 h.base.pareto.1.2.1 h.base.pareto.2.1.2.1 h.base.pareto.2.2.1
    have hEc : value v 0 (O.erase c) ≤ value v 0 E := by
      apply pair_cap_of_bank_and_pad_margins h.base.nonnegative 0 x (h.base.favorite 0)
        (E := E) (value v 0 E) le_rfl ?_ (Finset.erase_subset _ _) ?_
      · intro d hd hdE
        exact h.base.high d hd
      · rw [Finset.card_erase_of_mem hc,hOc]
    exact hEc.trans (value_subset_monotone h.base.nonnegative 0 (Finset.subset_insert _ _))
  have h1PO : value v 1 O ≤ value v 1 (mixedBank a r) := by
    have hh := h.outer_heads p (by simp [mixedOuter])
    simpa only [h.outer_erase_mate] using hh
  have h1NO : Buys v 1 N O := buys_of_whole_le h.base.nonnegative 1
    (by rw [hNv]; exact h1PO.trans hdebt)
  have h1NS : Buys v 1 N S := fun c hc => by
    rw [hNv]
    exact (h.maximal c hc).trans hdebt
  have hDO : HeadBound v 3 O (v 3 y) := by
    intro c hc
    apply h.outer_y_pair_caps hno 3 (Or.inr rfl) (O.erase c)
      ((Finset.erase_subset _ _).trans (Finset.subset_insert _ _))
    have hOc := staffed_exterior_card h.base.distinct h.base.pareto.1.1 h.base.pareto.2.1.1
      h.base.pareto.1.2.1 h.base.pareto.2.1.2.1 h.base.pareto.2.2.1
    rw [Finset.card_erase_of_mem hc,hOc]
  apply hno
  exact scalar_pair_market_from_receipt_guards h.base.nonnegative x y
    (h.base.favorite 0) (h.base.favorite 1) (h.base.favorite 3)
    O S N hSstock hNc.le hOfloor hSfloor0 ⟨h0SO,h0OS⟩
    (hSfloor1.trans (le_max_right _ _)) h1NO h1NS hDO
    (h.cut.y_left_heads h.base hno 3 (Or.inr rfl))

/-- Complete Section 9's maximal mixed-head debt. The second cheapest
physical recut either satisfies the right-bank market or spends the
failed mate-anchor head in the final scalar switch. -/
theorem complete_staffed_steep_mixed_debt
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w p r a b : Good}
    (h : MixedSteepDebt v x y E F t u w p r a b) : HasCompleteEFX v := by
  classical
  by_contra hno
  by_cases hLP : value v 1 (mixedAnchor x b) ≤ value v 1 (mixedBank a r)
  · let Q := mixedOuter x y p E F
    let L := mixedAnchor x b
    let P := mixedBank a r
    by_cases hguard : Buys v 0 L Q
    · have hTsub : (steepQuartet F u w).erase r ⊆ Q := by
        rw [← h.outer_erase_top]
        exact Finset.erase_subset _ _
      have hQ0 : v 0 x ≤ value v 0 Q := h.base.pareto.1.2.2.trans
        (h.cut.debt.le.trans (value_subset_monotone h.base.nonnegative 0 hTsub))
      exact hno (staffed_guarded_quartet_market h.base.nonnegative x y h.base.favorite
        L Q P (complete_swap_middle h.stock) h.anchor_card.le h.bank_card.le h.outer_card
        (h.anchor_floor 0) (h.anchor_floor 1) hQ0 h.bank_paid.2.2 hguard h.outer_heads
        (fun j hj T hT hTc => h.outer_y_pair_caps hno j hj T hT hTc))
    obtain ⟨l,hl,hmin⟩ := Finset.exists_min_image Q (v 0)
      (Finset.card_pos.mp (by rw [h.outer_card]; decide))
    have hLU : value v 0 L < value v 0 (Q.erase l) := by
      by_contra! hcap
      apply hguard
      intro c hc
      have hlv := value_erase v 0 l Q hl
      have hcv := value_erase v 0 c Q hc
      linarith [hmin c hc]
    have hlb : v 0 l ≤ v 0 b := (hmin t (Finset.mem_insert_of_mem h.base.top_mem)).trans
      (h.rank_spare t h.base.top_mem)
    by_cases hforeign : v 1 x + v 1 l ≤ value v 1 P
    · have hD : HeadBound v 3 (insert l L) (v 3 y) := by
        by_cases hlp : l = p
        · subst l
          have hLO : value v 0 L ≤ value v 0 (bankExterior x y E F) := by
            simpa only [Q,h.outer_erase_mate] using hLU.le
          exact h.anchor_mate_y_heads hno hLO 3 (Or.inr rfl)
        · have hlO : l ∈ bankExterior x y E F := (Finset.mem_insert.mp hl).resolve_left hlp
          exact h.anchor_outside_y_heads hno hlO 3 (Or.inr rfl)
      exact hno (staffed_steep_mixed_recut_market h hl hlb hLU.le hLP hforeign hD)
    · have hlp : l = p := by
        by_contra hlp
        have hlO : l ∈ bankExterior x y E F := (Finset.mem_insert.mp hl).resolve_left hlp
        have hd := h.debt
        rw [h.base.pair_value] at hd
        exact hforeign (by linarith [h.base.top l hlO])
      subst l
      have hLO : value v 0 L ≤ value v 0 (bankExterior x y E F) := by
        simpa only [Q,h.outer_erase_mate] using hLU.le
      exact hno (staffed_steep_mixed_mate_anchor_debt h hLO (lt_of_not_ge hforeign).le)
  · exact hno (staffed_steep_mixed_anchor_above_bank h (lt_of_not_ge hLP).le)

end Pro22TwoClans
