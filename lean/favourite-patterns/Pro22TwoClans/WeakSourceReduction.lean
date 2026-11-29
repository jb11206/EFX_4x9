import Pro22TwoClans.DoubleSingleContext

/-!
# Actual source reduction for all weak-C double/single quotes

The two nonsource arcs are derived from exclusive old reachability.
The source-root hard D case is excluded by a pooled physical turnover.
Together with the completed opposite-root native repair this closes the
whole weak-C component of this exact two-source occupancy.

                                         
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

/-- Exclusive opposite source paths into the two nonsources must be
actual direct arcs in this four-row graph. -/
theorem exclusive_two_source_arcs
    (E : Agent → Agent → Prop)
    (hS : ∀ i, ¬ E i 0) (hT : ∀ i, ¬ E i 1)
    (h22 : ¬ E 2 2) (h33 : ¬ E 3 3)
    (hS2 : Relation.ReflTransGen E 0 2)
    (hT3 : Relation.ReflTransGen E 1 3)
    (hS3 : ¬ Relation.ReflTransGen E 0 3)
    (hT2 : ¬ Relation.ReflTransGen E 1 2) : E 0 2 ∧ E 1 3 := by
  have h02 : E 0 2 := by
    rcases two_source_reach_two E hS hT h33 hS2 with he | ⟨he,_⟩
    · exact he
    · exact False.elim (hS3 (Relation.ReflTransGen.single he))
  let e : Equiv.Perm Agent := Equiv.swap 0 1
  let E' : Agent → Agent → Prop := fun i j => E (e i) (e j)
  have hS' (i : Agent) : ¬ E' i 0 := by simpa [E',e,Equiv.swap_apply_def] using hT (e i)
  have hT' (i : Agent) : ¬ E' i 1 := by simpa [E',e,Equiv.swap_apply_def] using hS (e i)
  have h22' : ¬ E' 2 2 := by simpa [E',e,Equiv.swap_apply_def] using h22
  have hr' : Relation.ReflTransGen E' 0 3 := by
    apply (scalar_reach_rename_iff E e 0 3).mpr
    simpa [e,Equiv.swap_apply_def] using hT3
  have h13 : E 1 3 := by
    rcases two_source_reach_three E' hS' hT' h22' hr' with he | ⟨he,_⟩
    · simpa [E',e,Equiv.swap_apply_def] using he
    · have hh : E 1 2 := by simpa [E',e,Equiv.swap_apply_def] using he
      exact False.elim (hT2 (Relation.ReflTransGen.single hh))
  exact ⟨h02,h13⟩

variable {w : Valuation} {priority : Equiv.Perm Agent}
  {C D F G x y t p q : Good} {X : Agent → Finset Good}

theorem DoubleSingleConfig.complete_weak_C_at_2_3
    (h : DoubleSingleConfig w priority C D F G x y t p q X)
    (hweak : ∀ i, w i C + w i q ≤ value w i (X i))
    (hD : value w 2 (X 2) < w 2 D + w 2 q)
    (hW : value w 3 (X 3) < w 3 C + w 3 x + w 3 q) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore {C,D,F,G} Y := by
  have harcs := exclusive_two_source_arcs (StrictWholeEnvy w X) h.sourceS h.sourceT
    (lt_irrefl _) (lt_irrefl _)
    (h.S_reaches_D_quote 2 hD) (h.T_reaches_mixed hweak 3 hW)
    (h.no_S_reaches_mixed hweak 3 hW) (h.no_T_reaches_D_quote 2 hD)
  apply complete_scalar_weak_C_opposite_nonsources
  exact {
    nonnegative := h.nonnegative
    inventory := h.inventory
    maximum := h.maximum
    source0 := by simp [h.shape]
    source1 := by simp [h.shape]
    ends := Or.inl ⟨by simp [h.shape],by simp [h.shape]⟩
    premium := h.premium
    sourceS := h.sourceS
    sourceT := h.sourceT
    weakC := hweak
    hardA := hD
    mixedB := hW
    arrowS := harcs.1
    arrowT := harcs.2
    free := h.free }

theorem DoubleSingleConfig.complete_weak_C_at_3_2
    (h : DoubleSingleConfig w priority C D F G x y t p q X)
    (hweak : ∀ i, w i C + w i q ≤ value w i (X i))
    (hD : value w 3 (X 3) < w 3 D + w 3 q)
    (hW : value w 2 (X 2) < w 2 C + w 2 x + w 2 q) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore {C,D,F,G} Y := by
  let e : Equiv.Perm Agent := Equiv.swap 2 3
  let w' : Valuation := fun i g => w (e i) g
  let X' : Agent → Finset Good := fun i => X (e i)
  let E := StrictWholeEnvy w X
  let E' : Agent → Agent → Prop := fun i j => E (e i) (e j)
  have hS' (i : Agent) : ¬ E' i 0 := by simpa [E',E,e,Equiv.swap_apply_def] using h.sourceS (e i)
  have hT' (i : Agent) : ¬ E' i 1 := by simpa [E',E,e,Equiv.swap_apply_def] using h.sourceT (e i)
  have h22 : ¬ E' 2 2 := by simp [E',E,StrictWholeEnvy]
  have h33 : ¬ E' 3 3 := by simp [E',E,StrictWholeEnvy]
  have hS2 : Relation.ReflTransGen E' 0 2 := by
    apply (scalar_reach_rename_iff E e 0 2).mpr
    simpa [e,E,Equiv.swap_apply_def] using h.S_reaches_D_quote 3 hD
  have hT3 : Relation.ReflTransGen E' 1 3 := by
    apply (scalar_reach_rename_iff E e 1 3).mpr
    simpa [e,E,Equiv.swap_apply_def] using h.T_reaches_mixed hweak 2 hW
  have hS3 : ¬ Relation.ReflTransGen E' 0 3 := by
    intro hr
    have hh := (scalar_reach_rename_iff E e 0 3).mp hr
    apply h.no_S_reaches_mixed hweak 2 hW
    simpa [e,E,Equiv.swap_apply_def] using hh
  have hT2 : ¬ Relation.ReflTransGen E' 1 2 := by
    intro hr
    have hh := (scalar_reach_rename_iff E e 1 2).mp hr
    apply h.no_T_reaches_D_quote 3 hD
    simpa [e,E,Equiv.swap_apply_def] using hh
  have harcs := exclusive_two_source_arcs E' hS' hT' h22 h33 hS2 hT3 hS3 hT2
  have hc : WeakNonsourceConfig w' (priority.trans e.symm) C D F G x y t p q X' := {
    nonnegative := fun i g => h.nonnegative (e i) g
    inventory := h.inventory
    maximum := h.maximum.reindex e
    source0 := by simp [X',e,h.shape,Equiv.swap_apply_def]
    source1 := by simp [X',e,h.shape,Equiv.swap_apply_def]
    ends := Or.inr ⟨by simp [X',e,h.shape,Equiv.swap_apply_def],by simp [X',e,h.shape,Equiv.swap_apply_def]⟩
    premium := fun i c hc l hl => h.premium (e i) c hc l hl
    sourceS := by
      intro i
      simpa [w',X',e,StrictWholeEnvy,value,Equiv.swap_apply_def] using h.sourceS (e i)
    sourceT := by
      intro i
      simpa [w',X',e,StrictWholeEnvy,value,Equiv.swap_apply_def] using h.sourceT (e i)
    weakC := fun i => hweak (e i)
    hardA := by simpa [w',X',e,value,Equiv.swap_apply_def] using hD
    mixedB := by simpa [w',X',e,value,Equiv.swap_apply_def] using hW
    arrowS := harcs.1
    arrowT := harcs.2
    free := fun i => h.free (e i) }
  apply unpermute_complete_scalar e
  exact complete_scalar_weak_C_opposite_nonsources hc

/-- All weak-C mixed witnesses reduce to the already separate T-root
case or to an actual complete scalar allocation. -/
theorem DoubleSingleConfig.weak_C_source_reduction
    (h : DoubleSingleConfig w priority C D F G x y t p q X)
    (hweak : ∀ i, w i C + w i q ≤ value w i (X i))
    (hD : ∃ i, value w i (X i) < w i D + w i q)
    (hW : ∃ i, value w i (X i) < w i C + w i x + w i q) :
    (value w 1 (X 1) < w 1 C + w 1 x + w 1 q) ∨
      ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore {C,D,F,G} Y := by
  obtain ⟨b,hb⟩ := hW
  fin_cases b
  · exact False.elim (h.no_S_reaches_mixed hweak 0 hb Relation.ReflTransGen.refl)
  · exact Or.inl hb
  · right
    obtain ⟨a,ha⟩ := hD
    fin_cases a
    · exact False.elim ((not_lt_of_ge (h.root_D_paid hweak 2 hb)) ha)
    · exact False.elim (h.no_T_reaches_D_quote 1 ha Relation.ReflTransGen.refl)
    · exact False.elim (h.no_T_reaches_D_quote 2 ha (h.T_reaches_mixed hweak 2 hb))
    · exact h.complete_weak_C_at_3_2 hweak ha hb
  · right
    obtain ⟨a,ha⟩ := hD
    fin_cases a
    · exact False.elim ((not_lt_of_ge (h.root_D_paid hweak 3 hb)) ha)
    · exact False.elim (h.no_T_reaches_D_quote 1 ha Relation.ReflTransGen.refl)
    · exact h.complete_weak_C_at_2_3 hweak ha hb
    · exact False.elim (h.no_T_reaches_D_quote 3 ha (h.T_reaches_mixed hweak 3 hb))

/-- Complete weak-C repair for the double-source/single-source exact
occupancy, including the opposite source itself and both nonsources. -/
theorem complete_scalar_weak_C_double_single
    (v : Valuation) (hn : Nonnegative v) (native : Agent → Good)
    (a b : Good) (hab : a ≠ b)
    (hchoice : ∀ i, native i = a ∨ native i = b)
    (hcardA : ((Finset.univ : Finset Agent).filter (fun i => native i = a)).card = 2)
    (hcardB : ((Finset.univ : Finset Agent).filter (fun i => native i = b)).card = 2)
    (hstrict : ∀ i g, g ≠ native i → v i g < v i (native i))
    (hinter : ∀ U ∈ paidSupport v native (pureGoods a b),
      ∀ V ∈ paidSupport v native (pureGoods a b), ∃ g, g ∈ U ∧ g ∈ V)
    (C D F G x y t p q : Good)
    (hcore : ∀ i, native i ∈ ({C,D,F,G} : Finset Good))
    (z : Agent → ℝ) (hz : ∀ i, 0 ≤ z i)
    (priority : Equiv.Perm Agent) (X : Agent → Finset Good)
    (h : DoubleSingleConfig (coreShift v {C,D,F,G} z) priority C D F G x y t p q X)
    (hweak : ∀ i, coreShift v {C,D,F,G} z i C + coreShift v {C,D,F,G} z i q ≤
      value (coreShift v {C,D,F,G} z) i (X i))
    (hD : ∃ i, value (coreShift v {C,D,F,G} z) i (X i) <
      coreShift v {C,D,F,G} z i D + coreShift v {C,D,F,G} z i q)
    (hW : ∃ i, value (coreShift v {C,D,F,G} z) i (X i) <
      coreShift v {C,D,F,G} z i C + coreShift v {C,D,F,G} z i x +
        coreShift v {C,D,F,G} z i q) :
    ∃ Y, Complete Y ∧ LiteralEFX (coreShift v {C,D,F,G} z) Y ∧ oneCore {C,D,F,G} Y := by
  rcases h.weak_C_source_reduction hweak hD hW with hroot | hdone
  · have hlo : ∀ l ∈ ({x,y,t,p,q} : Finset Good), l ∉ ({C,D,F,G} : Finset Good) := by
      intro l hl
      simp only [Finset.mem_insert,Finset.mem_singleton] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl
      · exact h.inventory.low 0
      · exact h.inventory.low 1
      · exact h.inventory.low 2
      · exact h.inventory.low 3
      · exact h.inventory.low 4
    exact complete_scalar_weak_C_opposite_root v hn native a b hab hchoice hcardA hcardB
      hstrict hinter C D F G x y t p q (h.inventory.low_ne 0 1 (by decide)) hcore hlo z hz X
      h.shape (fun i => value (coreShift v {C,D,F,G} z) i (X i)) h.bounded h.free
      h.sourceS h.sourceT h.onlySources h.premium hweak hroot hD
  · exact hdone

end Pro22TwoClans
