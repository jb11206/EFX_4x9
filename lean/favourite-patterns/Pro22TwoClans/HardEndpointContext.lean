import Pro22TwoClans.WeakSourceAppend

/-!
# Simultaneous hard C and D scalar quotes

The old C source is double-padded and the D source is single-padded.
Raw hard quotes are excluded from their own actual source cones by
proved physical reset moves.  This gives the exact price and path data
used by the simultaneous-hard endpoint recuts.

                                         
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

variable {w : Valuation} {priority : Equiv.Perm Agent}
  {C D F G x y t p q : Good} {X : Agent → Finset Good}

theorem DoubleSingleConfig.rawC
    (h : DoubleSingleConfig w priority C D F G x y t p q X) (i : Agent) :
    w i C ≤ value w i (X i) := by
  linarith [h.sourceC i,h.nonnegative i x,h.nonnegative i y]

theorem DoubleSingleConfig.rawD
    (h : DoubleSingleConfig w priority C D F G x y t p q X) (i : Agent) :
    w i D ≤ value w i (X i) := by linarith [h.sourceD i,h.nonnegative i t]

theorem DoubleSingleConfig.rawF
    (h : DoubleSingleConfig w priority C D F G x y t p q X) (i : Agent) :
    w i F ≤ value w i (X i) := by
  have hh := h.maximum.efx i 2 p (by simp [h.shape])
  have hFp : F≠p := h.inventory.base_ne_low 2 3
  simpa [h.shape,value,hFp,hFp.symm] using hh

theorem DoubleSingleConfig.raw_pair_heads
    (h : DoubleSingleConfig w priority C D F G x y t p q X)
    (c : Good) (hc : c = C ∨ c = D ∨ c = F) (k : Fin 5) :
    OldPaidHeads w X ({c,(![x,y,t,p,q] : Fin 5 → Good) k} : Finset Good) := by
  rcases hc with e|e|e
  · subst c
    exact fun i => opposite_pair_heads w i C _ (h.inventory.base_ne_low 0 k) _
      (h.premium i C (by simp) _ (h.inventory.low k)) (h.rawC i)
  · subst c
    exact fun i => opposite_pair_heads w i D _ (h.inventory.base_ne_low 1 k) _
      (h.premium i D (by simp) _ (h.inventory.low k)) (h.rawD i)
  · subst c
    exact fun i => opposite_pair_heads w i F _ (h.inventory.base_ne_low 2 k) _
      (h.premium i F (by simp) _ (h.inventory.low k)) (h.rawF i)

theorem DoubleSingleConfig.no_S_reaches_C_quote
    (h : DoubleSingleConfig w priority C D F G x y t p q X)
    (i : Agent) (hh : value w i (X i) < w i C + w i q) :
    ¬ Relation.ReflTransGen (StrictWholeEnvy w X) 0 i := by
  intro hr
  apply h.bounded.no_reachable_reset 0 i C q {x,y} ∅
    (by simp [h.shape])
    (by
      have hCx : C≠x := h.inventory.base_ne_low 0 0
      have hCy : C≠y := h.inventory.base_ne_low 0 1
      simp [hCx,hCy])
    (h.inventory.base_ne_low 0 4).symm (by simp) h.free (h.inventory.low 4)
    (by simp) (by
      have hxy : x≠y := h.inventory.low_ne 0 1 (by decide)
      simp [hxy]) _ _ hr
  · have hCq : C≠q := h.inventory.base_ne_low 0 4
    have shape : insert C (insert q (∅:Finset Good))={C,q} := by ext g; simp
    rwa [shape,value_physical_pair w i hCq]
  · simpa using h.raw_pair_heads C (Or.inl rfl) 4

theorem DoubleSingleConfig.T_reaches_C_quote
    (h : DoubleSingleConfig w priority C D F G x y t p q X)
    (i : Agent) (hh : value w i (X i) < w i C + w i q) :
    Relation.ReflTransGen (StrictWholeEnvy w X) 1 i := by
  obtain ⟨s,hs,hr⟩ := h.bounded.some_source_reaches i
  rcases h.onlySources s hs with rfl | rfl
  · exact False.elim (h.no_S_reaches_C_quote i hh hr)
  · exact hr

theorem DoubleSingleConfig.C_paid_on_S_cone
    (h : DoubleSingleConfig w priority C D F G x y t p q X)
    (i : Agent) (hr : Relation.ReflTransGen (StrictWholeEnvy w X) 0 i) :
    w i C + w i q ≤ value w i (X i) := by
  by_contra! hh
  exact h.no_S_reaches_C_quote i hh hr

theorem DoubleSingleConfig.D_paid_on_T_cone
    (h : DoubleSingleConfig w priority C D F G x y t p q X)
    (i : Agent) (hr : Relation.ReflTransGen (StrictWholeEnvy w X) 1 i) :
    w i D + w i q ≤ value w i (X i) := by
  by_contra! hh
  exact h.no_T_reaches_D_quote i hh hr

def hardMarkedTarget (swapTargets : Bool) (C D : Good) : Good :=
  if swapTargets then C else D

def hardBareTarget (swapTargets : Bool) (C D : Good) : Good :=
  if swapTargets then D else C

/-- Only the two actual strict raw quotes are additional data. -/
structure HardNonsourceConfig (w : Valuation) (priority : Equiv.Perm Agent)
    (C D F G x y t p q : Good) (X : Agent → Finset Good) (swapTargets : Bool) : Prop where
  old : DoubleSingleConfig w priority C D F G x y t p q X
  marked : value w 2 (X 2) < w 2 (hardMarkedTarget swapTargets C D) + w 2 q
  bare : value w 3 (X 3) < w 3 (hardBareTarget swapTargets C D) + w 3 q

variable {swapTargets : Bool}

theorem HardNonsourceConfig.arcs
    (h : HardNonsourceConfig w priority C D F G x y t p q X swapTargets) :
    if swapTargets then StrictWholeEnvy w X 1 2 ∧ StrictWholeEnvy w X 0 3
    else StrictWholeEnvy w X 0 2 ∧ StrictWholeEnvy w X 1 3 := by
  cases swapTargets
  · exact exclusive_two_source_arcs (StrictWholeEnvy w X) h.old.sourceS h.old.sourceT
      (lt_irrefl _) (lt_irrefl _) (h.old.S_reaches_D_quote 2 h.marked)
      (h.old.T_reaches_C_quote 3 h.bare) (h.old.no_S_reaches_C_quote 3 h.bare)
      (h.old.no_T_reaches_D_quote 2 h.marked)
  · let e : Equiv.Perm Agent := Equiv.swap 2 3
    let E := StrictWholeEnvy w X
    let E' : Agent → Agent → Prop := fun i j => E (e i) (e j)
    have hS (i : Agent) : ¬ E' i 0 := by simpa [E',E,e,Equiv.swap_apply_def] using h.old.sourceS (e i)
    have hT (i : Agent) : ¬ E' i 1 := by simpa [E',E,e,Equiv.swap_apply_def] using h.old.sourceT (e i)
    have hS2 : Relation.ReflTransGen E' 0 2 := by
      apply (scalar_reach_rename_iff E e 0 2).mpr
      simpa [e,E,hardBareTarget,Equiv.swap_apply_def] using h.old.S_reaches_D_quote 3 h.bare
    have hT3 : Relation.ReflTransGen E' 1 3 := by
      apply (scalar_reach_rename_iff E e 1 3).mpr
      simpa [e,E,hardMarkedTarget,Equiv.swap_apply_def] using h.old.T_reaches_C_quote 2 h.marked
    have hS3 : ¬ Relation.ReflTransGen E' 0 3 := by
      intro hr
      apply h.old.no_S_reaches_C_quote 2 h.marked
      simpa [e,E,Equiv.swap_apply_def] using (scalar_reach_rename_iff E e 0 3).mp hr
    have hT2 : ¬ Relation.ReflTransGen E' 1 2 := by
      intro hr
      apply h.old.no_T_reaches_D_quote 3 h.bare
      simpa [e,E,Equiv.swap_apply_def] using (scalar_reach_rename_iff E e 1 2).mp hr
    have hh := exclusive_two_source_arcs E' hS hT (by simp [E',E,StrictWholeEnvy])
      (by simp [E',E,StrictWholeEnvy]) hS2 hT3 hS3 hT2
    simpa [E',E,e,and_comm,Equiv.swap_apply_def] using hh

theorem HardNonsourceConfig.marked_price_order
    (h : HardNonsourceConfig w priority C D F G x y t p q X swapTargets) :
    w 2 (hardBareTarget swapTargets C D) < w 2 (hardMarkedTarget swapTargets C D) ∧
      w 2 F < w 2 (hardMarkedTarget swapTargets C D) := by
  have hp := h.old.bounded.single_pad_ge_free h.old.premium 2 F p q
    (by simp) (h.old.inventory.low 3) (by simp [h.old.shape]) h.old.free
  have hold : value w 2 (X 2) = w 2 F + w 2 p := by
    have hFp : F≠p := h.old.inventory.base_ne_low 2 3
    simp [h.old.shape,value,hFp]
  have hother : w 2 (hardBareTarget swapTargets C D) + w 2 q ≤ value w 2 (X 2) := by
    cases swapTargets
    · exact h.old.C_paid_on_S_cone 2 (h.old.S_reaches_D_quote 2 h.marked)
    · exact h.old.D_paid_on_T_cone 2 (h.old.T_reaches_C_quote 2 h.marked)
  constructor <;> linarith [h.marked]

theorem HardNonsourceConfig.bare_price_order
    (h : HardNonsourceConfig w priority C D F G x y t p q X swapTargets) :
    w 3 (hardMarkedTarget swapTargets C D) < w 3 (hardBareTarget swapTargets C D) := by
  have hother : w 3 (hardMarkedTarget swapTargets C D) + w 3 q ≤ value w 3 (X 3) := by
    cases swapTargets
    · exact h.old.D_paid_on_T_cone 3 (h.old.T_reaches_C_quote 3 h.bare)
    · exact h.old.C_paid_on_S_cone 3 (h.old.S_reaches_D_quote 3 h.bare)
  linarith [h.bare]

end Pro22TwoClans
