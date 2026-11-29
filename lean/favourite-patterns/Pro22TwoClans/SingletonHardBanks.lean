import Pro22TwoClans.SingletonSourcesContext

/-!
# Indispensable literal source banks for opposite singleton-source debts

Both cross-pad inequalities and the D+x / C+y source prices are forced
by actual physical turnovers.  The marked nonsource packet F+t+p stays
intact, so its old two mixed invoices remain the relevant prices.

                                         
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

variable {w : Valuation} {priority : Equiv.Perm Agent}
  {C D F G x y t p q : Good} {X : Agent → Finset Good}

theorem SingletonHardConfig.arcs
    (h : SingletonHardConfig w priority C D F G x y t p q X) :
    StrictWholeEnvy w X 0 2 ∧ StrictWholeEnvy w X 1 3 :=
  exclusive_two_source_arcs (StrictWholeEnvy w X) h.old.sourceS h.old.sourceT
    (lt_irrefl _) (lt_irrefl _) (h.old.S_reaches_D_quote 2 h.hardD)
    (h.old.T_reaches_C_quote 3 h.hardC) (h.old.no_S_reaches_C_quote 3 h.hardC)
    (h.old.no_T_reaches_D_quote 2 h.hardD)

theorem SingletonHardConfig.marked_Cq_paid
    (h : SingletonHardConfig w priority C D F G x y t p q X) :
    w 2 C + w 2 q ≤ value w 2 (X 2) := by
  by_contra! hh
  exact h.old.no_S_reaches_C_quote 2 hh (Relation.ReflTransGen.single h.arcs.1)

theorem SingletonHardConfig.bare_Dq_paid
    (h : SingletonHardConfig w priority C D F G x y t p q X) :
    w 3 D + w 3 q ≤ value w 3 (X 3) := by
  by_contra! hh
  exact h.old.no_T_reaches_D_quote 3 hh (Relation.ReflTransGen.single h.arcs.2)

theorem SingletonHardConfig.marked_D_gt_C
    (h : SingletonHardConfig w priority C D F G x y t p q X) : w 2 C < w 2 D := by
  linarith [h.hardD,h.marked_Cq_paid]

theorem SingletonHardConfig.bare_C_gt_D
    (h : SingletonHardConfig w priority C D F G x y t p q X) : w 3 D < w 3 C := by
  linarith [h.hardC,h.bare_Dq_paid]

theorem SingletonHardConfig.marked_y_lt_free
    (h : SingletonHardConfig w priority C D F G x y t p q X) : w 2 y < w 2 q := by
  linarith [h.hardD,h.old.sourceD 2]

theorem SingletonHardConfig.bare_x_lt_free
    (h : SingletonHardConfig w priority C D F G x y t p q X) : w 3 x < w 3 q := by
  linarith [h.hardC,h.old.sourceC 3]

theorem SingletonHardConfig.marked_x_lt_free
    (h : SingletonHardConfig w priority C D F G x y t p q X) : w 2 x < w 2 q := by
  classical
  by_contra! hbad
  let Y : Agent → Finset Good := ![{F,t,p},{G},{D,x},{C,q}]
  let e : Agent → Agent := ![2,3,1,0]
  let K : Agent → Finset (Fin 5) := ![{2,3},∅,{0},{4}]
  have hb : Function.Bijective e := by decide
  have hd : ∀ i j, i ≠ j → Disjoint (K i) (K j) := by decide
  have he : Y = scalarLayoutBy (![C,D,F,G] : Agent → Good)
      (![x,y,t,p,q] : Fin 5 → Good) e K := by
    funext i
    fin_cases i <;> simp [Y,scalarLayoutBy,e,K,Equiv.swap_apply_def]
  have hs : PartialCoreState {C,D,F,G} Y := by rw [he]; exact h.old.inventory.layoutBy e hb K hd
  have hl : physicalLoad Y ≤ 8 := by rw [he,h.old.inventory.layoutBy_load e hb K]; decide
  have hDx : D≠x := h.old.inventory.base_ne_low 1 0
  have hCq : C≠q := h.old.inventory.base_ne_low 0 4
  have hgains (i : Agent) : value w i (X i) ≤ value w i (Y i) := by
    fin_cases i
    · simpa [Y,h.old.shape] using h.arcs.1.le
    · simpa [Y,h.old.shape] using h.arcs.2.le
    · have hh : value w 2 (X 2) < w 2 D + w 2 x := by linarith [h.hardD]
      simpa [Y,value,hDx] using hh.le
    · simpa [Y,value,hCq] using h.hardC.le
  have hheads := h.old.unchanged_head_packets Y (by
    intro i
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨0,rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨4,rfl⟩)))
  exact h.old.bounded.no_strict_receipt hs (literalEFX_of_old_paid_packets w X Y hheads hgains)
    hl hgains ⟨3,by simpa [Y,value,hCq] using h.hardC⟩

theorem SingletonHardConfig.bare_y_lt_free
    (h : SingletonHardConfig w priority C D F G x y t p q X) : w 3 y < w 3 q := by
  classical
  by_contra! hbad
  let Y : Agent → Finset Good := ![{F,t,p},{G},{D,q},{C,y}]
  let e : Agent → Agent := ![2,3,1,0]
  let K : Agent → Finset (Fin 5) := ![{2,3},∅,{4},{1}]
  have hb : Function.Bijective e := by decide
  have hd : ∀ i j, i ≠ j → Disjoint (K i) (K j) := by decide
  have he : Y = scalarLayoutBy (![C,D,F,G] : Agent → Good)
      (![x,y,t,p,q] : Fin 5 → Good) e K := by
    funext i
    fin_cases i <;> simp [Y,scalarLayoutBy,e,K,Equiv.swap_apply_def]
  have hs : PartialCoreState {C,D,F,G} Y := by rw [he]; exact h.old.inventory.layoutBy e hb K hd
  have hl : physicalLoad Y ≤ 8 := by rw [he,h.old.inventory.layoutBy_load e hb K]; decide
  have hDq : D≠q := h.old.inventory.base_ne_low 1 4
  have hCy : C≠y := h.old.inventory.base_ne_low 0 1
  have hgains (i : Agent) : value w i (X i) ≤ value w i (Y i) := by
    fin_cases i
    · simpa [Y,h.old.shape] using h.arcs.1.le
    · simpa [Y,h.old.shape] using h.arcs.2.le
    · simpa [Y,value,hDq] using h.hardD.le
    · have hh : value w 3 (X 3) < w 3 C + w 3 y := by linarith [h.hardC]
      simpa [Y,value,hCy] using hh.le
  have hheads := h.old.unchanged_head_packets Y (by
    intro i
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨4,rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨1,rfl⟩)))
  exact h.old.bounded.no_strict_receipt hs (literalEFX_of_old_paid_packets w X Y hheads hgains)
    hl hgains ⟨2,by simpa [Y,value,hDq] using h.hardD⟩

theorem SingletonHardConfig.source_Dx_paid
    (h : SingletonHardConfig w priority C D F G x y t p q X) :
    w 0 D + w 0 x ≤ value w 0 (X 0) := by
  classical
  by_contra! hbad
  let Y : Agent → Finset Good := ![{D,x},{G},{F,t,p},{C,q}]
  let e : Agent → Agent := ![1,3,2,0]
  let K : Agent → Finset (Fin 5) := ![{0},∅,{2,3},{4}]
  have hb : Function.Bijective e := by decide
  have hd : ∀ i j, i ≠ j → Disjoint (K i) (K j) := by decide
  have he : Y = scalarLayoutBy (![C,D,F,G] : Agent → Good)
      (![x,y,t,p,q] : Fin 5 → Good) e K := by
    funext i
    fin_cases i <;> simp [Y,scalarLayoutBy,e,K,Equiv.swap_apply_def]
  have hs : PartialCoreState {C,D,F,G} Y := by rw [he]; exact h.old.inventory.layoutBy e hb K hd
  have hl : physicalLoad Y ≤ 8 := by rw [he,h.old.inventory.layoutBy_load e hb K]; decide
  have hDx : D≠x := h.old.inventory.base_ne_low 1 0
  have hCq : C≠q := h.old.inventory.base_ne_low 0 4
  have hgains (i : Agent) : value w i (X i) ≤ value w i (Y i) := by
    fin_cases i
    · simpa [Y,value,hDx] using hbad.le
    · simpa [Y,h.old.shape] using h.arcs.2.le
    · simp [Y,h.old.shape]
    · simpa [Y,value,hCq] using h.hardC.le
  have hheads := h.old.unchanged_head_packets Y (by
    intro i
    fin_cases i
    · exact Or.inr (Or.inr (Or.inr ⟨0,rfl⟩))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl ⟨4,rfl⟩)))
  exact h.old.bounded.no_strict_receipt hs (literalEFX_of_old_paid_packets w X Y hheads hgains)
    hl hgains ⟨0,by simpa [Y,value,hDx] using hbad⟩

theorem SingletonHardConfig.source_Cy_paid
    (h : SingletonHardConfig w priority C D F G x y t p q X) :
    w 1 C + w 1 y ≤ value w 1 (X 1) := by
  classical
  by_contra! hbad
  let Y : Agent → Finset Good := ![{F,t,p},{C,y},{D,q},{G}]
  let e : Agent → Agent := ![2,0,1,3]
  let K : Agent → Finset (Fin 5) := ![{2,3},{1},{4},∅]
  have hb : Function.Bijective e := by decide
  have hd : ∀ i j, i ≠ j → Disjoint (K i) (K j) := by decide
  have he : Y = scalarLayoutBy (![C,D,F,G] : Agent → Good)
      (![x,y,t,p,q] : Fin 5 → Good) e K := by
    funext i
    fin_cases i <;> simp [Y,scalarLayoutBy,e,K,Equiv.swap_apply_def]
  have hs : PartialCoreState {C,D,F,G} Y := by rw [he]; exact h.old.inventory.layoutBy e hb K hd
  have hl : physicalLoad Y ≤ 8 := by rw [he,h.old.inventory.layoutBy_load e hb K]; decide
  have hCy : C≠y := h.old.inventory.base_ne_low 0 1
  have hDq : D≠q := h.old.inventory.base_ne_low 1 4
  have hgains (i : Agent) : value w i (X i) ≤ value w i (Y i) := by
    fin_cases i
    · simpa [Y,h.old.shape] using h.arcs.1.le
    · simpa [Y,value,hCy] using hbad.le
    · simpa [Y,value,hDq] using h.hardD.le
    · simp [Y,h.old.shape]
  have hheads := h.old.unchanged_head_packets Y (by
    intro i
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl ⟨1,rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨4,rfl⟩))
    · exact Or.inr (Or.inl rfl))
  exact h.old.bounded.no_strict_receipt hs (literalEFX_of_old_paid_packets w X Y hheads hgains)
    hl hgains ⟨1,by simpa [Y,value,hCy] using hbad⟩

theorem SingletonHardConfig.source_Dq_paid
    (h : SingletonHardConfig w priority C D F G x y t p q X) :
    w 0 D + w 0 q ≤ value w 0 (X 0) := by
  linarith [h.source_Dx_paid,h.old.source_x_ge_free]

theorem SingletonHardConfig.T_Dq_paid
    (h : SingletonHardConfig w priority C D F G x y t p q X) :
    w 1 D + w 1 q ≤ value w 1 (X 1) := by
  linarith [h.old.sourceD 1,h.old.source_y_ge_free]

theorem SingletonHardConfig.marked_Cy_paid
    (h : SingletonHardConfig w priority C D F G x y t p q X) :
    w 2 C + w 2 y ≤ value w 2 (X 2) := by
  linarith [h.marked_Cq_paid,h.marked_y_lt_free]

end Pro22TwoClans
