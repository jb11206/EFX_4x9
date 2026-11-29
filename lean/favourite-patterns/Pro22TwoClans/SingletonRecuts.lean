import Pro22TwoClans.SingletonHardBanks

/-!
# Complete three-packet singleton-source recuts

The actual packets C+x+y, F+t+p, D+q, and bare G use all five physical
lows.  Their literal invoices are C+x/C+y, the old marked head H, and
raw D; bare G contributes the empty deletion.

                                         
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

variable {w : Valuation} {priority : Equiv.Perm Agent}
  {C D F G x y t p q : Good} {X : Agent → Finset Good}

theorem SingletonSourcesConfig.C_double_value
    (h : SingletonSourcesConfig w priority C D F G x y t p q X) (i : Agent) :
    value w i ({C,x,y} : Finset Good) = w i C + w i x + w i y := by
  simp [value,(show C≠x from h.inventory.base_ne_low 0 0),(show C≠y from h.inventory.base_ne_low 0 1),
    (show x≠y from h.inventory.low_ne 0 1 (by decide)),add_assoc]

theorem SingletonSourcesConfig.C_double_x
    (h : SingletonSourcesConfig w priority C D F G x y t p q X) (i : Agent) :
    w i C + w i x ≤ value w i ({C,x,y} : Finset Good) := by
  rw [h.C_double_value]
  linarith [h.nonnegative i y]

theorem SingletonSourcesConfig.C_double_y
    (h : SingletonSourcesConfig w priority C D F G x y t p q X) (i : Agent) :
    w i C + w i y ≤ value w i ({C,x,y} : Finset Good) := by
  rw [h.C_double_value]
  linarith [h.nonnegative i x]

theorem SingletonSourcesConfig.C_double_max
    (h : SingletonSourcesConfig w priority C D F G x y t p q X) (i : Agent) :
    w i C + max (w i x) (w i y) ≤ value w i ({C,x,y} : Finset Good) := by
  rcases le_total (w i x) (w i y) with he | he
  · simpa [max_eq_right he] using h.C_double_y i
  · simpa [max_eq_left he] using h.C_double_x i

theorem SingletonSourcesConfig.four_packets_literalEFX
    (h : SingletonSourcesConfig w priority C D F G x y t p q X)
    (Y : Agent → Finset Good)
    (hblocks : ∀ j, Y j = ({C,x,y} : Finset Good) ∨ Y j = {F,t,p} ∨ Y j = {D,q} ∨ Y j = {G})
    (hCx : ∀ i, w i C + w i x ≤ value w i (Y i))
    (hCy : ∀ i, w i C + w i y ≤ value w i (Y i))
    (hH : ∀ i, doubledHead w F t p i ≤ value w i (Y i))
    (hD : ∀ i, w i D ≤ value w i (Y i)) : LiteralEFX w Y := by
  exact opposite_four_packets w h.nonnegative {C,x,y} {F,t,p} D q G
    (h.inventory.base_ne_low 1 4) (fun i => h.premium i D (by simp) q (h.inventory.low 4))
    Y hblocks
    (fun i => opposite_triple_heads w i C x y (h.inventory.base_ne_low 0 0)
      (h.inventory.base_ne_low 0 1) (h.inventory.low_ne 0 1 (by decide)) _
      (h.premium i C (by simp) y (h.inventory.low 1)) (hCx i) (hCy i))
    (fun i => h.marked_heads i _ (hH i)) hD

/-- S takes the intact marked double and J takes the C double. -/
theorem SingletonHardConfig.complete_S_U
    (h : SingletonHardConfig w priority C D F G x y t p q X)
    (hSCy : w 0 C + w 0 y ≤ value w 0 ({F,t,p} : Finset Good))
    (hJH : doubledHead w F t p 3 ≤ value w 3 ({C,x,y} : Finset Good)) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore {C,D,F,G} Y := by
  classical
  let Y : Agent → Finset Good := ![{F,t,p},{G},{D,q},{C,x,y}]
  let e : Agent → Agent := ![2,3,1,0]
  let K : Agent → Finset (Fin 5) := ![{2,3},∅,{4},{0,1}]
  have hb : Function.Bijective e := by decide
  have hd : ∀ i j, i ≠ j → Disjoint (K i) (K j) := by decide
  have hc : (∑ i : Agent, (K i).card) = 5 := by decide
  have he : Y = scalarLayoutBy (![C,D,F,G] : Agent → Good)
      (![x,y,t,p,q] : Fin 5 → Good) e K := by
    funext i
    fin_cases i <;> simp [Y,scalarLayoutBy,e,K,Equiv.swap_apply_def]
  have hComplete : Complete Y := by rw [he]; exact h.old.inventory.layoutBy_complete e hb K hd hc
  have hOne : oneCore {C,D,F,G} Y := by rw [he]; exact (h.old.inventory.layoutBy e hb K hd).cores
  have hDq : D≠q := h.old.inventory.base_ne_low 1 4
  have hgains (i : Agent) (hi : i ≠ 3) : value w i (X i) ≤ value w i (Y i) := by
    fin_cases i
    · simpa [Y,h.old.shape] using h.arcs.1.le
    · simpa [Y,h.old.shape] using h.arcs.2.le
    · simpa [Y,value,hDq] using h.hardD.le
    · exact False.elim (hi rfl)
  have hCx (i : Agent) : w i C + w i x ≤ value w i (Y i) := by
    by_cases hi : i = 3
    · subst i
      exact h.old.C_double_x 3
    · exact (h.old.sourceC i).trans (hgains i hi)
  have hCy (i : Agent) : w i C + w i y ≤ value w i (Y i) := by
    fin_cases i
    · exact hSCy
    · exact h.source_Cy_paid.trans (hgains 1 (by decide))
    · exact h.marked_Cy_paid.trans (hgains 2 (by decide))
    · exact h.old.C_double_y 3
  have hH (i : Agent) : doubledHead w F t p i ≤ value w i (Y i) := by
    by_cases hi : i = 3
    · subst i
      exact hJH
    · exact (h.old.marked_head_paid i).trans (hgains i hi)
  have hD (i : Agent) : w i D ≤ value w i (Y i) := by
    by_cases hi : i = 3
    · subst i
      have hh : w 3 C ≤ value w 3 ({C,x,y} : Finset Good) := by
        linarith [h.old.C_double_x 3,h.old.nonnegative 3 x]
      exact h.bare_C_gt_D.le.trans hh
    · exact (h.old.rawD i).trans (hgains i hi)
  have hblocks (i : Agent) : Y i = ({C,x,y} : Finset Good) ∨ Y i = {F,t,p} ∨ Y i = {D,q} ∨ Y i = {G} := by
    fin_cases i <;> simp [Y]
  exact ⟨Y,hComplete,h.old.four_packets_literalEFX Y hblocks hCx hCy hH hD,hOne⟩

/-- S keeps the C double and J receives the intact marked double. -/
theorem SingletonHardConfig.complete_J_U
    (h : SingletonHardConfig w priority C D F G x y t p q X)
    (hJ : w 3 C + max (w 3 x) (w 3 y) ≤ value w 3 ({F,t,p} : Finset Good)) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore {C,D,F,G} Y := by
  classical
  let Y : Agent → Finset Good := ![{C,x,y},{G},{D,q},{F,t,p}]
  let e : Agent → Agent := ![0,3,1,2]
  let K : Agent → Finset (Fin 5) := ![{0,1},∅,{4},{2,3}]
  have hb : Function.Bijective e := by decide
  have hd : ∀ i j, i ≠ j → Disjoint (K i) (K j) := by decide
  have hc : (∑ i : Agent, (K i).card) = 5 := by decide
  have he : Y = scalarLayoutBy (![C,D,F,G] : Agent → Good)
      (![x,y,t,p,q] : Fin 5 → Good) e K := by
    funext i
    fin_cases i <;> simp [Y,scalarLayoutBy,e,K,Equiv.swap_apply_def]
  have hComplete : Complete Y := by rw [he]; exact h.old.inventory.layoutBy_complete e hb K hd hc
  have hOne : oneCore {C,D,F,G} Y := by rw [he]; exact (h.old.inventory.layoutBy e hb K hd).cores
  have hDq : D≠q := h.old.inventory.base_ne_low 1 4
  have hgains (i : Agent) (hi : i ≠ 3) : value w i (X i) ≤ value w i (Y i) := by
    fin_cases i
    · have hh := h.old.C_double_x 0
      simpa [Y,h.old.shape,value,(show C≠x from h.old.inventory.base_ne_low 0 0)] using hh
    · simpa [Y,h.old.shape] using h.arcs.2.le
    · simpa [Y,value,hDq] using h.hardD.le
    · exact False.elim (hi rfl)
  have hCx (i : Agent) : w i C + w i x ≤ value w i (Y i) := by
    by_cases hi : i = 3
    · subst i
      change w 3 C+w 3 x≤value w 3 ({F,t,p}:Finset Good)
      linarith only [le_max_left (w 3 x) (w 3 y),hJ]
    · exact (h.old.sourceC i).trans (hgains i hi)
  have hCy (i : Agent) : w i C + w i y ≤ value w i (Y i) := by
    fin_cases i
    · exact h.old.C_double_y 0
    · exact h.source_Cy_paid.trans (hgains 1 (by decide))
    · exact h.marked_Cy_paid.trans (hgains 2 (by decide))
    · change w 3 C+w 3 y≤value w 3 ({F,t,p}:Finset Good)
      linarith only [le_max_right (w 3 x) (w 3 y),hJ]
  have hH (i : Agent) : doubledHead w F t p i ≤ value w i (Y i) := by
    by_cases hi : i = 3
    · subst i
      exact h.old.marked_whole_ge_head 3
    · exact (h.old.marked_head_paid i).trans (hgains i hi)
  have hD (i : Agent) : w i D ≤ value w i (Y i) := by
    by_cases hi : i = 3
    · subst i
      have hh : w 3 C ≤ value w 3 ({F,t,p} : Finset Good) := by
        have paid : w 3 C+w 3 x≤value w 3 ({F,t,p}:Finset Good) := hCx 3
        linarith only [paid,h.old.nonnegative 3 x]
      exact h.bare_C_gt_D.le.trans hh
    · exact (h.old.rawD i).trans (hgains i hi)
  have hblocks (i : Agent) : Y i = ({C,x,y} : Finset Good) ∨ Y i = {F,t,p} ∨ Y i = {D,q} ∨ Y i = {G} := by
    fin_cases i <;> simp [Y]
  exact ⟨Y,hComplete,h.old.four_packets_literalEFX Y hblocks hCx hCy hH hD,hOne⟩

/-- J takes D+q while I keeps its old double, with the exact J invoice
between the marked whole and its new D receipt. -/
theorem SingletonHardConfig.complete_J_Dq
    (h : SingletonHardConfig w priority C D F G x y t p q X)
    (hJU : value w 3 ({F,t,p} : Finset Good) < w 3 C + max (w 3 x) (w 3 y))
    (hJD : w 3 C + max (w 3 x) (w 3 y) ≤ w 3 D + w 3 q) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore {C,D,F,G} Y := by
  classical
  let Y : Agent → Finset Good := ![{C,x,y},{G},{F,t,p},{D,q}]
  let e : Agent → Agent := ![0,3,2,1]
  let K : Agent → Finset (Fin 5) := ![{0,1},∅,{2,3},{4}]
  have hb : Function.Bijective e := by decide
  have hd : ∀ i j, i ≠ j → Disjoint (K i) (K j) := by decide
  have hc : (∑ i : Agent, (K i).card) = 5 := by decide
  have he : Y = scalarLayoutBy (![C,D,F,G] : Agent → Good)
      (![x,y,t,p,q] : Fin 5 → Good) e K := by
    funext i
    fin_cases i <;> simp [Y,scalarLayoutBy,e,K,Equiv.swap_apply_def]
  have hComplete : Complete Y := by rw [he]; exact h.old.inventory.layoutBy_complete e hb K hd hc
  have hOne : oneCore {C,D,F,G} Y := by rw [he]; exact (h.old.inventory.layoutBy e hb K hd).cores
  have hDq : D≠q := h.old.inventory.base_ne_low 1 4
  have hprice : value w 3 (Y 3) = w 3 D + w 3 q := by simp [Y,value,hDq]
  have hgains (i : Agent) (hi : i ≠ 3) : value w i (X i) ≤ value w i (Y i) := by
    fin_cases i
    · have hh := h.old.C_double_x 0
      simpa [Y,h.old.shape,value,(show C≠x from h.old.inventory.base_ne_low 0 0)] using hh
    · simpa [Y,h.old.shape] using h.arcs.2.le
    · simp [Y,h.old.shape]
    · exact False.elim (hi rfl)
  have hCx (i : Agent) : w i C + w i x ≤ value w i (Y i) := by
    by_cases hi : i = 3
    · subst i
      rw [hprice]
      linarith only [le_max_left (w 3 x) (w 3 y),hJD]
    · exact (h.old.sourceC i).trans (hgains i hi)
  have hCy (i : Agent) : w i C + w i y ≤ value w i (Y i) := by
    fin_cases i
    · exact h.old.C_double_y 0
    · exact h.source_Cy_paid.trans (hgains 1 (by decide))
    · simpa [Y,h.old.shape] using h.marked_Cy_paid
    · change w 3 C+w 3 y≤value w 3 (Y 3)
      rw [hprice]
      linarith only [le_max_right (w 3 x) (w 3 y),hJD]
  have hH (i : Agent) : doubledHead w F t p i ≤ value w i (Y i) := by
    by_cases hi : i = 3
    · subst i
      rw [hprice]
      exact (h.old.marked_whole_ge_head 3).trans (hJU.le.trans hJD)
    · exact (h.old.marked_head_paid i).trans (hgains i hi)
  have hD (i : Agent) : w i D ≤ value w i (Y i) := by
    by_cases hi : i = 3
    · subst i
      rw [hprice]
      linarith [h.old.nonnegative 3 q]
    · exact (h.old.rawD i).trans (hgains i hi)
  have hblocks (i : Agent) : Y i = ({C,x,y} : Finset Good) ∨ Y i = {F,t,p} ∨ Y i = {D,q} ∨ Y i = {G} := by
    fin_cases i <;> simp [Y]
  exact ⟨Y,hComplete,h.old.four_packets_literalEFX Y hblocks hCx hCy hH hD,hOne⟩

end Pro22TwoClans
