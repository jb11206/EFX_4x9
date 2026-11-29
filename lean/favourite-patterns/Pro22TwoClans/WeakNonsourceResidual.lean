import Pro22TwoClans.WeakNonsourceBase

/-!
# Direct complete residual cut for opposite weak-C nonsources

The C packet is offered to the hard D debtor only after its actual
mixed-head maximum buys both D+y and D+t and raw F.  The old physical
F+p and bare G packets remain intact, in either marked orientation.

                                         
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

variable {w : Valuation} {priority : Equiv.Perm Agent}
  {C D F G x y t p q : Good} {X : Agent → Finset Good}

theorem WeakNonsourceConfig.wholeW_ge_head
    (h : WeakNonsourceConfig w priority C D F G x y t p q X) (i : Agent) :
    w i C + max (w i x) (w i q) ≤ value w i ({C,x,q} : Finset Good) := by
  rw [h.valueW]
  have hm : max (w i x) (w i q) ≤ w i x + w i q :=
    max_le (by linarith [h.nonnegative i q]) (by linarith [h.nonnegative i x])
  linarith

/-- The direct nine-good weak-C recut.  The two inequalities are exact
remaining scalar price tests at A; all other budgets, physical stock,
and every literal head are proved from the normalized configuration. -/
theorem WeakNonsourceConfig.complete_of_residual
    (h : WeakNonsourceConfig w priority C D F G x y t p q X)
    (hKD : w 2 D + max (w 2 y) (w 2 t) ≤ w 2 C + max (w 2 x) (w 2 q))
    (hKF : w 2 F ≤ w 2 C + max (w 2 x) (w 2 q)) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore {C,D,F,G} Y := by
  classical
  let W : Finset Good := {C,x,q}
  let Z : Finset Good := {D,y,t}
  let Y : Agent → Finset Good := ![X 2,Z,W,X 3]
  have hDy : D ≠ y := h.inventory.base_ne_low 1 1
  have hDt : D ≠ t := h.inventory.base_ne_low 1 2
  have hyt : y ≠ t := h.inventory.low_ne 1 2 (by decide)
  have hFp : F ≠ p := h.inventory.base_ne_low 2 3
  have stock : Complete Y ∧ oneCore {C,D,F,G} Y := by
    rcases h.ends with he | he
    · let e : Agent → Agent := ![2,1,0,3]
      let K : Agent → Finset (Fin 5) := ![{3},{1,2},{0,4},∅]
      have hb : Function.Bijective e := by decide
      have hd : ∀ i j, i ≠ j → Disjoint (K i) (K j) := by decide
      have hc : (∑ i : Agent, (K i).card) = 5 := by decide
      have hY : Y = scalarLayoutBy (![C,D,F,G] : Agent → Good)
          (![x,y,t,p,q] : Fin 5 → Good) e K := by
        funext i
        fin_cases i <;> simp [Y,W,Z,he.1,he.2,scalarLayoutBy,e,K]
      rw [hY]
      exact ⟨h.inventory.layoutBy_complete e hb K hd hc,(h.inventory.layoutBy e hb K hd).cores⟩
    · let e : Agent → Agent := ![3,1,0,2]
      let K : Agent → Finset (Fin 5) := ![∅,{1,2},{0,4},{3}]
      have hb : Function.Bijective e := by decide
      have hd : ∀ i j, i ≠ j → Disjoint (K i) (K j) := by decide
      have hc : (∑ i : Agent, (K i).card) = 5 := by decide
      have hY : Y = scalarLayoutBy (![C,D,F,G] : Agent → Good)
          (![x,y,t,p,q] : Fin 5 → Good) e K := by
        funext i
        fin_cases i <;> simp [Y,W,Z,he.1,he.2,scalarLayoutBy,e,K]
      rw [hY]
      exact ⟨h.inventory.layoutBy_complete e hb K hd hc,(h.inventory.layoutBy e hb K hd).cores⟩
  have hZvalue (i : Agent) : value w i Z = w i D + w i y + w i t := by
    simp [Z,value,hDy,hDt,hyt,add_assoc]
  have hgains (i : Agent) (hi : i ≠ 2) : value w i (X i) ≤ value w i (Y i) := by
    fin_cases i
    · exact h.arrowS.le
    · have hold : value w 1 (X 1) = w 1 D + w 1 t := by
        rw [h.source1,value_physical_pair w 1 hDt]
      have hnew : value w 1 (Y 1) = w 1 D + w 1 y + w 1 t := hZvalue 1
      change value w 1 (X 1) ≤ value w 1 (Y 1)
      rw [hold,hnew]
      linarith [h.nonnegative 1 y]
    · exact False.elim (hi rfl)
    · simp [Y]
  have hFpay (i : Agent) : w i F ≤ value w i (Y i) := by
    by_cases hi : i = 2
    · subst i
      exact hKF.trans (h.wholeW_ge_head 2)
    · exact (h.rawF i).trans (hgains i hi)
  have hWheads (i : Agent) (g : Good) (hg : g ∈ W) :
      value w i (W.erase g) ≤ value w i (Y i) := by
    by_cases hi : i = 2
    · subst i
      exact value_erase_le w h.nonnegative 2 W g hg
    · exact (h.headsW i g hg).trans (hgains i hi)
  have hZheads (i : Agent) (g : Good) (hg : g ∈ Z) :
      value w i (Z.erase g) ≤ value w i (Y i) := by
    by_cases hi : i = 1
    · subst i
      exact value_erase_le w h.nonnegative 1 Z g hg
    have hDyPay : w i D + w i y ≤ value w i (Y i) := by
      fin_cases i
      · exact h.s_buys_dy.trans (hgains 0 (by decide))
      · exact False.elim (hi rfl)
      · change w 2 D + w 2 y ≤ value w 2 W
        linarith only [le_max_left (w 2 y) (w 2 t), hKD, h.wholeW_ge_head 2]
      · have hd : w 3 D + w 3 y ≤ value w 3 (X 3) := by
          linarith [h.buysDqAtB,h.y_lt_q_at_B]
        exact hd
    have hDtPay : w i D + w i t ≤ value w i (Y i) := by
      by_cases hi2 : i = 2
      · subst i
        change w 2 D + w 2 t ≤ value w 2 W
        linarith only [le_max_right (w 2 y) (w 2 t), hKD, h.wholeW_ge_head 2]
      · exact (h.sourceD i).trans (hgains i hi2)
    exact opposite_triple_heads w i D y t hDy hDt hyt _
      (h.premium i D (by simp) t (h.inventory.low 2)) hDyPay hDtPay g hg
  have hblocks (j : Agent) : Y j = W ∨ Y j = Z ∨ Y j = {F,p} ∨ Y j = {G} := by
    fin_cases j
    · rcases h.ends with he | he
      · exact Or.inr (Or.inr (Or.inl he.1))
      · exact Or.inr (Or.inr (Or.inr he.1))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · rcases h.ends with he | he
      · exact Or.inr (Or.inr (Or.inr he.2))
      · exact Or.inr (Or.inr (Or.inl he.2))
  exact ⟨Y,stock.1,opposite_four_packets w h.nonnegative W Z F p G hFp
    (fun i => h.premium i F (by simp) p (h.inventory.low 3)) Y hblocks hWheads hZheads hFpay,
    stock.2⟩

end Pro22TwoClans
