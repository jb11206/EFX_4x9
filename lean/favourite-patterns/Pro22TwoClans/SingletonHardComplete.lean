import Pro22TwoClans.SingletonRecuts

/-!
# Complete normalized opposite singleton-source repair

The high-T source-pad exchange and all three lower-T price cases are
covered.  The actual first physical maximizer of x,y selects the last
D-double / C-pair recut; ties and zero deletion prices remain weak.

                                         
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

variable {w : Valuation} {priority : Equiv.Perm Agent}
  {C D F G x y t p q : Good} {X : Agent → Finset Good}

theorem SingletonHardConfig.complete_D_double
    (h : SingletonHardConfig w priority C D F G x y t p q X)
    (k l : Fin 5) (hkl : (k = 0 ∧ l = 1) ∨ (k = 1 ∧ l = 0))
    (hT : w 1 D + w 1 x ≤ w 1 G)
    (hU : value w 3 ({F,t,p} : Finset Good) <
      w 3 C + w 3 ((![x,y,t,p,q] : Fin 5 → Good) l))
    (hJ : w 3 D + w 3 q < w 3 C + w 3 ((![x,y,t,p,q] : Fin 5 → Good) l)) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore {C,D,F,G} Y := by
  classical
  let u := (![x,y,t,p,q] : Fin 5 → Good) k
  let ell := (![x,y,t,p,q] : Fin 5 → Good) l
  let W : Finset Good := {F,t,p}
  let Z : Finset Good := {D,q,u}
  let Y : Agent → Finset Good := ![W,{G},Z,{C,ell}]
  let e : Agent → Agent := ![2,3,1,0]
  let K : Agent → Finset (Fin 5) := ![{2,3},∅,{4,k},{l}]
  have hb : Function.Bijective e := by decide
  have hd : ∀ i j, i ≠ j → Disjoint (K i) (K j) := by
    rcases hkl with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  have hc : (∑ i : Agent, (K i).card) = 5 := by
    rcases hkl with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  have he : Y = scalarLayoutBy (![C,D,F,G] : Agent → Good)
      (![x,y,t,p,q] : Fin 5 → Good) e K := by
    funext i
    fin_cases i <;> simp [Y,W,Z,u,ell,scalarLayoutBy,e,K,Equiv.swap_apply_def]
  have hComplete : Complete Y := by rw [he]; exact h.old.inventory.layoutBy_complete e hb K hd hc
  have hOne : oneCore {C,D,F,G} Y := by rw [he]; exact (h.old.inventory.layoutBy e hb K hd).cores
  have hDq : D≠q := h.old.inventory.base_ne_low 1 4
  have hDu : D ≠ u := h.old.inventory.base_ne_low 1 k
  have hCell : C ≠ ell := h.old.inventory.base_ne_low 0 l
  have hqu : q ≠ u := by
    apply h.old.inventory.low_ne 4 k
    rcases hkl with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
  have hZval (i : Agent) : value w i Z = w i D + w i q + w i u := by
    simp [Z,value,hDq,hDu,hqu,add_assoc]
  have hJval : value w 3 (Y 3) = w 3 C + w 3 ell := by simp [Y,value,hCell]
  have hgains (i : Agent) (hi : i ≠ 3) : value w i (X i) ≤ value w i (Y i) := by
    fin_cases i
    · simpa [Y,W,h.old.shape] using h.arcs.1.le
    · simpa [Y,h.old.shape] using h.arcs.2.le
    · change value w 2 (X 2) ≤ value w 2 Z
      rw [hZval]
      linarith [h.hardD,h.old.nonnegative 2 u]
    · exact False.elim (hi rfl)
  have hH (i : Agent) : doubledHead w F t p i ≤ value w i (Y i) := by
    by_cases hi : i = 3
    · subst i
      rw [hJval]
      exact (h.old.marked_whole_ge_head 3).trans hU.le
    · exact (h.old.marked_head_paid i).trans (hgains i hi)
  have hCpay (i : Agent) : w i C ≤ value w i (Y i) := by
    by_cases hi : i = 3
    · subst i
      rw [hJval]
      linarith [h.old.nonnegative 3 ell]
    · exact (h.old.rawC i).trans (hgains i hi)
  have hZheads (i : Agent) (g : Good) (hg : g ∈ Z) :
      value w i (Z.erase g) ≤ value w i (Y i) := by
    by_cases hi : i = 2
    · subst i
      exact value_erase_le w h.old.nonnegative 2 Z g hg
    have hDqPay : w i D + w i q ≤ value w i (Y i) := by
      fin_cases i
      · exact h.source_Dq_paid.trans (hgains 0 (by decide))
      · exact h.T_Dq_paid.trans (hgains 1 (by decide))
      · exact False.elim (hi rfl)
      · change w 3 D+w 3 q≤value w 3 (Y 3)
        rw [hJval]
        exact hJ.le
    have hDuPay : w i D + w i u ≤ value w i (Y i) := by
      fin_cases i
      · rcases hkl with ⟨rfl,_⟩ | ⟨rfl,_⟩
        · exact h.source_Dx_paid.trans (hgains 0 (by decide))
        · exact (h.old.sourceD 0).trans (hgains 0 (by decide))
      · rcases hkl with ⟨rfl,_⟩ | ⟨rfl,_⟩
        · change w 1 D+w 1 x≤value w 1 ({G}:Finset Good)
          simpa [value] using hT
        · exact (h.old.sourceD 1).trans (hgains 1 (by decide))
      · exact False.elim (hi rfl)
      · have huq : w 3 u < w 3 q := by
          rcases hkl with ⟨rfl,_⟩ | ⟨rfl,_⟩
          · exact h.bare_x_lt_free
          · exact h.bare_y_lt_free
        change w 3 D+w 3 u≤value w 3 (Y 3)
        rw [hJval]
        linarith only [huq,hJ] 
    exact opposite_triple_heads w i D q u hDq hDu hqu _
      (h.old.premium i D (by simp) u (h.old.inventory.low k)) hDqPay hDuPay g hg
  have hblocks (i : Agent) : Y i = W ∨ Y i = Z ∨ Y i = {C,ell} ∨ Y i = {G} := by
    fin_cases i <;> simp [Y]
  exact ⟨Y,hComplete,opposite_four_packets w h.old.nonnegative W Z C ell G hCell
    (fun i => h.old.premium i C (by simp) ell (h.old.inventory.low l)) Y hblocks
    (fun i => h.old.marked_heads i _ (hH i)) hZheads hCpay,hOne⟩

/-- A high T-native price forces the source comparison needed by the
intact-double/C-double swap.  The proof exchanges the actual old x,y
pads, which keeps every old literal head type. -/
theorem SingletonHardConfig.high_T_swap_price
    (h : SingletonHardConfig w priority C D F G x y t p q X)
    (hHigh : w 1 G < w 1 D + w 1 x) :
    w 0 C + w 0 y ≤ value w 0 ({F,t,p} : Finset Good) := by
  classical
  have hxyT : w 1 y < w 1 x := by
    have hh : w 1 D + w 1 y < w 1 G := by
      simpa [StrictWholeEnvy,h.old.shape,value,(show D≠y from h.old.inventory.base_ne_low 1 1)] using h.arcs.2
    linarith
  have hyxS : w 0 y ≤ w 0 x := by
    by_contra! hbad
    let Y : Agent → Finset Good := ![{C,y},{D,x},{F,t,p},{G}]
    let e : Agent → Agent := ![0,1,2,3]
    let K : Agent → Finset (Fin 5) := ![{1},{0},{2,3},∅]
    have hb : Function.Bijective e := by decide
    have hd : ∀ i j, i ≠ j → Disjoint (K i) (K j) := by decide
    have he : Y = scalarLayoutBy (![C,D,F,G] : Agent → Good)
        (![x,y,t,p,q] : Fin 5 → Good) e K := by
      funext i
      fin_cases i <;> simp [Y,scalarLayoutBy,e,K,Equiv.swap_apply_def]
    have hs : PartialCoreState {C,D,F,G} Y := by rw [he]; exact h.old.inventory.layoutBy e hb K hd
    have hl : physicalLoad Y ≤ 8 := by rw [he,h.old.inventory.layoutBy_load e hb K]; decide
    have hCx : C≠x := h.old.inventory.base_ne_low 0 0
    have hCy : C≠y := h.old.inventory.base_ne_low 0 1
    have hDx : D≠x := h.old.inventory.base_ne_low 1 0
    have hDy : D≠y := h.old.inventory.base_ne_low 1 1
    have g0 : w 0 C+w 0 x≤w 0 C+w 0 y := by linarith only [hbad]
    have g1 : w 1 D+w 1 y≤w 1 D+w 1 x := by linarith only [hxyT]
    have hgains (i : Agent) : value w i (X i) ≤ value w i (Y i) := by
      fin_cases i
      · simpa [Y,h.old.shape,value,hCx,hCy] using g0
      · simpa [Y,h.old.shape,value,hDx,hDy] using g1
      · simp [Y,h.old.shape]
      · simp [Y,h.old.shape]
    have hheads := h.old.unchanged_head_packets Y (by
      intro i
      fin_cases i
      · exact Or.inr (Or.inr (Or.inl ⟨1,rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨0,rfl⟩))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl))
    exact h.old.bounded.no_strict_receipt hs (literalEFX_of_old_paid_packets w X Y hheads hgains)
      hl hgains ⟨0,by
        have strict : w 0 C+w 0 x < w 0 C+w 0 y := by linarith only [hbad]
        simpa [Y,h.old.shape,value,hCx,hCy] using strict⟩
  have hS : w 0 C + w 0 x < value w 0 ({F,t,p} : Finset Good) := by
    simpa [StrictWholeEnvy,h.old.shape,value,(show C≠x from h.old.inventory.base_ne_low 0 0)] using h.arcs.1
  linarith

/-- Complete normalized opposite-source repair for this occupancy.
There is no residual price-selection or restoration parameter. -/
theorem complete_scalar_singleton_hard
    (h : SingletonHardConfig w priority C D F G x y t p q X) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore {C,D,F,G} Y := by
  by_cases hHigh : w 1 G < w 1 D + w 1 x
  · have hS := h.high_T_swap_price hHigh
    by_cases hJ : doubledHead w F t p 3 ≤ value w 3 ({C,x,y} : Finset Good)
    · exact h.complete_S_U hS hJ
    · have hh : w 3 C + max (w 3 x) (w 3 y) ≤ value w 3 ({F,t,p} : Finset Good) :=
        (h.old.C_double_max 3).trans ((le_of_not_ge hJ).trans (h.old.marked_whole_ge_head 3))
      exact h.complete_J_U hh
  have hT : w 1 D + w 1 x ≤ w 1 G := le_of_not_gt hHigh
  by_cases hJU : w 3 C + max (w 3 x) (w 3 y) ≤ value w 3 ({F,t,p} : Finset Good)
  · exact h.complete_J_U hJU
  have hU : value w 3 ({F,t,p} : Finset Good) < w 3 C + max (w 3 x) (w 3 y) := lt_of_not_ge hJU
  by_cases hJD : w 3 C + max (w 3 x) (w 3 y) ≤ w 3 D + w 3 q
  · exact h.complete_J_Dq hU hJD
  have hD : w 3 D + w 3 q < w 3 C + max (w 3 x) (w 3 y) := lt_of_not_ge hJD
  obtain ⟨ell,hell,hmax,_hfirst⟩ := exists_first_max_pair w 3 x y
  rcases hell with rfl | rfl
  · exact h.complete_D_double 1 0 (Or.inr ⟨rfl,rfl⟩) hT
      (by simpa [← hmax] using hU) (by simpa [← hmax] using hD)
  · exact h.complete_D_double 0 1 (Or.inl ⟨rfl,rfl⟩) hT
      (by simpa [← hmax] using hU) (by simpa [← hmax] using hD)

end Pro22TwoClans
