import Pro22TwoClans.HardRootChainPeak

/-!
# Complete physical allocation for the hard root chain

The final packets are C+x+y+t, D+p, bare G, and F+q.  All five low
labels are used once.  The quartet's core deletion and each of its
three physical low deletions are checked separately.

                                         
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

variable {w : Valuation} {priority : Equiv.Perm Agent}
  {C D F G x y t p q : Good} {X : Agent → Finset Good}

/-- Full peak-first T-to-I-to-J hard-root chain completion. -/
theorem complete_scalar_hard_root_chain
    (h : HardRootChainConfig w priority C D F G x y t p q X) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore {C,D,F,G} Y := by
  classical
  let W : Finset Good := {C,x,y,t}
  let Z : Finset Good := {D,p}
  let Y : Agent → Finset Good := ![W,Z,{G},{F,q}]
  let e : Agent → Agent := ![0,1,3,2]
  let K : Agent → Finset (Fin 5) := ![{0,1,2},{3},∅,{4}]
  have hb : Function.Bijective e := by decide
  have hd : ∀ i j, i ≠ j → Disjoint (K i) (K j) := by decide
  have hc : (∑ i : Agent, (K i).card) = 5 := by decide
  have he : Y = scalarLayoutBy (![C,D,F,G] : Agent → Good)
      (![x,y,t,p,q] : Fin 5 → Good) e K := by
    funext i
    fin_cases i <;> simp [Y,W,Z,scalarLayoutBy,e,K,Equiv.swap_apply_def]
  have hComplete : Complete Y := by rw [he]; exact h.old.inventory.layoutBy_complete e hb K hd hc
  have hState : PartialCoreState {C,D,F,G} Y := by rw [he]; exact h.old.inventory.layoutBy e hb K hd
  have hCx : C ≠ x := h.old.inventory.base_ne_low 0 0
  have hCy : C ≠ y := h.old.inventory.base_ne_low 0 1
  have hCt : C ≠ t := h.old.inventory.base_ne_low 0 2
  have hxy : x ≠ y := h.old.inventory.low_ne 0 1 (by decide)
  have hxt : x ≠ t := h.old.inventory.low_ne 0 2 (by decide)
  have hyt : y ≠ t := h.old.inventory.low_ne 1 2 (by decide)
  have hDp : D ≠ p := h.old.inventory.base_ne_low 1 3
  have hFq : F ≠ q := h.old.inventory.base_ne_low 2 4
  have hgains (i : Agent) : value w i (X i) ≤ value w i (Y i) := by
    fin_cases i
    · apply value_subset_monotone h.old.nonnegative 0
      simp [h.old.shape,Y,W]
    · have hold : value w 1 (X 1) = w 1 D + w 1 t := by
        simp [h.old.shape,value,(show D≠t from h.old.inventory.base_ne_low 1 2)]
      have hnew : value w 1 (Y 1)=w 1 D+w 1 p := by simp [Y,Z,value,hDp]
      change value w 1 (X 1)≤value w 1 (Y 1)
      rw [hold,hnew]
      linarith only [h.T_t_lt_p]
    · simpa [Y,h.old.shape] using h.arrowIJ.le
    · have hh : value w 3 (X 3) < w 3 F + w 3 q := by
        linarith [h.hardC,h.bare_C_lt_F]
      simpa [Y,value,hFq] using hh.le
  have hDpay (i : Agent) : w i D ≤ value w i (Y i) := (h.old.rawD i).trans (hgains i)
  have hFpay (i : Agent) : w i F ≤ value w i (Y i) := (h.old.rawF i).trans (hgains i)
  have hPairPay (i : Agent) (hi : i ≠ 0) (U : Finset Good)
      (hU : U ⊆ ({x,y,t} : Finset Good)) (hcard : U.card = 2) :
      value w i (insert C U) ≤ value w i (Y i) := by
    by_cases hi3 : i = 3
    · subst i
      exact (h.source_pair_lt_F U hU hcard).le.trans (hFpay 3)
    · exact (h.source_pair_whole_paid U hU hcard i hi).trans (hgains i)
  have hWheads (i : Agent) (g : Good) (hg : g ∈ W) :
      value w i (W.erase g) ≤ value w i (Y i) := by
    by_cases hi : i = 0
    · subst i
      exact value_erase_le w h.old.nonnegative 0 W g hg
    have hm : g = C ∨ g = x ∨ g = y ∨ g = t := by simpa [W] using hg
    rcases hm with eC|ex|ey|et
    · subst g
      have er : W.erase C=({x,y,t}:Finset Good) := by
        dsimp [W]
        rw [Finset.erase_insert]
        simp [hCx,hCy,hCt]
      rw [er]
      have hlow : value w i ({x,y,t} : Finset Good) ≤ value w i ({C,x,y} : Finset Good) := by
        simp [value,hCx,hCy,hxy,hxt,hyt,add_assoc]
        linarith only [h.old.premium i C (by simp) t (h.old.inventory.low 2)]
      exact hlow.trans (hPairPay i hi {x,y} (by simp) (by simp [hxy]))
    · subst g
      have er : W.erase x=({C,y,t}:Finset Good) := by
        dsimp [W]
        rw [Finset.erase_insert_of_ne hCx,Finset.erase_insert]
        simp [hxy,hxt]
      rw [er]
      exact hPairPay i hi {y,t} (by simp) (by simp [hyt])
    · subst g
      have er : W.erase y=({C,x,t}:Finset Good) := by
        dsimp [W]
        rw [Finset.erase_insert_of_ne hCy,Finset.erase_insert_of_ne hxy,Finset.erase_insert]
        simp [hyt]
      rw [er]
      exact hPairPay i hi {x,t} (by simp) (by simp [hxt])
    · subst g
      have er : W.erase t=({C,x,y}:Finset Good) := by
        dsimp [W]
        rw [Finset.erase_insert_of_ne hCt,Finset.erase_insert_of_ne hxt,Finset.erase_insert_of_ne hyt]
        simp
      rw [er]
      exact hPairPay i hi {x,y} (by simp) (by simp [hxy])
  have hZheads (i : Agent) := opposite_pair_heads w i D p hDp _
    (h.old.premium i D (by simp) p (h.old.inventory.low 3)) (hDpay i)
  have hblocks (i : Agent) : Y i = W ∨ Y i = Z ∨ Y i = {F,q} ∨ Y i = {G} := by
    fin_cases i <;> simp [Y]
  exact ⟨Y,hComplete,opposite_four_packets w h.old.nonnegative W Z F q G hFq
    (fun i => h.old.premium i F (by simp) q (h.old.inventory.low 4)) Y hblocks hWheads hZheads hFpay,
    hState.cores⟩

end Pro22TwoClans
