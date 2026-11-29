import Pro22TwoClans.OppositeRootComplete
import Pro22TwoClans.ScalarThin

/-!
# Normalized opposite nonsources in the scalar weak-C branch

A=2 strictly wants D+q and B=3 strictly wants C+x+q.  Their old physical
packets are F+p and bare G in either orientation.  The old strict arcs
are S=0 to A and T=1 to B.  This module derives the exact price banks
used by the fixed-priority recuts, including the complementary D+y bank
at S by an actual eight-good turnover.

                                         
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

structure WeakNonsourceConfig (w : Valuation) (priority : Equiv.Perm Agent)
    (C D F G x y t p q : Good) (X : Agent → Finset Good) : Prop where
  nonnegative : Nonnegative w
  inventory : ScalarInventory {C,D,F,G} (![C,D,F,G] : Agent → Good)
    (![x,y,t,p,q] : Fin 5 → Good)
  maximum : ScalarLexMaximum w {C,D,F,G} priority X
  source0 : X 0 = {C,x,y}
  source1 : X 1 = {D,t}
  ends : (X 2 = {F,p} ∧ X 3 = {G}) ∨ (X 2 = {G} ∧ X 3 = {F,p})
  premium : ∀ i c, c ∈ ({C,D,F,G} : Finset Good) →
    ∀ l, l ∉ ({C,D,F,G} : Finset Good) → w i l ≤ w i c
  sourceS : SeedSource w X 0
  sourceT : SeedSource w X 1
  weakC : ∀ i, w i C + w i q ≤ value w i (X i)
  hardA : value w 2 (X 2) < w 2 D + w 2 q
  mixedB : value w 3 (X 3) < w 3 C + w 3 x + w 3 q
  arrowS : StrictWholeEnvy w X 0 2
  arrowT : StrictWholeEnvy w X 1 3
  free : ∀ i, q ∉ X i

variable {w : Valuation} {priority : Equiv.Perm Agent}
  {C D F G x y t p q : Good} {X : Agent → Finset Good}

theorem WeakNonsourceConfig.bounded
    (h : WeakNonsourceConfig w priority C D F G x y t p q X) :
    CoreBoundedMaximum w {C,D,F,G} (fun i => value w i (X i)) 8 X :=
  h.maximum.toCoreBoundedMaximum h.nonnegative h.premium

theorem WeakNonsourceConfig.sourceC
    (h : WeakNonsourceConfig w priority C D F G x y t p q X) (i : Agent) :
    w i C + w i x + w i y ≤ value w i (X i) := by
  have hh : value w i (X 0) ≤ value w i (X i) := le_of_not_gt (h.sourceS i)
  have hCx : C ≠ x := h.inventory.base_ne_low 0 0
  have hCy : C ≠ y := h.inventory.base_ne_low 0 1
  have hxy : x ≠ y := h.inventory.low_ne 0 1 (by decide)
  simpa [h.source0,value,hCx,hCy,hxy,add_assoc] using hh

theorem WeakNonsourceConfig.sourceD
    (h : WeakNonsourceConfig w priority C D F G x y t p q X) (i : Agent) :
    w i D + w i t ≤ value w i (X i) := by
  have hh : value w i (X 1) ≤ value w i (X i) := le_of_not_gt (h.sourceT i)
  have hDt : D ≠ t := h.inventory.base_ne_low 1 2
  simpa [h.source1,value,hDt] using hh

theorem WeakNonsourceConfig.rawC
    (h : WeakNonsourceConfig w priority C D F G x y t p q X) (i : Agent) :
    w i C ≤ value w i (X i) := by linarith [h.sourceC i,h.nonnegative i x,h.nonnegative i y]

theorem WeakNonsourceConfig.rawD
    (h : WeakNonsourceConfig w priority C D F G x y t p q X) (i : Agent) :
    w i D ≤ value w i (X i) := by linarith [h.sourceD i,h.nonnegative i t]

theorem WeakNonsourceConfig.rawF
    (h : WeakNonsourceConfig w priority C D F G x y t p q X) (i : Agent) :
    w i F ≤ value w i (X i) := by
  have hFp : F ≠ p := h.inventory.base_ne_low 2 3
  rcases h.ends with he | he
  · have hh := h.maximum.efx i 2 p (by simp [he.1])
    simpa [he.1,value,hFp,hFp.symm] using hh
  · have hh := h.maximum.efx i 3 p (by simp [he.2])
    simpa [he.2,value,hFp,hFp.symm] using hh

theorem WeakNonsourceConfig.cx
    (h : WeakNonsourceConfig w priority C D F G x y t p q X) (i : Agent) :
    w i C + w i x ≤ value w i (X i) := by linarith [h.sourceC i,h.nonnegative i y]

theorem WeakNonsourceConfig.cy
    (h : WeakNonsourceConfig w priority C D F G x y t p q X) (i : Agent) :
    w i C + w i y ≤ value w i (X i) := by linarith [h.sourceC i,h.nonnegative i x]

theorem WeakNonsourceConfig.valueW
    (h : WeakNonsourceConfig w priority C D F G x y t p q X) (i : Agent) :
    value w i ({C,x,q} : Finset Good) = w i C + w i x + w i q := by
  have hCx : C ≠ x := h.inventory.base_ne_low 0 0
  have hCq : C ≠ q := h.inventory.base_ne_low 0 4
  have hxq : x ≠ q := h.inventory.low_ne 0 4 (by decide)
  simp [value,hCx,hCq,hxq,add_assoc]

theorem WeakNonsourceConfig.headsW
    (h : WeakNonsourceConfig w priority C D F G x y t p q X) :
    OldPaidHeads w X ({C,x,q} : Finset Good) := by
  intro i g hg
  exact opposite_triple_heads w i C x q (h.inventory.base_ne_low 0 0)
    (h.inventory.base_ne_low 0 4) (h.inventory.low_ne 0 4 (by decide)) _
    (h.premium i C (by simp) q (h.inventory.low 4)) (h.cx i) (h.weakC i) g hg

theorem WeakNonsourceConfig.buysDqAtB
    (h : WeakNonsourceConfig w priority C D F G x y t p q X) :
    w 3 D + w 3 q ≤ value w 3 (X 3) := by
  by_contra! hbad
  have hDq : D ≠ q := h.inventory.base_ne_low 1 4
  have hquote : value w 3 (X 3) < value w 3 ({D,q} : Finset Good) := by
    simpa [value,hDq] using hbad
  exact h.bounded.no_reachable_single_quote h.premium 1 3 D t q
    (by simp) (h.inventory.low 2) h.source1 h.free hquote
    (Relation.ReflTransGen.single h.arrowT)

theorem WeakNonsourceConfig.d_gt_c_at_A
    (h : WeakNonsourceConfig w priority C D F G x y t p q X) : w 2 C < w 2 D := by
  linarith [h.hardA,h.weakC 2]

theorem WeakNonsourceConfig.cx_gt_d_at_B
    (h : WeakNonsourceConfig w priority C D F G x y t p q X) : w 3 D < w 3 C + w 3 x := by
  linarith [h.mixedB,h.buysDqAtB]

theorem WeakNonsourceConfig.y_lt_q_at_B
    (h : WeakNonsourceConfig w priority C D F G x y t p q X) : w 3 y < w 3 q := by
  linarith [h.mixedB,h.sourceC 3]

theorem WeakNonsourceConfig.marked_A_d_gt_f
    (h : WeakNonsourceConfig w priority C D F G x y t p q X)
    (hA : X 2 = {F,p}) : w 2 F < w 2 D := by
  have hp := h.bounded.single_pad_ge_free h.premium 2 F p q
    (by simp) (h.inventory.low 3) hA h.free
  have hh := h.hardA
  have hFp : F ≠ p := h.inventory.base_ne_low 2 3
  rw [hA,value_physical_pair w 2 hFp] at hh
  linarith

theorem WeakNonsourceConfig.marked_B_cx_gt_f
    (h : WeakNonsourceConfig w priority C D F G x y t p q X)
    (hB : X 3 = {F,p}) : w 3 F < w 3 C + w 3 x := by
  have hp := h.bounded.single_pad_ge_free h.premium 3 F p q
    (by simp) (h.inventory.low 3) hB h.free
  have hh := h.mixedB
  have hFp : F ≠ p := h.inventory.base_ne_low 2 3
  rw [hB,value_physical_pair w 3 hFp] at hh
  linarith

/-- The indispensable complementary source bank is forced by the actual
direct opposite-path turnover; it is not inferred from a maximum raw mark. -/
theorem WeakNonsourceConfig.s_buys_dy
    (h : WeakNonsourceConfig w priority C D F G x y t p q X) :
    w 0 D + w 0 y ≤ value w 0 (X 0) := by
  classical
  by_contra! hbad
  let Y : Agent → Finset Good := ![{D,y},X 3,X 2,{C,x,q}]
  have stock : PartialCoreState {C,D,F,G} Y ∧ physicalLoad Y ≤ 8 := by
    rcases h.ends with he | he
    · let e : Agent → Agent := ![1,3,2,0]
      let K : Agent → Finset (Fin 5) := ![{1},∅,{3},{0,4}]
      have hb : Function.Bijective e := by decide
      have hd : ∀ i j, i ≠ j → Disjoint (K i) (K j) := by decide
      have hY : Y = scalarLayoutBy (![C,D,F,G] : Agent → Good)
          (![x,y,t,p,q] : Fin 5 → Good) e K := by
        funext i
        fin_cases i <;> simp [Y,he.1,he.2,scalarLayoutBy,e,K]
      rw [hY]
      exact ⟨h.inventory.layoutBy e hb K hd,by rw [h.inventory.layoutBy_load e hb K]; decide⟩
    · let e : Agent → Agent := ![1,2,3,0]
      let K : Agent → Finset (Fin 5) := ![{1},{3},∅,{0,4}]
      have hb : Function.Bijective e := by decide
      have hd : ∀ i j, i ≠ j → Disjoint (K i) (K j) := by decide
      have hY : Y = scalarLayoutBy (![C,D,F,G] : Agent → Good)
          (![x,y,t,p,q] : Fin 5 → Good) e K := by
        funext i
        fin_cases i <;> simp [Y,he.1,he.2,scalarLayoutBy,e,K]
      rw [hY]
      exact ⟨h.inventory.layoutBy e hb K hd,by rw [h.inventory.layoutBy_load e hb K]; decide⟩
  have hheads (j : Agent) : OldPaidHeads w X (Y j) := by
    fin_cases j
    · intro i g hg
      exact opposite_pair_heads w i D y (h.inventory.base_ne_low 1 1) _
        (h.premium i D (by simp) y (h.inventory.low 1)) (h.rawD i) g hg
    · exact fun i g hg => h.maximum.efx i 3 g hg
    · exact fun i g hg => h.maximum.efx i 2 g hg
    · exact h.headsW
  have hgains (i : Agent) : value w i (X i) ≤ value w i (Y i) := by
    fin_cases i
    · have hDy : D ≠ y := h.inventory.base_ne_low 1 1
      simpa [Y,value,hDy] using hbad.le
    · exact h.arrowT.le
    · simp [Y]
    · simpa [Y,h.valueW 3] using h.mixedB.le
  have hstrict : value w 3 (X 3) < value w 3 (Y 3) := by
    simpa [Y,h.valueW 3] using h.mixedB
  exact h.bounded.no_strict_receipt stock.1 (literalEFX_of_old_paid_packets w X Y hheads hgains)
    stock.2 hgains ⟨3,hstrict⟩

end Pro22TwoClans
