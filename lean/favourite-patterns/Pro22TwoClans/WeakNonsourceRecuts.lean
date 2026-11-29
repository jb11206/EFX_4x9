import Pro22TwoClans.WeakNonsourceResidual

/-!
# Fixed-priority weak-C opposite-nonsource recuts

The three thin trials and the crossed double trial are literal physical
allocations.  They use the proved restoration only when fewer than four
low labels remain assigned.  No unfinished scalar theorem is assumed.

                                         
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

variable {w : Valuation} {priority : Equiv.Perm Agent}
  {C D F G x y t p q : Good} {X : Agent → Finset Good}

/-- A receives D+q before B can lose on the exposed C+z pair. -/
theorem WeakNonsourceConfig.no_cross_pair_trial
    (h : WeakNonsourceConfig w priority C D F G x y t p q X)
    (horder : priority.symm 2 < priority.symm 3)
    (k : Fin 5) (hk : k = 0 ∨ k = 1)
    (hD : w 3 D ≤ w 3 C + w 3 ((![x,y,t,p,q] : Fin 5 → Good) k))
    (hF : w 3 F ≤ w 3 C + w 3 ((![x,y,t,p,q] : Fin 5 → Good) k)) : False := by
  classical
  let z := (![x,y,t,p,q] : Fin 5 → Good) k
  let W : Finset Good := {D,q}
  let Z : Finset Good := {C,z}
  let Y : Agent → Finset Good := ![X 2,X 3,W,Z]
  have hCz : C ≠ z := h.inventory.base_ne_low 0 k
  have hDq : D ≠ q := h.inventory.base_ne_low 1 4
  have hFp : F ≠ p := h.inventory.base_ne_low 2 3
  have stock : PartialCoreState {C,D,F,G} Y ∧ physicalLoad Y ≤ 8 := by
    rcases h.ends with he | he
    · let e : Agent → Agent := ![2,3,1,0]
      let K : Agent → Finset (Fin 5) := ![{3},∅,{4},{k}]
      have hb : Function.Bijective e := by decide
      have hd : ∀ i j, i ≠ j → Disjoint (K i) (K j) := by
        rcases hk with rfl | rfl <;> decide
      have hY : Y = scalarLayoutBy (![C,D,F,G] : Agent → Good)
          (![x,y,t,p,q] : Fin 5 → Good) e K := by
        funext i
        fin_cases i <;> simp [Y,W,Z,z,he.1,he.2,scalarLayoutBy,e,K]
      rw [hY]
      refine ⟨h.inventory.layoutBy e hb K hd,?_⟩
      rw [h.inventory.layoutBy_load e hb K]
      rcases hk with rfl | rfl <;> decide
    · let e : Agent → Agent := ![3,2,1,0]
      let K : Agent → Finset (Fin 5) := ![∅,{3},{4},{k}]
      have hb : Function.Bijective e := by decide
      have hd : ∀ i j, i ≠ j → Disjoint (K i) (K j) := by
        rcases hk with rfl | rfl <;> decide
      have hY : Y = scalarLayoutBy (![C,D,F,G] : Agent → Good)
          (![x,y,t,p,q] : Fin 5 → Good) e K := by
        funext i
        fin_cases i <;> simp [Y,W,Z,z,he.1,he.2,scalarLayoutBy,e,K]
      rw [hY]
      refine ⟨h.inventory.layoutBy e hb K hd,?_⟩
      rw [h.inventory.layoutBy_load e hb K]
      rcases hk with rfl | rfl <;> decide
  have hZvalue (i : Agent) : value w i Z = w i C + w i z := by
    simp [Z,value,hCz]
  have hgains (i : Agent) (hi : i ≠ 3) : value w i (X i) ≤ value w i (Y i) := by
    fin_cases i
    · exact h.arrowS.le
    · exact h.arrowT.le
    · simpa [Y,W,value,hDq] using h.hardA.le
    · exact False.elim (hi rfl)
  have hDpay (i : Agent) : w i D ≤ value w i (Y i) := by
    by_cases hi : i = 3
    · subst i
      simpa [Y,hZvalue] using hD
    · exact (h.rawD i).trans (hgains i hi)
  have hCpay (i : Agent) : w i C ≤ value w i (Y i) := by
    by_cases hi : i = 3
    · subst i
      change w 3 C ≤ value w 3 Z
      rw [hZvalue]
      linarith [h.nonnegative 3 z]
    · exact (h.rawC i).trans (hgains i hi)
  have hFpay (i : Agent) : w i F ≤ value w i (Y i) := by
    by_cases hi : i = 3
    · subst i
      simpa [Y,hZvalue] using hF
    · exact (h.rawF i).trans (hgains i hi)
  have hblocks (j : Agent) : Y j = W ∨ Y j = Z ∨ Y j = {F,p} ∨ Y j = {G} := by
    fin_cases j
    · rcases h.ends with he | he
      · exact Or.inr (Or.inr (Or.inl he.1))
      · exact Or.inr (Or.inr (Or.inr he.1))
    · rcases h.ends with he | he
      · exact Or.inr (Or.inr (Or.inr he.2))
      · exact Or.inr (Or.inr (Or.inl he.2))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  have hE : LiteralEFX w Y := opposite_four_packets w h.nonnegative W Z F p G hFp
    (fun i => h.premium i F (by simp) p (h.inventory.low 3)) Y hblocks
    (fun i => opposite_pair_heads w i D q hDq _
      (h.premium i D (by simp) q (h.inventory.low 4)) (hDpay i))
    (fun i => opposite_pair_heads w i C z hCz _
      (h.premium i C (by simp) z (h.inventory.low k)) (hCpay i)) hFpay
  apply h.maximum.no_gain_before_later_loss h.nonnegative h.premium Y stock.1 hE stock.2
    2 3 horder hgains
  simpa [Y,W,value,hDq] using h.hardA

/-- When B is bare, remove the old F pad and leave S's original double
unchanged; the only new invoice to B is the D core. -/
theorem WeakNonsourceConfig.no_keep_source_double_trial
    (h : WeakNonsourceConfig w priority C D F G x y t p q X)
    (horder : priority.symm 2 < priority.symm 3)
    (hB : X 3 = {G})
    (hCx : w 3 C + w 3 x ≤ w 3 F)
    (hCy : w 3 C + w 3 y ≤ w 3 F) : False := by
  classical
  let P : Finset Good := {C,x,y}
  let Q : Finset Good := {D,q}
  let Y : Agent → Finset Good := ![P,{G},Q,{F}]
  let e : Agent → Agent := ![0,3,1,2]
  let K : Agent → Finset (Fin 5) := ![{0,1},∅,{4},∅]
  have hb : Function.Bijective e := by decide
  have hd : ∀ i j, i ≠ j → Disjoint (K i) (K j) := by decide
  have hY : Y = scalarLayoutBy (![C,D,F,G] : Agent → Good)
      (![x,y,t,p,q] : Fin 5 → Good) e K := by
    funext i
    fin_cases i <;> simp [Y,P,Q,scalarLayoutBy,e,K]
  have hs : PartialCoreState {C,D,F,G} Y := by
    rw [hY]
    exact h.inventory.layoutBy e hb K hd
  have hl : physicalLoad Y ≤ 8 := by
    rw [hY,h.inventory.layoutBy_load e hb K]
    decide
  have hDq : D ≠ q := h.inventory.base_ne_low 1 4
  have hgains (i : Agent) (hi : i ≠ 3) : value w i (X i) ≤ value w i (Y i) := by
    fin_cases i
    · simp [Y,P,← h.source0]
    · simpa [Y,hB] using h.arrowT.le
    · simpa [Y,Q,value,hDq] using h.hardA.le
    · exact False.elim (hi rfl)
  have hPheads (i : Agent) (g : Good) (hg : g ∈ P) :
      value w i (P.erase g) ≤ value w i (Y i) := by
    by_cases hi : i = 3
    · subst i
      have hh := opposite_triple_heads w 3 C x y (h.inventory.base_ne_low 0 0)
        (h.inventory.base_ne_low 0 1) (h.inventory.low_ne 0 1 (by decide)) _
        (h.premium 3 C (by simp) y (h.inventory.low 1)) hCx hCy g hg
      simpa [Y,value] using hh
    · have hh := h.maximum.efx i 0 g (by simpa [h.source0,P] using hg)
      have hold : value w i (P.erase g) ≤ value w i (X i) := by
        simpa [h.source0,P] using hh
      exact hold.trans (hgains i hi)
  have hQheads (i : Agent) (g : Good) (hg : g ∈ Q) :
      value w i (Q.erase g) ≤ value w i (Y i) := by
    apply opposite_pair_heads w i D q hDq _
      (h.premium i D (by simp) q (h.inventory.low 4)) _ g hg
    by_cases hi : i = 3
    · subst i
      have hh : w 3 D ≤ w 3 F := h.cx_gt_d_at_B.le.trans hCx
      simpa [Y,value] using hh
    · exact (h.rawD i).trans (hgains i hi)
  have hblocks (j : Agent) : Y j = P ∨ Y j = Q ∨ Y j = {F} ∨ Y j = {G} := by
    fin_cases j <;> simp [Y]
  have hE := two_packets_two_bare_literalEFX w h.nonnegative P Q F G Y hblocks hPheads hQheads
  apply h.maximum.no_gain_before_later_loss h.nonnegative h.premium Y hs hE hl
    2 3 horder hgains
  simpa [Y,Q,value,hDq] using h.hardA

/-- If A precedes B, one of the physical thin trials strictly improves A
without reducing an earlier row. -/
theorem WeakNonsourceConfig.not_A_before_B
    (h : WeakNonsourceConfig w priority C D F G x y t p q X)
    (horder : priority.symm 2 < priority.symm 3) : False := by
  by_cases hF : w 3 F ≤ w 3 C + w 3 x
  · exact h.no_cross_pair_trial horder 0 (Or.inl rfl) h.cx_gt_d_at_B.le hF
  have hA : X 2 = {F,p} ∧ X 3 = {G} := by
    rcases h.ends with he | he
    · exact he
    · exact False.elim (hF (h.marked_B_cx_gt_f he.2).le)
  by_cases hCy : w 3 C + w 3 y ≤ w 3 F
  · exact h.no_keep_source_double_trial horder hA.2 (le_of_not_ge hF) hCy
  have hD : w 3 D ≤ w 3 C + w 3 y := by
    linarith [h.cx_gt_d_at_B,lt_of_not_ge hF,lt_of_not_ge hCy]
  exact h.no_cross_pair_trial horder 1 (Or.inr rfl) hD (le_of_not_ge hCy)

/-- Cross the double to the earlier B; the later A is allowed to keep
only D plus its physically chosen maximum of y,t. -/
theorem WeakNonsourceConfig.no_cross_double_trial
    (h : WeakNonsourceConfig w priority C D F G x y t p q X)
    (horder : priority.symm 3 < priority.symm 2)
    (k : Fin 5) (hk : k = 1 ∨ k = 2)
    (hK : w 2 C + max (w 2 x) (w 2 q) ≤
      w 2 D + w 2 ((![x,y,t,p,q] : Fin 5 → Good) k))
    (hF : w 2 F ≤ w 2 D + w 2 ((![x,y,t,p,q] : Fin 5 → Good) k)) : False := by
  classical
  let z := (![x,y,t,p,q] : Fin 5 → Good) k
  let W : Finset Good := {C,x,q}
  let Z : Finset Good := {D,z}
  let Y : Agent → Finset Good := ![X 2,X 3,Z,W]
  have hDz : D ≠ z := h.inventory.base_ne_low 1 k
  have hFp : F ≠ p := h.inventory.base_ne_low 2 3
  have stock : PartialCoreState {C,D,F,G} Y ∧ physicalLoad Y ≤ 8 := by
    rcases h.ends with he | he
    · let e : Agent → Agent := ![2,3,1,0]
      let K : Agent → Finset (Fin 5) := ![{3},∅,{k},{0,4}]
      have hb : Function.Bijective e := by decide
      have hd : ∀ i j, i ≠ j → Disjoint (K i) (K j) := by
        rcases hk with rfl | rfl <;> decide
      have hY : Y = scalarLayoutBy (![C,D,F,G] : Agent → Good)
          (![x,y,t,p,q] : Fin 5 → Good) e K := by
        funext i
        fin_cases i <;> simp [Y,W,Z,z,he.1,he.2,scalarLayoutBy,e,K]
      rw [hY]
      refine ⟨h.inventory.layoutBy e hb K hd,?_⟩
      rw [h.inventory.layoutBy_load e hb K]
      rcases hk with rfl | rfl <;> decide
    · let e : Agent → Agent := ![3,2,1,0]
      let K : Agent → Finset (Fin 5) := ![∅,{3},{k},{0,4}]
      have hb : Function.Bijective e := by decide
      have hd : ∀ i j, i ≠ j → Disjoint (K i) (K j) := by
        rcases hk with rfl | rfl <;> decide
      have hY : Y = scalarLayoutBy (![C,D,F,G] : Agent → Good)
          (![x,y,t,p,q] : Fin 5 → Good) e K := by
        funext i
        fin_cases i <;> simp [Y,W,Z,z,he.1,he.2,scalarLayoutBy,e,K]
      rw [hY]
      refine ⟨h.inventory.layoutBy e hb K hd,?_⟩
      rw [h.inventory.layoutBy_load e hb K]
      rcases hk with rfl | rfl <;> decide
  have hZvalue (i : Agent) : value w i Z = w i D + w i z := by simp [Z,value,hDz]
  have hgains (i : Agent) (hi : i ≠ 2) : value w i (X i) ≤ value w i (Y i) := by
    fin_cases i
    · exact h.arrowS.le
    · exact h.arrowT.le
    · exact False.elim (hi rfl)
    · simpa [Y,W,h.valueW 3] using h.mixedB.le
  have hWheads (i : Agent) (g : Good) (hg : g ∈ W) :
      value w i (W.erase g) ≤ value w i (Y i) := by
    by_cases hi : i = 2
    · subst i
      apply opposite_triple_heads w 2 C x q (h.inventory.base_ne_low 0 0)
        (h.inventory.base_ne_low 0 4) (h.inventory.low_ne 0 4 (by decide)) _
        (h.premium 2 C (by simp) q (h.inventory.low 4)) _ _ g hg
      · change w 2 C + w 2 x ≤ value w 2 Z
        rw [hZvalue]
        change _ ≤ w 2 D + w 2 (![x,y,t,p,q] k)
        linarith only [le_max_left (w 2 x) (w 2 q),hK]
      · change w 2 C + w 2 q ≤ value w 2 Z
        rw [hZvalue]
        change _ ≤ w 2 D + w 2 (![x,y,t,p,q] k)
        linarith only [le_max_right (w 2 x) (w 2 q),hK]
    · exact (h.headsW i g hg).trans (hgains i hi)
  have hZheads (i : Agent) (g : Good) (hg : g ∈ Z) :
      value w i (Z.erase g) ≤ value w i (Y i) := by
    apply opposite_pair_heads w i D z hDz _
      (h.premium i D (by simp) z (h.inventory.low k)) _ g hg
    by_cases hi : i = 2
    · subst i
      change w 2 D ≤ value w 2 Z
      rw [hZvalue]
      linarith [h.nonnegative 2 z]
    · exact (h.rawD i).trans (hgains i hi)
  have hFpay (i : Agent) : w i F ≤ value w i (Y i) := by
    by_cases hi : i = 2
    · subst i
      simpa [Y,hZvalue] using hF
    · exact (h.rawF i).trans (hgains i hi)
  have hblocks (j : Agent) : Y j = W ∨ Y j = Z ∨ Y j = {F,p} ∨ Y j = {G} := by
    fin_cases j
    · rcases h.ends with he | he
      · exact Or.inr (Or.inr (Or.inl he.1))
      · exact Or.inr (Or.inr (Or.inr he.1))
    · rcases h.ends with he | he
      · exact Or.inr (Or.inr (Or.inr he.2))
      · exact Or.inr (Or.inr (Or.inl he.2))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
  have hE := opposite_four_packets w h.nonnegative W Z F p G hFp
    (fun i => h.premium i F (by simp) p (h.inventory.low 3)) Y hblocks hWheads hZheads hFpay
  apply h.maximum.no_gain_before_later_loss h.nonnegative h.premium Y stock.1 hE stock.2
    3 2 horder hgains
  simpa [Y,W,h.valueW 3] using h.mixedB

/-- In the bare-A orientation, a sufficiently large exposed F price
lets B keep the whole new C-double while A receives bare F. -/
theorem WeakNonsourceConfig.no_bare_F_trial
    (h : WeakNonsourceConfig w priority C D F G x y t p q X)
    (horder : priority.symm 3 < priority.symm 2)
    (hA : X 2 = {G})
    (hK : w 2 C + max (w 2 x) (w 2 q) ≤ w 2 F)
    (hD : w 2 D ≤ w 2 F) : False := by
  classical
  let P : Finset Good := {C,x,q}
  let Q : Finset Good := {D,t}
  let Y : Agent → Finset Good := ![{G},Q,{F},P]
  let e : Agent → Agent := ![3,1,2,0]
  let K : Agent → Finset (Fin 5) := ![∅,{2},∅,{0,4}]
  have hb : Function.Bijective e := by decide
  have hd : ∀ i j, i ≠ j → Disjoint (K i) (K j) := by decide
  have hY : Y = scalarLayoutBy (![C,D,F,G] : Agent → Good)
      (![x,y,t,p,q] : Fin 5 → Good) e K := by
    funext i
    fin_cases i <;> simp [Y,P,Q,scalarLayoutBy,e,K]
  have hs : PartialCoreState {C,D,F,G} Y := by
    rw [hY]
    exact h.inventory.layoutBy e hb K hd
  have hl : physicalLoad Y ≤ 8 := by
    rw [hY,h.inventory.layoutBy_load e hb K]
    decide
  have hgains (i : Agent) (hi : i ≠ 2) : value w i (X i) ≤ value w i (Y i) := by
    fin_cases i
    · simpa [Y,hA] using h.arrowS.le
    · simp [Y,Q,← h.source1]
    · exact False.elim (hi rfl)
    · simpa [Y,P,h.valueW 3] using h.mixedB.le
  have hPheads (i : Agent) (g : Good) (hg : g ∈ P) :
      value w i (P.erase g) ≤ value w i (Y i) := by
    by_cases hi : i = 2
    · subst i
      have hh := opposite_triple_heads w 2 C x q (h.inventory.base_ne_low 0 0)
        (h.inventory.base_ne_low 0 4) (h.inventory.low_ne 0 4 (by decide)) (w 2 F)
        (h.premium 2 C (by simp) q (h.inventory.low 4))
        (by linarith only [le_max_left (w 2 x) (w 2 q),hK])
        (by linarith only [le_max_right (w 2 x) (w 2 q),hK]) g hg
      simpa [Y,value] using hh
    · exact (h.headsW i g hg).trans (hgains i hi)
  have hQheads (i : Agent) (g : Good) (hg : g ∈ Q) :
      value w i (Q.erase g) ≤ value w i (Y i) := by
    apply opposite_pair_heads w i D t (h.inventory.base_ne_low 1 2) _
      (h.premium i D (by simp) t (h.inventory.low 2)) _ g hg
    by_cases hi : i = 2
    · subst i
      simpa [Y,value] using hD
    · exact (h.rawD i).trans (hgains i hi)
  have hblocks (j : Agent) : Y j = P ∨ Y j = Q ∨ Y j = {F} ∨ Y j = {G} := by
    fin_cases j <;> simp [Y]
  have hE := two_packets_two_bare_literalEFX w h.nonnegative P Q F G Y hblocks hPheads hQheads
  apply h.maximum.no_gain_before_later_loss h.nonnegative h.premium Y hs hE hl
    3 2 horder hgains
  simpa [Y,P,h.valueW 3] using h.mixedB

end Pro22TwoClans
