import Pro22TwoClans.HardNonsourceThin

/-!
# Elimination of simultaneous hard nonsource endpoints

After the thin trial fixes the earlier marked endpoint and exposes the
bare row's F price, keep the other source packet intact or offer an
actual physical over-budget head of its double.  Every trial is a
literal partial one-core allocation and is restored only by the proved
same-route restoration theorem.

                                         
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

variable {w : Valuation} {priority : Equiv.Perm Agent}
  {C D F G x y t p q : Good} {X : Agent → Finset Good} {swapTargets : Bool}

theorem HardNonsourceConfig.no_bare_F_if_old_source_heads
    (h : HardNonsourceConfig w priority C D F G x y t p q X swapTargets)
    (hP : ∀ g, g ∈ X (if swapTargets then 1 else 0) →
      value w 3 ((X (if swapTargets then 1 else 0)).erase g) ≤ w 3 F) : False := by
  classical
  let r : Agent := if swapTargets then 1 else 0
  let c := hardMarkedTarget swapTargets C D
  let P : Finset Good := X r
  let Q : Finset Good := {c,q}
  let Y : Agent → Finset Good :=
    if swapTargets then ![{G},P,Q,{F}] else ![P,{G},Q,{F}]
  have hcq : c ≠ q := by
    cases swapTargets
    · exact h.old.inventory.base_ne_low 1 4
    · exact h.old.inventory.base_ne_low 0 4
  have stock : PartialCoreState {C,D,F,G} Y ∧ physicalLoad Y ≤ 8 := by
    cases swapTargets
    · let e : Agent → Agent := ![0,3,1,2]
      let K : Agent → Finset (Fin 5) := ![{0,1},∅,{4},∅]
      have hb : Function.Bijective e := by decide
      have hd : ∀ i j, i ≠ j → Disjoint (K i) (K j) := by decide
      have he : Y = scalarLayoutBy (![C,D,F,G] : Agent → Good)
          (![x,y,t,p,q] : Fin 5 → Good) e K := by
        funext i
        fin_cases i <;> simp [Y,P,Q,c,r,hardMarkedTarget,h.old.shape,scalarLayoutBy,e,K,Equiv.swap_apply_def]
      rw [he]
      exact ⟨h.old.inventory.layoutBy e hb K hd,
        by rw [h.old.inventory.layoutBy_load e hb K]; decide⟩
    · let e : Agent → Agent := ![3,1,0,2]
      let K : Agent → Finset (Fin 5) := ![∅,{2},{4},∅]
      have hb : Function.Bijective e := by decide
      have hd : ∀ i j, i ≠ j → Disjoint (K i) (K j) := by decide
      have he : Y = scalarLayoutBy (![C,D,F,G] : Agent → Good)
          (![x,y,t,p,q] : Fin 5 → Good) e K := by
        funext i
        fin_cases i <;> simp [Y,P,Q,c,r,hardMarkedTarget,h.old.shape,scalarLayoutBy,e,K,Equiv.swap_apply_def]
      rw [he]
      exact ⟨h.old.inventory.layoutBy e hb K hd,
        by rw [h.old.inventory.layoutBy_load e hb K]; decide⟩
  have hgains (i : Agent) (hi : i ≠ 3) : value w i (X i) ≤ value w i (Y i) := by
    fin_cases i
    · cases swapTargets
      · simp [Y,P,r]
      · simpa [Y,h.old.shape] using h.arcs.2.le
    · cases swapTargets
      · simpa [Y,h.old.shape] using h.arcs.2.le
      · simp [Y,P,r]
    · have hh := h.marked.le
      cases swapTargets <;> simpa [Y,Q,value,hcq,c] using hh
    · exact False.elim (hi rfl)
  have hPheads (i : Agent) (g : Good) (hg : g ∈ P) :
      value w i (P.erase g) ≤ value w i (Y i) := by
    by_cases hi : i = 3
    · subst i
      have hh := hP g hg
      change value w 3 (P.erase g)≤w 3 F at hh
      cases swapTargets <;> simpa [Y,value] using hh
    · exact (h.old.maximum.efx i r g hg).trans (hgains i hi)
  have hQheads (i : Agent) (g : Good) (hg : g ∈ Q) :
      value w i (Q.erase g) ≤ value w i (Y i) := by
    have hcB : c ∈ ({C,D,F,G} : Finset Good) := by
      cases swapTargets <;> simp [c,hardMarkedTarget]
    apply opposite_pair_heads w i c q hcq _
      (h.old.premium i c hcB q (h.old.inventory.low 4)) _ g hg
    by_cases hi : i = 3
    · subst i
      have hh : w 3 c ≤ w 3 F := h.bare_price_order.le.trans h.bare_target_lt_F.le
      cases swapTargets <;> simpa [Y,value] using hh
    · have hh : w i c ≤ value w i (X i) := by
        cases swapTargets
        · exact h.old.rawD i
        · exact h.old.rawC i
      exact hh.trans (hgains i hi)
  have hblocks (j : Agent) : Y j = P ∨ Y j = Q ∨ Y j = {F} ∨ Y j = {G} := by
    cases swapTargets <;> fin_cases j <;> simp [Y]
  have hE := two_packets_two_bare_literalEFX w h.old.nonnegative P Q F G Y hblocks hPheads hQheads
  apply h.old.maximum.no_gain_before_later_loss h.old.nonnegative h.old.premium
    Y stock.1 hE stock.2 2 3 h.marked_precedes_bare hgains
  have hh := h.marked
  cases swapTargets <;> simpa [Y,Q,value,hcq,c] using hh

/-- In the remaining D-at-I, C-at-J orientation, an actual old C head
above F pays every exposed raw invoice after dropping the other low. -/
theorem HardNonsourceConfig.no_C_native_head_trial
    (h : HardNonsourceConfig w priority C D F G x y t p q X false)
    (k : Fin 5) (hk : k = 0 ∨ k = 1)
    (hF : w 3 F < w 3 C + w 3 ((![x,y,t,p,q] : Fin 5 → Good) k)) : False := by
  classical
  let z := (![x,y,t,p,q] : Fin 5 → Good) k
  let Y : Agent → Finset Good := ![{F,p},{G},{D,q},{C,z}]
  let e : Agent → Agent := ![2,3,1,0]
  let K : Agent → Finset (Fin 5) := ![{3},∅,{4},{k}]
  have hb : Function.Bijective e := by decide
  have hd : ∀ i j, i ≠ j → Disjoint (K i) (K j) := by
    rcases hk with rfl | rfl <;> decide
  have he : Y = scalarLayoutBy (![C,D,F,G] : Agent → Good)
      (![x,y,t,p,q] : Fin 5 → Good) e K := by
    funext i
    fin_cases i <;> simp [Y,z,scalarLayoutBy,e,K,Equiv.swap_apply_def]
  have hs : PartialCoreState {C,D,F,G} Y := by
    rw [he]
    exact h.old.inventory.layoutBy e hb K hd
  have hl : physicalLoad Y ≤ 8 := by
    rw [he,h.old.inventory.layoutBy_load e hb K]
    rcases hk with rfl | rfl <;> decide
  have hCz : C ≠ z := h.old.inventory.base_ne_low 0 k
  have hDq : D ≠ q := h.old.inventory.base_ne_low 1 4
  have hFp : F ≠ p := h.old.inventory.base_ne_low 2 3
  have hgains (i : Agent) (hi : i ≠ 3) : value w i (X i) ≤ value w i (Y i) := by
    fin_cases i
    · simpa [Y,h.old.shape] using h.arcs.1.le
    · simpa [Y,h.old.shape] using h.arcs.2.le
    · simpa [Y,value,hDq,hardMarkedTarget] using h.marked.le
    · exact False.elim (hi rfl)
  have hheads (j : Agent) : OldPaidHeads w X (Y j) := by
    fin_cases j
    · intro i g hg
      have hh := h.old.maximum.efx i 2 g (by simpa [Y,h.old.shape] using hg)
      simpa [Y,h.old.shape] using hh
    · intro i g hg
      have hh := h.old.maximum.efx i 3 g (by simpa [Y,h.old.shape] using hg)
      simpa [Y,h.old.shape] using hh
    · exact h.old.raw_pair_heads D (Or.inr (Or.inl rfl)) 4
    · exact h.old.raw_pair_heads C (Or.inl rfl) k
  have hprice : value w 3 (Y 3) = w 3 C + w 3 z := by simp [Y,value,hCz]
  have hlate (j : Agent) (g : Good) (hg : g ∈ Y j) :
      value w 3 ((Y j).erase g) ≤ value w 3 (Y 3) := by
    fin_cases j
    · apply opposite_pair_heads w 3 F p hFp _
        (h.old.premium 3 F (by simp) p (h.old.inventory.low 3)) _ g hg
      rw [hprice]
      exact hF.le
    · have heq : g = G := Finset.mem_singleton.mp hg
      subst g
      simpa [Y,value] using value_nonnegative w h.old.nonnegative 3 (Y 3)
    · apply opposite_pair_heads w 3 D q hDq _
        (h.old.premium 3 D (by simp) q (h.old.inventory.low 4)) _ g hg
      rw [hprice]
      have hh : w 3 D < w 3 C := h.bare_price_order
      linarith [h.old.nonnegative 3 z]
    · exact value_erase_le w h.old.nonnegative 3 (Y 3) g hg
  have hE := literalEFX_of_old_paid_packets_except w X Y 3 hheads hgains hlate
  apply h.old.maximum.no_gain_before_later_loss h.old.nonnegative h.old.premium
    Y hs hE hl 2 3 h.marked_precedes_bare hgains
  simpa [Y,value,hDq,hardMarkedTarget] using h.marked

/-- Both strict raw veto endpoints cannot be nonsources at the selected
maximum.  This covers either target orientation and any preselected
priority order, including rows earlier than both endpoints. -/
theorem no_simultaneous_hard_nonsources
    (h : HardNonsourceConfig w priority C D F G x y t p q X swapTargets) : False := by
  cases swapTargets
  · by_cases hx : w 3 C + w 3 x ≤ w 3 F
    · by_cases hy : w 3 C + w 3 y ≤ w 3 F
      · apply h.no_bare_F_if_old_source_heads
        intro g hg
        have hh := opposite_triple_heads w 3 C x y (h.old.inventory.base_ne_low 0 0)
          (h.old.inventory.base_ne_low 0 1) (h.old.inventory.low_ne 0 1 (by decide)) _
          (h.old.premium 3 C (by simp) y (h.old.inventory.low 1)) hx hy g
          (by simpa [h.old.shape] using hg)
        simpa [h.old.shape] using hh
      · exact h.no_C_native_head_trial 1 (Or.inr rfl) (lt_of_not_ge hy)
    · exact h.no_C_native_head_trial 0 (Or.inl rfl) (lt_of_not_ge hx)
  · apply h.no_bare_F_if_old_source_heads
    intro g hg
    have hh := opposite_pair_heads w 3 D t (h.old.inventory.base_ne_low 1 2) _
      (h.old.premium 3 D (by simp) t (h.old.inventory.low 2)) h.bare_target_lt_F.le g
      (by simpa [h.old.shape] using hg)
    simpa [h.old.shape] using hh

end Pro22TwoClans
