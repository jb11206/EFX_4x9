import Pro22TwoClans.HardEndpointContext

/-!
# Thin simultaneous-hard endpoint recuts

The earlier endpoint keeps its strict desired target pair.  The later
endpoint receives its target core bare; the two old sources receive
their actual next outsider packets.  The only exposed core invoices are
the earlier target and F.  Every deletion is physical.

                                         
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

def hardNonsourceThin (swapTargets earlierMarked : Bool)
    (C D F G p q : Good) : Agent → Finset Good :=
  ![if swapTargets then {G} else {F,p},
    if swapTargets then {F,p} else {G},
    if earlierMarked then {hardMarkedTarget swapTargets C D,q}
      else {hardMarkedTarget swapTargets C D},
    if earlierMarked then {hardBareTarget swapTargets C D}
      else {hardBareTarget swapTargets C D,q}]

variable {w : Valuation} {priority : Equiv.Perm Agent}
  {C D F G x y t p q : Good} {X : Agent → Finset Good} {swapTargets : Bool}

theorem HardNonsourceConfig.no_thin_trial
    (h : HardNonsourceConfig w priority C D F G x y t p q X swapTargets)
    (earlierMarked : Bool)
    (horder : priority.symm (if earlierMarked then (2 : Agent) else 3) <
      priority.symm (if earlierMarked then (3 : Agent) else 2))
    (hF : w (if earlierMarked then 3 else 2) F ≤
      w (if earlierMarked then 3 else 2)
        (if earlierMarked then hardBareTarget swapTargets C D else hardMarkedTarget swapTargets C D)) :
    False := by
  classical
  let winner : Agent := if earlierMarked then 2 else 3
  let later : Agent := if earlierMarked then 3 else 2
  let T := if earlierMarked then hardMarkedTarget swapTargets C D else hardBareTarget swapTargets C D
  let U := if earlierMarked then hardBareTarget swapTargets C D else hardMarkedTarget swapTargets C D
  let W : Finset Good := {T,q}
  let Z : Finset Good := {U}
  let Y := hardNonsourceThin swapTargets earlierMarked C D F G p q
  have hTq : T ≠ q := by
    cases earlierMarked <;> cases swapTargets
    · exact h.old.inventory.base_ne_low 0 4
    · exact h.old.inventory.base_ne_low 1 4
    · exact h.old.inventory.base_ne_low 1 4
    · exact h.old.inventory.base_ne_low 0 4
  have hTB : T ∈ ({C,D,F,G} : Finset Good) := by
    cases earlierMarked <;> cases swapTargets <;> simp [T,hardMarkedTarget,hardBareTarget]
  have hFp : F ≠ p := h.old.inventory.base_ne_low 2 3
  have stock : PartialCoreState {C,D,F,G} Y ∧ physicalLoad Y ≤ 8 := by
    cases swapTargets
    · let e : Agent → Agent := ![2,3,1,0]
      let K : Agent → Finset (Fin 5) :=
        if earlierMarked then ![{3},∅,{4},∅] else ![{3},∅,∅,{4}]
      have hb : Function.Bijective e := by decide
      have hd : ∀ i j, i ≠ j → Disjoint (K i) (K j) := by cases earlierMarked <;> decide
      have he : Y = scalarLayoutBy (![C,D,F,G] : Agent → Good)
          (![x,y,t,p,q] : Fin 5 → Good) e K := by
        funext i
        cases earlierMarked <;> fin_cases i <;>
          simp [Y,hardNonsourceThin,hardMarkedTarget,hardBareTarget,scalarLayoutBy,e,K,Equiv.swap_apply_def]
      rw [he]
      refine ⟨h.old.inventory.layoutBy e hb K hd,?_⟩
      rw [h.old.inventory.layoutBy_load e hb K]
      cases earlierMarked <;> decide
    · let e : Agent → Agent := ![3,2,0,1]
      let K : Agent → Finset (Fin 5) :=
        if earlierMarked then ![∅,{3},{4},∅] else ![∅,{3},∅,{4}]
      have hb : Function.Bijective e := by decide
      have hd : ∀ i j, i ≠ j → Disjoint (K i) (K j) := by cases earlierMarked <;> decide
      have he : Y = scalarLayoutBy (![C,D,F,G] : Agent → Good)
          (![x,y,t,p,q] : Fin 5 → Good) e K := by
        funext i
        cases earlierMarked <;> fin_cases i <;>
          simp [Y,hardNonsourceThin,hardMarkedTarget,hardBareTarget,scalarLayoutBy,e,K,Equiv.swap_apply_def]
      rw [he]
      refine ⟨h.old.inventory.layoutBy e hb K hd,?_⟩
      rw [h.old.inventory.layoutBy_load e hb K]
      cases earlierMarked <;> decide
  have hgains (i : Agent) (hi : i ≠ later) : value w i (X i) ≤ value w i (Y i) := by
    fin_cases i
    · cases swapTargets
      · have hh := h.arcs.1.le
        simpa [Y,hardNonsourceThin,h.old.shape] using hh
      · have hh := h.arcs.2.le
        simpa [Y,hardNonsourceThin,h.old.shape] using hh
    · cases swapTargets
      · have hh := h.arcs.2.le
        simpa [Y,hardNonsourceThin,h.old.shape] using hh
      · have hh := h.arcs.1.le
        simpa [Y,hardNonsourceThin,h.old.shape] using hh
    · cases earlierMarked
      · exact False.elim (hi rfl)
      · have hneq : hardMarkedTarget swapTargets C D ≠ q := hTq
        simpa [Y,hardNonsourceThin,value,hneq] using h.marked.le
    · cases earlierMarked
      · have hneq : hardBareTarget swapTargets C D ≠ q := hTq
        simpa [Y,hardNonsourceThin,value,hneq] using h.bare.le
      · exact False.elim (hi rfl)
  have hlater : value w later (Y later) = w later U := by
    cases earlierMarked <;> simp [later,Y,U,hardNonsourceThin,value]
  have hpayT (i : Agent) : w i T ≤ value w i (Y i) := by
    by_cases hi : i = later
    · subst i
      rw [hlater]
      cases earlierMarked
      · exact h.marked_price_order.1.le
      · exact h.bare_price_order.le
    · have hold : w i T ≤ value w i (X i) := by
        cases earlierMarked <;> cases swapTargets
        · exact h.old.rawC i
        · exact h.old.rawD i
        · exact h.old.rawD i
        · exact h.old.rawC i
      exact hold.trans (hgains i hi)
  have hpayF (i : Agent) : w i F ≤ value w i (Y i) := by
    by_cases hi : i = later
    · subst i
      rw [hlater]
      exact hF
    · exact (h.old.rawF i).trans (hgains i hi)
  have hblocks (i : Agent) : Y i = W ∨ Y i = Z ∨ Y i = {F,p} ∨ Y i = {G} := by
    fin_cases i
    · cases swapTargets <;> simp [Y,W,Z,hardNonsourceThin]
    · cases swapTargets <;> simp [Y,W,Z,hardNonsourceThin]
    · cases earlierMarked <;> simp [Y,W,Z,T,U,hardNonsourceThin]
    · cases earlierMarked <;> simp [Y,W,Z,T,U,hardNonsourceThin]
  have hWheads (i : Agent) := opposite_pair_heads w i T q hTq _
    (h.old.premium i T hTB q (h.old.inventory.low 4)) (hpayT i)
  have hZheads (i : Agent) (g : Good) (hg : g ∈ Z) :
      value w i (Z.erase g) ≤ value w i (Y i) := by
    have he : g = U := Finset.mem_singleton.mp hg
    subst g
    simpa [Z,value] using value_nonnegative w h.old.nonnegative i (Y i)
  have hE := opposite_four_packets w h.old.nonnegative W Z F p G hFp
    (fun i => h.old.premium i F (by simp) p (h.old.inventory.low 3)) Y hblocks
    hWheads hZheads hpayF
  apply h.old.maximum.no_gain_before_later_loss h.old.nonnegative h.old.premium
    Y stock.1 hE stock.2 winner later horder hgains
  cases earlierMarked
  · have hneq : hardBareTarget swapTargets C D ≠ q := hTq
    simpa [winner,Y,hardNonsourceThin,value,hneq] using h.bare
  · have hneq : hardMarkedTarget swapTargets C D ≠ q := hTq
    simpa [winner,Y,hardNonsourceThin,value,hneq] using h.marked

theorem HardNonsourceConfig.marked_precedes_bare
    (h : HardNonsourceConfig w priority C D F G x y t p q X swapTargets) :
    priority.symm (2 : Agent) < priority.symm (3 : Agent) := by
  have hne : priority.symm (2 : Agent) ≠ priority.symm (3 : Agent) := by
    intro he
    have hh := priority.symm.injective he
    norm_num at hh
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt
  · exact False.elim (h.no_thin_trial false hgt h.marked_price_order.2.le)

theorem HardNonsourceConfig.bare_target_lt_F
    (h : HardNonsourceConfig w priority C D F G x y t p q X swapTargets) :
    w 3 (hardBareTarget swapTargets C D) < w 3 F := by
  apply lt_of_not_ge
  intro hh
  exact h.no_thin_trial true h.marked_precedes_bare hh

end Pro22TwoClans
