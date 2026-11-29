import Pro22TwoClans.WeakSourceReduction

/-!
# Weak-C source appends and literal veto extraction

All physical deletions from the source quartet and source triple are
checked.  This removes the explicit mixed-veto and D-veto hypotheses
from the complete weak-C double/single endpoint.

                                         
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

variable {w : Valuation} {priority : Equiv.Perm Agent}
  {C D F G x y t p q : Good} {X : Agent → Finset Good}

theorem DoubleSingleConfig.complete_from_paid_append
    (h : DoubleSingleConfig w priority C D F G x y t p q X)
    (s : Agent) (hh : OldPaidHeads w X (insert q (X s))) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore {C,D,F,G} Y := by
  let Y := appendFree X s q
  have hs : PartialCoreState {C,D,F,G} Y := h.maximum.state.append s q h.free
  have hl : physicalLoad Y = 9 := by
    rw [physicalLoad_append X s q (h.free s),h.maximum.load]
  exact ⟨Y,hs.complete hl,
    append_literalEFX_of_old_paid_heads w h.nonnegative X h.maximum.efx s q (h.free s) hh,
    hs.cores⟩

theorem DoubleSingleConfig.complete_from_paid_D
    (h : DoubleSingleConfig w priority C D F G x y t p q X)
    (hh : ∀ i, w i D + w i q ≤ value w i (X i)) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore {C,D,F,G} Y := by
  apply h.complete_from_paid_append 1
  have he : insert q (X 1) = ({D,t,q} : Finset Good) := by
    ext g
    simp [h.shape,or_comm,or_left_comm,or_assoc]
  intro i g hg
  rw [he] at hg ⊢
  exact opposite_triple_heads w i D t q (h.inventory.base_ne_low 1 2)
    (h.inventory.base_ne_low 1 4) (h.inventory.low_ne 2 4 (by decide)) _
    (h.premium i D (by simp) q (h.inventory.low 4)) (h.sourceD i) (hh i) g hg

theorem DoubleSingleConfig.complete_from_paid_C_mixed
    (h : DoubleSingleConfig w priority C D F G x y t p q X)
    (hX : ∀ i, w i C + w i x + w i q ≤ value w i (X i))
    (hY : ∀ i, w i C + w i y + w i q ≤ value w i (X i)) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore {C,D,F,G} Y := by
  apply h.complete_from_paid_append 0
  have hCx : C ≠ x := h.inventory.base_ne_low 0 0
  have hCy : C ≠ y := h.inventory.base_ne_low 0 1
  have hCq : C ≠ q := h.inventory.base_ne_low 0 4
  have hxy : x ≠ y := h.inventory.low_ne 0 1 (by decide)
  have hxq : x ≠ q := h.inventory.low_ne 0 4 (by decide)
  have hyq : y ≠ q := h.inventory.low_ne 1 4 (by decide)
  have ox : X 0=({C,x,y}:Finset Good) := by rw [h.shape]; rfl
  have shape : insert q (X 0) = ({q,C,x,y}:Finset Good) := by rw [ox]
  have cutQ : ({q,C,x,y}:Finset Good).erase q = {C,x,y} := by
    rw [Finset.erase_insert]
    simp [hCq.symm,hxq.symm,hyq.symm]
  have cutC : ({q,C,x,y}:Finset Good).erase C = {q,x,y} := by
    rw [Finset.erase_insert_of_ne hCq.symm,Finset.erase_insert]
    simp [hCx,hCy]
  have cutX : ({q,C,x,y}:Finset Good).erase x = {q,C,y} := by
    rw [Finset.erase_insert_of_ne hxq.symm,Finset.erase_insert_of_ne hCx,Finset.erase_insert]
    simp [hxy]
  have cutY : ({q,C,x,y}:Finset Good).erase y = {q,C,x} := by
    rw [Finset.erase_insert_of_ne hyq.symm,Finset.erase_insert_of_ne hCy,
      Finset.erase_insert_of_ne hxy]
    simp
  intro i g hg
  have hm : g = q ∨ g = C ∨ g = x ∨ g = y := by
    rw [shape] at hg
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hg
  rw [shape]
  rcases hm with he|he|he|he
  · subst g
    rw [cutQ]
    simpa [value,hCx,hCy,hxy,add_assoc] using h.sourceC i
  · subst g
    rw [cutC]
    have hh : w i x + w i y + w i q ≤ value w i (X i) := by
      linarith [h.sourceC i,h.premium i C (by simp) q (h.inventory.low 4)]
    simpa [value,hxy,hxq.symm,hyq.symm,add_assoc,add_comm,add_left_comm] using hh
  · subst g
    rw [cutX]
    simpa [value,hCq.symm,hyq.symm,hCy,add_assoc,add_comm,add_left_comm] using hY i
  · subst g
    rw [cutY]
    simpa [value,hCq.symm,hxq.symm,hCx,add_assoc,add_comm,add_left_comm] using hX i

/-- Relabel only the two occupied physical low slots.  No good is
renamed and the physical tie order is unchanged. -/
theorem DoubleSingleConfig.swap_source_lows
    (h : DoubleSingleConfig w priority C D F G x y t p q X) :
    DoubleSingleConfig w priority C D F G y x t p q X := by
  let e : Equiv.Perm (Fin 5) := Equiv.swap 0 1
  have he : (fun k => (![x,y,t,p,q] : Fin 5 → Good) (e k)) =
      (![y,x,t,p,q] : Fin 5 → Good) := by
    funext k
    fin_cases k <;> simp [e,Equiv.swap_apply_def]
  have hi := h.inventory.permute_lows e
  rw [he] at hi
  exact {
    nonnegative := h.nonnegative
    inventory := hi
    maximum := h.maximum
    shape := by
      rw [h.shape]
      funext i
      fin_cases i
      · change ({C,x,y}:Finset Good)={C,y,x}
        ext g
        simp only [Finset.mem_insert,Finset.mem_singleton]
        tauto
      · rfl
      · rfl
      · rfl
    premium := h.premium
    sourceS := h.sourceS
    sourceT := h.sourceT
    onlySources := h.onlySources
    free := h.free }

/-- The entire weak-C component for this exact source occupancy.  No
append failure, quote witness, path shape, restoration, or scalar
completion theorem is assumed. -/
theorem complete_scalar_weak_C_source_pattern
    (v : Valuation) (hn : Nonnegative v) (native : Agent → Good)
    (a b : Good) (hab : a ≠ b)
    (hchoice : ∀ i, native i = a ∨ native i = b)
    (hcardA : ((Finset.univ : Finset Agent).filter (fun i => native i = a)).card = 2)
    (hcardB : ((Finset.univ : Finset Agent).filter (fun i => native i = b)).card = 2)
    (hstrict : ∀ i g, g ≠ native i → v i g < v i (native i))
    (hinter : ∀ U ∈ paidSupport v native (pureGoods a b),
      ∀ V ∈ paidSupport v native (pureGoods a b), ∃ g, g ∈ U ∧ g ∈ V)
    (C D F G x y t p q : Good)
    (hcore : ∀ i, native i ∈ ({C,D,F,G} : Finset Good))
    (z : Agent → ℝ) (hz : ∀ i, 0 ≤ z i)
    (priority : Equiv.Perm Agent) (X : Agent → Finset Good)
    (h : DoubleSingleConfig (coreShift v {C,D,F,G} z) priority C D F G x y t p q X)
    (hweak : ∀ i, coreShift v {C,D,F,G} z i C + coreShift v {C,D,F,G} z i q ≤
      value (coreShift v {C,D,F,G} z) i (X i)) :
    ∃ Y, Complete Y ∧ LiteralEFX (coreShift v {C,D,F,G} z) Y ∧ oneCore {C,D,F,G} Y := by
  classical
  let w := coreShift v {C,D,F,G} z
  by_cases hD : ∀ i, w i D + w i q ≤ value w i (X i)
  · exact h.complete_from_paid_D hD
  have hD' : ∃ i, value w i (X i) < w i D + w i q := by
    push_neg at hD
    exact hD
  by_cases hx : ∀ i, w i C + w i x + w i q ≤ value w i (X i)
  · by_cases hy : ∀ i, w i C + w i y + w i q ≤ value w i (X i)
    · exact h.complete_from_paid_C_mixed hx hy
    · have hy' : ∃ i, value w i (X i) < w i C + w i y + w i q := by
        push_neg at hy
        exact hy
      exact complete_scalar_weak_C_double_single v hn native a b hab hchoice hcardA hcardB
        hstrict hinter C D F G y x t p q hcore z hz priority X h.swap_source_lows
        hweak hD' hy'
  · have hx' : ∃ i, value w i (X i) < w i C + w i x + w i q := by
      push_neg at hx
      exact hx
    exact complete_scalar_weak_C_double_single v hn native a b hab hchoice hcardA hcardB
      hstrict hinter C D F G x y t p q hcore z hz priority X h hweak hD' hx'

end Pro22TwoClans
