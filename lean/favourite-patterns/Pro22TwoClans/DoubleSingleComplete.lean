import Pro22TwoClans.HardRootChainComplete

/-!
# Complete double-source/single-source scalar occupancy

This is the full two-source 2+1+1 occupancy of the pinned dominant
scalar proof: weak C, every simultaneous-hard endpoint, direct native
repair, and the preselected peak-first hard root chain are all joined.
The callback-free conclusion is an actual complete scalar allocation.

                                         
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

variable {w : Valuation} {priority : Equiv.Perm Agent}
  {C D F G x y t p q : Good} {X : Agent → Finset Good}

theorem DoubleSingleConfig.T_bare_path
    (h : DoubleSingleConfig w priority C D F G x y t p q X)
    (hr : Relation.ReflTransGen (StrictWholeEnvy w X) 1 3) :
    StrictWholeEnvy w X 1 3 ∨ (StrictWholeEnvy w X 1 2 ∧ StrictWholeEnvy w X 2 3) := by
  let e : Equiv.Perm Agent := Equiv.swap 0 1
  let E := StrictWholeEnvy w X
  let E' : Agent → Agent → Prop := fun i j => E (e i) (e j)
  have hS (i : Agent) : ¬ E' i 0 := by simpa [E',E,e,Equiv.swap_apply_def] using h.sourceT (e i)
  have hT (i : Agent) : ¬ E' i 1 := by simpa [E',E,e,Equiv.swap_apply_def] using h.sourceS (e i)
  have hr' : Relation.ReflTransGen E' 0 3 := by
    apply (scalar_reach_rename_iff E e 0 3).mpr
    simpa [e,E,Equiv.swap_apply_def] using hr
  have hh := two_source_reach_three E' hS hT (by simp [E',E,StrictWholeEnvy]) hr'
  simpa [E',E,e,Equiv.swap_apply_def] using hh

/-- Full normalized two-source double/single component, including all
scalar recuts and every opposite-source repair.  Physical low peaks
are ordered before selecting the maximum.  No same-route theorem is
left as a parameter in this occupancy endpoint. -/
theorem complete_scalar_double_single_source_pattern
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
    (hpeak : PeakFirst (coreShift v {C,D,F,G} z) {x,y,t,p,q} priority) :
    ∃ Y, Complete Y ∧ LiteralEFX (coreShift v {C,D,F,G} z) Y ∧ oneCore {C,D,F,G} Y := by
  classical
  let w := coreShift v {C,D,F,G} z
  by_cases hDpaid : ∀ i, w i D + w i q ≤ value w i (X i)
  · exact h.complete_from_paid_D hDpaid
  have hD : ∃ i, value w i (X i) < w i D + w i q := by
    push_neg at hDpaid
    exact hDpaid
  by_cases hCpaid : ∀ i, w i C + w i q ≤ value w i (X i)
  · exact complete_scalar_weak_C_source_pattern v hn native a b hab hchoice hcardA hcardB
      hstrict hinter C D F G x y t p q hcore z hz priority X h hCpaid
  have hC : ∃ i, value w i (X i) < w i C + w i q := by
    push_neg at hCpaid
    exact hCpaid
  obtain ⟨hRoot,hBare⟩ := h.hard_quotes_force_root_bare hC hD
  rcases h.T_bare_path (h.T_reaches_C_quote 3 hBare) with hDirect | hChain
  · exact False.elim (no_hard_D_root_C_bare_direct v hn native a b hab hchoice hcardA hcardB
      hstrict hinter C D F G x y t p q hcore z hz priority X h hRoot hBare hDirect)
  · exact complete_scalar_hard_root_chain {
      old := h
      hardD := hRoot
      hardC := hBare
      arrowTI := hChain.1
      arrowIJ := hChain.2
      peakFirst := hpeak }

end Pro22TwoClans
