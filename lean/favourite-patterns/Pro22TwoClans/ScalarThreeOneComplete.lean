import Pro22TwoClans.ScalarThreeOneTopology
import Pro22TwoClans.ScalarThreeOneHardCrossComplete
import Pro22TwoClans.ScalarThreeOneHardSoleComplete
import Pro22TwoClans.ScalarThreeOneNoHardCrossComplete
import Pro22TwoClans.ScalarThreeOneSolePaidComplete
import Pro22TwoClans.ScalarThreeOneSoleUnpaidComplete

/-! Entire scalar 3+1 occupancy in the original two-clan route.

All shared-source topologies and both disjoint orientations are included.
Each append failure is an actual physical deletion.  The hard and no-hard
crossed/sole-veto cases call proved finite recuts, with no completion
parameter.  Physical goods, zero-price deletions, and the original tie
order are retained.  UNCHECKED pending pinned Lean replay. -/

set_option maxHeartbeats 8000000
set_option maxRecDepth 4000

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo

/-- Complete every actual disjoint 3+1 market.  The two-clan paid graph
is used only through its proved original-price pair invoices. -/
theorem DisjointScalarClanContext.complete
    {v : Valuation} {native : Agent → Good} {x y : Good} {B : Finset Good}
    {z : Agent → ℝ} {priority : Equiv.Perm Agent} {base : Agent → Good} {low : Fin 5 → Good}
    {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : DisjointScalarClanContext v native x y B z priority base low lower X) :
    ∃ Y, Complete Y ∧ LiteralEFX (coreShift v B z) Y ∧ oneCore B Y := by
  classical
  let w : Valuation := coreShift v B z
  let d : DisjointThreeOneContext w B base low lower X := ⟨h.old,h.graph⟩
  by_cases hD : OldPaidHeads w X (insert (low 4) (X 1))
  · exact h.old.append_complete 1 hD
  obtain ⟨j,hquote,hnotT⟩ := h.old.simple_failed_quote hD
  have hj : j = 0 ∨ j = 3 := by
    by_contra hn
    have hr : j = 1 ∨ j = 2 := by fin_cases j <;> simp_all
    exact hnotT (d.T_reaches j hr)
  have hDright (i : Agent) (hi : i = 1 ∨ i = 2) :
      price w base low i 1 {4} ≤ value w i (X i) :=
    h.old.D_free_paid_on_T i (d.T_reaches i hi)
  by_cases hI : value w 2 (X 2) < price w base low 2 0 {4}
  · by_cases hJ : value w 3 (X 3) < price w base low 3 1 {4}
    · let q : HardCrossContext w B base low lower X := ⟨h.old,hI,hJ⟩
      exact q.complete_of_clans h.clans
    · have hS : value w 0 (X 0) < price w base low 0 1 {4} := by
        rcases hj with rfl | rfl
        · exact hquote
        · exact False.elim (hJ hquote)
      have hsole (i : Agent) (hi : i ≠ 0) : price w base low i 1 {4} ≤ value w i (X i) := by
        fin_cases i
        · exact False.elim (hi rfl)
        · exact hDright 1 (Or.inl rfl)
        · exact hDright 2 (Or.inr rfl)
        · exact le_of_not_gt hJ
      let q : HardSoleContext w B base low lower X := ⟨h.old,hI,hS,hsole,h.graph⟩
      exact q.complete_of_D_original_T_bound (h.hardI_D_original_T_bound hI)
  · have hfree (i : Agent) : price w base low i 0 {4} ≤ value w i (X i) := by
      fin_cases i
      · exact h.old.C_free_self_paid
      · exact h.old.C_free_paid_at_T_of_D_veto j hquote
      · exact le_of_not_gt hI
      · exact h.old.C_free_paid_on_S 3 (d.S_reaches 3 (Or.inr rfl))
    let q : NoHardThreeOneContext w B base low lower X := ⟨d,hfree⟩
    by_cases hJ : value w 3 (X 3) < price w base low 3 1 {4}
    · exact q.complete_crossed_of_clans h.clans hJ
    · have hS : value w 0 (X 0) < price w base low 0 1 {4} := by
        rcases hj with rfl | rfl
        · exact hquote
        · exact False.elim (hJ hquote)
      have hsole (i : Agent) (hi : i ≠ 0) : price w base low i 1 {4} ≤ value w i (X i) := by
        fin_cases i
        · exact False.elim (hi rfl)
        · exact hDright 1 (Or.inl rfl)
        · exact hDright 2 (Or.inr rfl)
        · exact le_of_not_gt hJ
      by_cases hplain : price w base low 3 0 {3} ≤ w 3 (base 3)
      · exact q.complete_sole_S_paid_J hS hsole hplain
      · exact q.complete_sole_S_unpaid_J hS (lt_of_not_ge hplain)

/-- The entire 3+1 occupancy, with original natives and paid-support
geometry retained. No unfinished scalar or opposite-source repair is a
theorem parameter. -/
theorem ScalarThreeOneContext.complete_of_clans
    {v : Valuation} {native : Agent → Good} {x y : Good} {B : Finset Good}
    {z : Agent → ℝ} {priority : Equiv.Perm Agent} {base : Agent → Good} {low : Fin 5 → Good}
    {lower : Agent → ℝ} {X : Agent → Finset Good}
    (old : ScalarThreeOneContext (coreShift v B z) B base low lower X)
    (clans : ScalarClanContext v native x y B z priority X) :
    ∃ Y, Complete Y ∧ LiteralEFX (coreShift v B z) Y ∧ oneCore B Y := by
  rcases old.normalize_of_clans clans with hdone | ⟨e,lower',_,_,h⟩
  · exact hdone
  · apply unpermute_complete_scalar e
    exact h.complete

end Pro22TwoClans
