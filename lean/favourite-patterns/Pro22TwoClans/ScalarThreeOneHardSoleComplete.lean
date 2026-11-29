import Pro22TwoClans.ScalarThreeOneHardSoleSmallFailureAstra

/-!
# Entire hard sole-S 3+1 route under the original paid-pair invoice

The actual two-clan scalar state supplies D+each original ≤ native F
at T: otherwise that pair is disjoint from I's actual paid C+free pair.
The low-T recut below is the pinned manuscript's universal outlet.
When it fails, either small-guard failure forces D+its actual offender
above F at T, contradicting precisely that original-price invoice.
No completion theorem is used as a premise.

                                         
-/

set_option maxHeartbeats 14000000
set_option maxRecDepth 4000

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo

private theorem astraHardSoleRows (i : Agent) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide

private theorem astraHardSoleLows (a : Fin 5) :
    a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by fin_cases a <;> decide

section

variable {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
  {lower : Agent → ℝ} {X : Agent → Finset Good}
variable (h : HardSoleContext w B base low lower X)

include h

/-- Full hard sole-S/disjoint completion in the actual two-clan scope.
The only extra premise is the concrete original D-single price bound;
it is discharged from the retained paid-pair intersection hypothesis. -/
theorem HardSoleContext.complete_of_D_original_T_bound
    (hD : ∀ a ∈ ({0,1,2} : Finset (Fin 5)), price w base low 1 1 {a} ≤ w 1 (base 2)) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  classical
  by_cases hcut : HardSoleLowT w base low
  · exact h.complete_low_T hcut
  have hplain : price w base low 3 0 {3} ≤ w 3 (base 3) := by
    by_contra! hbad
    exact hcut (h.plain_J_forces_low_T hbad)
  have hS : ∀ a ∈ ({0,1,2} : Finset (Fin 5)),
      price w base low 0 0 {3,a} ≤ price w base low 0 1 {4} := by
    intro a ha
    by_contra! hbad
    exact hcut (h.small_failure_low_T hplain hD 0 (Or.inl rfl) a ha (by simpa using hbad))
  have hJ : ∀ a ∈ ({0,1,2} : Finset (Fin 5)),
      price w base low 3 0 {3,a} ≤ w 3 (base 3) := by
    intro a ha
    by_contra! hbad
    exact hcut (h.small_failure_low_T hplain hD 3 (Or.inr rfl) a ha (by simpa using hbad))
  exact (show HardSoleGuards h from ⟨hS,hJ⟩).complete

end

end Pro22TwoClans
