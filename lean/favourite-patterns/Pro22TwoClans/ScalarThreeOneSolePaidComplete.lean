import Pro22TwoClans.ScalarThreeOneSolePaidGuards
import Pro22TwoClans.ScalarThreeOneSolePaidJComplete

/-!
# Entire no-hard sole-S disjoint market with J paying plain C+t

The actual C append either completes directly or supplies a physical
first-depth witness at I.  S's small guards follow from its own-source
reset exclusion.  Both J guard signs have complete literal recuts.
No completion callback remains.  UNCHECKED pending pinned Lean replay.
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo

theorem SolePaidContext.complete
    {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
    {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : SolePaidContext w B base low lower X) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  by_cases hJ : ∀ a ∈ ({0,1,2} : Finset (Fin 5)),
      price w base low 3 0 {3,a} ≤ w 3 (base 3)
  · exact (show SolePaidGuards h from ⟨hJ⟩).complete
  · exact h.complete_J_failure hJ

theorem NoHardThreeOneContext.complete_sole_S_paid_J
    {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
    {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : NoHardThreeOneContext w B base low lower X)
    (hS : value w 0 (X 0) < price w base low 0 1 {4})
    (soleD : ∀ i, i ≠ 0 → price w base low i 1 {4} ≤ value w i (X i))
    (hPJ : price w base low 3 0 {3} ≤ w 3 (base 3)) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  classical
  by_cases hC : OldPaidHeads w X (insert (low 4) (X 0))
  · exact h.disjoint.old.append_complete 0 hC
  · exact (show SolePaidContext w B base low lower X from
      ⟨h,hS,soleD,hPJ,h.first_I_of_S_D_and_plain_J hS hPJ hC⟩).complete

end Pro22TwoClans
