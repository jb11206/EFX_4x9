import Pro22TwoClans.ScalarThreeOneHardSolePlainJAstra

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

theorem HardSoleContext.small_failure_releases_S
    (hplain : price w base low 3 0 {3} ≤ w 3 (base 3))
    (a : Fin 5) (ha : a ∈ ({0,1,2} : Finset (Fin 5)))
    (hbad : price w base low 0 1 {4} < price w base low 0 0 {3,a})
    (b : Fin 5) (hb3 : b ≠ 3) (hba : b ≠ a) :
    w 1 (low b) < w 1 (low 3) := by
  by_contra! hnot
  let e : Agent → Agent := id
  let K : Agent → Finset (Fin 5) := ![{3,a},{b},∅,∅]
  apply h.old.no_layout e Function.bijective_id K
  · intro i j hij
    rcases astraHardSoleLows a with rfl | rfl | rfl | rfl | rfl <;> simp at ha
    all_goals rcases astraHardSoleLows b with rfl | rfl | rfl | rfl | rfl <;> simp at hb3 hba
    all_goals fin_cases i <;> fin_cases j <;>
      simp_all [K,Finset.disjoint_left] <;> decide
  · rcases astraHardSoleLows a with rfl | rfl | rfl | rfl | rfl <;> simp at ha
    all_goals rcases astraHardSoleLows b with rfl | rfl | rfl | rfl | rfl <;> simp at hb3 hba
    all_goals simp_all [K,Fin.sum_univ_succ]
  · apply layout_efx h.old.inventory w h.old.nonnegative h.old.premium e K
    intro i j hij k hk
    hard_sole_prices h at i
    rcases astraHardSoleLows a with rfl | rfl | rfl | rfl | rfl <;> simp at ha
    all_goals rcases astraHardSoleLows b with rfl | rfl | rfl | rfl | rfl <;> simp at hb3 hba
    all_goals
      rcases astraHardSoleRows j with rfl | rfl | rfl | rfl <;> simp [K] at hk
      all_goals
        rcases astraHardSoleLows k with rfl | rfl | rfl | rfl | rfl <;> simp at hk
      all_goals
        rcases astraHardSoleRows i with rfl | rfl | rfl | rfl <;>
          simp (disch := decide) [e,K,price,threeOneTails,Finset.erase_insert_of_ne] at * <;> linarith
  · intro i
    hard_sole_prices h at i
    rcases astraHardSoleLows a with rfl | rfl | rfl | rfl | rfl <;> simp at ha
    all_goals rcases astraHardSoleLows b with rfl | rfl | rfl | rfl | rfl <;> simp at hb3 hba
    all_goals fin_cases i <;>
      simp_all [e,K,h.receipt,price,threeOneTails] <;> linarith
  · refine ⟨0,?_⟩
    have hh := h.hardD
    rcases astraHardSoleLows a with rfl | rfl | rfl | rfl | rfl <;> simp at ha
    all_goals rcases astraHardSoleLows b with rfl | rfl | rfl | rfl | rfl <;> simp at hb3 hba
    all_goals 
      simp_all [e,K,h.receipt,price,threeOneTails] <;> linarith

end

end Pro22TwoClans
