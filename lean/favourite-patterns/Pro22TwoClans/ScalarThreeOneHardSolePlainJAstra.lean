import Pro22TwoClans.ScalarThreeOneHardSoleLowLayoutAstra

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

/-- If plain C+t is wanted at J, every old original is T-cheaper
than t; otherwise the two single packets give a strict partial gain. -/
theorem HardSoleContext.plain_J_forces_low_T
    (hbad : w 3 (base 3) < price w base low 3 0 {3}) :
    HardSoleLowT w base low := by
  have hsmall (a : Fin 5) (ha : a ∈ ({0,1,2} : Finset (Fin 5))) :
      w 1 (low a) < w 1 (low 3) := by
    by_contra! hnot
    let e : Agent → Agent := ![3,1,2,0]
    let K : Agent → Finset (Fin 5) := ![∅,{a},∅,{3}]
    apply h.old.no_layout e (by decide) K
    · intro i j hij
      fin_cases a <;> fin_cases i <;> fin_cases j <;> simp_all [K,Finset.disjoint_left]
    · fin_cases a <;> simp_all [K,Fin.sum_univ_succ]
    · apply layout_efx h.old.inventory w h.old.nonnegative h.old.premium e K
      intro i j hij k hk
      hard_sole_prices h at i
      fin_cases a <;> skip
      all_goals
        rcases astraHardSoleRows j with rfl | rfl | rfl | rfl <;> simp [K] at hk
        all_goals
          rcases astraHardSoleLows k with rfl | rfl | rfl | rfl | rfl <;> simp at hk
        all_goals
          rcases astraHardSoleRows i with rfl | rfl | rfl | rfl <;>
            simp (disch := decide) [e,K,price,threeOneTails,Finset.erase_insert_of_ne] at * <;> linarith
    · intro i
      hard_sole_prices h at i
      fin_cases a <;> fin_cases i <;>
        simp_all [e,K,h.receipt,price,threeOneTails] <;> linarith
    · refine ⟨0,?_⟩
      simpa [e,K,h.receipt,price,threeOneTails] using h.S_gain
  have hs0 := hsmall 0 (by decide)
  have hs1 := hsmall 1 (by decide)
  have hs2 := hsmall 2 (by decide)
  have hF := h.T_gain
  intro a ha
  fin_cases a <;> simp_all [price] <;> linarith


end

end Pro22TwoClans
