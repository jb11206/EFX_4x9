import Pro22TwoClans.ScalarThreeOneHardSoleGuardBaseAstra

/-! The two small guards of the hard sole-S disjoint 3+1 manuscript.
The maxima below compare actual packets at their eventual recipients.
                                          -/

set_option maxHeartbeats 12000000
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
variable {h : HardSoleContext w B base low lower X} (g : HardSoleGuards h)

include g

theorem HardSoleGuards.large_T (a b : Fin 5)
    (ha : a ∈ ({0,1,2} : Finset (Fin 5)))
    (hb : b ∈ ({0,1,2} : Finset (Fin 5))) (hab : a ≠ b) :
    price w base low 1 0 {3,a,b} ≤ w 1 (base 2) := by
  by_contra! hbad
  let e : Agent → Agent := ![1,0,2,3]
  let K : Agent → Finset (Fin 5) := ![{4},{3,a,b},∅,∅]
  apply h.old.no_layout e (by decide) K
  · intro i j hij
    fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
      simp_all [e,K,Finset.disjoint_left]
  · fin_cases a <;> fin_cases b <;> simp_all [K,Fin.sum_univ_succ]
  · apply layout_efx h.old.inventory w h.old.nonnegative h.old.premium e K
    intro i j hij k hk
    hard_sole_prices h at i
    have q0 := g.paid 0 (by decide) i
    have q1 := g.paid 1 (by decide) i
    have q2 := g.paid 2 (by decide) i
    fin_cases a <;> fin_cases b <;> skip
    all_goals
      rcases astraHardSoleRows j with rfl | rfl | rfl | rfl <;> simp [K] at hk
      all_goals
        rcases astraHardSoleLows k with rfl | rfl | rfl | rfl | rfl <;> simp at hk
      all_goals
        rcases astraHardSoleRows i with rfl | rfl | rfl | rfl <;>
          simp (disch := decide) [e,K,price,threeOneTails,Finset.erase_insert_of_ne] at * <;> linarith
  · intro i
    hard_sole_prices h at i
    fin_cases a <;> fin_cases b <;> fin_cases i <;>
      simp_all [e,K,h.receipt,price,threeOneTails] <;> linarith
  · refine ⟨0,?_⟩
    simpa [e,K] using h.hardD


end

end Pro22TwoClans
