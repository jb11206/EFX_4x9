import Pro22TwoClans.ScalarThreeOneHardSoleGuards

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

def HardSoleLowT (w : Valuation) (base : Agent → Good) (low : Fin 5 → Good) : Prop :=
  ∀ k ∈ ({0,1,2} : Finset (Fin 5)),
    price w base low 1 1 (({0,1,2} : Finset (Fin 5)).erase k) ≤ price w base low 1 2 {3}

section

variable {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
  {lower : Agent → ℝ} {X : Agent → Finset Good}
variable (h : HardSoleContext w B base low lower X)

include h

theorem HardSoleContext.low_T_J_veto
    (hcut : HardSoleLowT w base low) (a : Fin 5)
    (ha : a ∈ ({0,1,2} : Finset (Fin 5)))
    (hbad : w 3 (base 3) < price w base low 3 1 (({0,1,2} : Finset (Fin 5)).erase a)) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  have t0 := hcut 0 (by decide)
  have t1 := hcut 1 (by decide)
  have t2 := hcut 2 (by decide)
  let e : Agent → Agent := ![3,2,0,1]
  let K : Agent → Finset (Fin 5) := ![{a},{3},{4},({0,1,2} : Finset (Fin 5)).erase a]
  apply h.finish_layout e (by decide) K
  · intro i j hij
    fin_cases a <;> fin_cases i <;> fin_cases j <;> simp_all [K,Finset.disjoint_left] <;> decide
  · fin_cases a <;> simp_all [K,Fin.sum_univ_succ]
  · intro i j hij k hk
    hard_sole_prices h at i
    fin_cases a <;> skip
    all_goals
      rcases astraHardSoleRows j with rfl | rfl | rfl | rfl <;> simp [K] at hk
      all_goals
        rcases astraHardSoleLows k with rfl | rfl | rfl | rfl | rfl <;> simp at hk
      all_goals
        rcases astraHardSoleRows i with rfl | rfl | rfl | rfl <;>
          simp (disch := decide) [e,K,price,threeOneTails,Finset.erase_insert_of_ne] at * <;> linarith

theorem HardSoleContext.complete_low_T
    (hcut : HardSoleLowT w base low) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  classical
  by_cases hJ : ∀ k ∈ ({0,1,2} : Finset (Fin 5)),
      price w base low 3 1 (({0,1,2} : Finset (Fin 5)).erase k) ≤ w 3 (base 3)
  · have t0 := hcut 0 (by decide)
    have t1 := hcut 1 (by decide)
    have t2 := hcut 2 (by decide)
    have j0 := hJ 0 (by decide)
    have j1 := hJ 1 (by decide)
    have j2 := hJ 2 (by decide)
    let e : Agent → Agent := ![1,2,0,3]
    let K : Agent → Finset (Fin 5) := ![{0,1,2},{3},{4},∅]
    apply h.finish_layout e (by decide) K (by decide) (by decide)
    intro i j hij k hk
    hard_sole_prices h at i
    all_goals
      rcases astraHardSoleRows j with rfl | rfl | rfl | rfl <;> simp [K] at hk
      all_goals
        rcases astraHardSoleLows k with rfl | rfl | rfl | rfl | rfl <;> simp at hk
      all_goals
        rcases astraHardSoleRows i with rfl | rfl | rfl | rfl <;>
          simp (disch := decide) [e,K,price,threeOneTails,Finset.erase_insert_of_ne] at * <;> linarith
  · push_neg at hJ
    obtain ⟨a,ha,hbad⟩ := hJ
    exact h.low_T_J_veto hcut a ha hbad


end

end Pro22TwoClans
