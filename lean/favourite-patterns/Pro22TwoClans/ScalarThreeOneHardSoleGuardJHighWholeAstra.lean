import Pro22TwoClans.ScalarThreeOneHardSoleGuardJHighCutAstra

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

/- Exact external J debt market, decomposed only for bounded local replay. -/
theorem HardSoleGuards.J_failure_high_whole
    (hbad : w 3 (base 3) < price w base low 3 0 {3,0,1})
    (hGE : ¬ (w 0 (base 3) ≤ price w base low 0 1 {4}))
    (hsmall : w 1 (low 2) < w 1 (low 3))
    (hcut : ¬ (∀ k ∈ ({3,0,1} : Finset (Fin 5)),
      price w base low 2 0 (({3,0,1} : Finset (Fin 5)).erase k) ≤ price w base low 2 1 {4,2})) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  have hwhole : price w base low 2 1 {4,2} < price w base low 2 0 {3,0,1} := by
    by_contra! hnot
    exact hcut (fun k _ => (h.old.price_mono 2 0 (Finset.erase_subset _ _)).trans hnot)
  let e : Agent → Agent := ![1,2,0,3]
  let K : Agent → Finset (Fin 5) := ![{4,2},∅,{3,0,1},∅]
  apply h.finish_layout e (by decide) K (by decide) (by decide)
  intro i j hij k hk
  hard_sole_prices h at i
  have q0 := g.paid 0 (by decide) i
  have q1 := g.paid 1 (by decide) i
  have q2 := g.paid 2 (by decide) i
  all_goals
    rcases astraHardSoleRows j with rfl | rfl | rfl | rfl <;> simp [K] at hk
    all_goals
      rcases astraHardSoleLows k with rfl | rfl | rfl | rfl | rfl <;> simp at hk
    all_goals
      rcases astraHardSoleRows i with rfl | rfl | rfl | rfl <;>
        simp (disch := decide) [e,K,price,threeOneTails,Finset.erase_insert_of_ne] at * <;> linarith
end

end Pro22TwoClans
