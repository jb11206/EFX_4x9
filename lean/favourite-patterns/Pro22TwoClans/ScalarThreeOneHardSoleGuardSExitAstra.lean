import Pro22TwoClans.ScalarThreeOneHardSoleGuardSChooseDAstra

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

/-- A failed S large head releases the omitted original to D.  I
whole-chooses the actual C triple and D double. -/
theorem HardSoleGuards.large_failure_S
    (hbad : price w base low 0 1 {4} < price w base low 0 0 {3,0,1}) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  have hsmall := g.S_failure_release hbad
  by_cases hchoose : price w base low 2 1 {4,2} ≤ price w base low 2 0 {3,0,1}
  · exact g.S_failure_choose_C hbad hsmall hchoose
  · exact g.S_failure_choose_D hbad hsmall hchoose

end

end Pro22TwoClans
