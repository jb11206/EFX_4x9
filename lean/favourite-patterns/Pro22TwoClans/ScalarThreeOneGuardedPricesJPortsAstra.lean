import Pro22TwoClans.ScalarThreeOneGuardedPricesPortsAstra

/- Exact literal-deletion replay of the pinned guarded crossed scalar
market; declarations partitioned into modules only to bound local peak
elaboration memory. -/
set_option maxHeartbeats 8000000
set_option maxRecDepth 4000

namespace Pro22TwoClans
open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo

private theorem astraTableRows (i : Agent) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide

private theorem astraTableLows (a : Fin 5) :
    a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by fin_cases a <;> decide

section

variable {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
  {lower : Agent → ℝ} {X : Agent → Finset Good}
variable (h : GuardedCrossPrices w B base low lower X)

include h

theorem GuardedCrossPrices.J_failure_D_max_complete
    (hfail : price w base low 3 1 {4} < price w base low 3 0 {3,1,2})
    (hDL : price w base low 2 0 {3,1,2} ≤ w 2 (base 1))
    (hDG : w 2 (base 3) ≤ w 2 (base 1))
    : ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  let e : Agent → Agent := ![3,2,1,0]
  let K : Agent → Finset (Fin 5) := ![{0},∅,{4},{3,1,2}]
  apply h.finish_layout e (by decide) K (by decide) (by decide)
  intro i j hij a ha
  have nb0 := h.old.nonnegative i (base 0)
  have nb1 := h.old.nonnegative i (base 1)
  have nb2 := h.old.nonnegative i (base 2)
  have nb3 := h.old.nonnegative i (base 3)
  have nl0 := h.old.nonnegative i (low 0)
  have nl1 := h.old.nonnegative i (low 1)
  have nl2 := h.old.nonnegative i (low 2)
  have nl3 := h.old.nonnegative i (low 3)
  have nl4 := h.old.nonnegative i (low 4)
  have oldC := h.old.source_budget i 0 (Or.inl rfl)
  have oldD := h.old.source_budget i 1 (Or.inr rfl)
  have gainS := h.S_gain
  have gainT := h.T_gain
  have floorTG := h.T_buys_G
  have rawDI := h.D_whole_I
  have hardJ := h.hardD
  have freeT := h.freeT
  have smallS0 := h.smallS 0 (by decide)
  have smallS1 := h.smallS 1 (by decide)
  have smallS2 := h.smallS 2 (by decide)
  have smallJ0 := h.smallJ 0 (by decide)
  have smallJ1 := h.smallJ 1 (by decide)
  have smallJ2 := h.smallJ 2 (by decide)
  have smallT0 := h.smallT 0 (by decide)
  have smallT1 := h.smallT 1 (by decide)
  have smallT2 := h.smallT 2 (by decide)
  have smallI0 := h.smallI 0 (by decide)
  have smallI1 := h.smallI 1 (by decide)
  have smallI2 := h.smallI 2 (by decide)
  rcases astraTableRows j with rfl | rfl | rfl | rfl <;> simp [K] at ha
  all_goals
    rcases astraTableLows a with rfl | rfl | rfl | rfl | rfl <;> simp at ha
  all_goals
    rcases astraTableRows i with rfl | rfl | rfl | rfl <;>
      simp (disch := decide) [e,K,price,threeOneTails,crossedQuadHead,h.old.old_price,Finset.erase_insert_of_ne] at * <;> linarith

theorem GuardedCrossPrices.J_failure_G_max_E_complete
    (hfail : price w base low 3 1 {4} < price w base low 3 0 {3,1,2})
    (hGL : price w base low 2 0 {3,1,2} ≤ w 2 (base 3))
    (hGD : w 2 (base 1) ≤ w 2 (base 3))
    (hEG : w 0 (base 3) ≤ price w base low 0 1 {4})
    : ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  let e : Agent → Agent := ![1,2,3,0]
  let K : Agent → Finset (Fin 5) := ![{4},∅,{0},{3,1,2}]
  apply h.finish_layout e (by decide) K (by decide) (by decide)
  intro i j hij a ha
  have nb0 := h.old.nonnegative i (base 0)
  have nb1 := h.old.nonnegative i (base 1)
  have nb2 := h.old.nonnegative i (base 2)
  have nb3 := h.old.nonnegative i (base 3)
  have nl0 := h.old.nonnegative i (low 0)
  have nl1 := h.old.nonnegative i (low 1)
  have nl2 := h.old.nonnegative i (low 2)
  have nl3 := h.old.nonnegative i (low 3)
  have nl4 := h.old.nonnegative i (low 4)
  have oldC := h.old.source_budget i 0 (Or.inl rfl)
  have oldD := h.old.source_budget i 1 (Or.inr rfl)
  have gainS := h.S_gain
  have gainT := h.T_gain
  have floorTG := h.T_buys_G
  have rawDI := h.D_whole_I
  have hardJ := h.hardD
  have freeT := h.freeT
  have smallS0 := h.smallS 0 (by decide)
  have smallS1 := h.smallS 1 (by decide)
  have smallS2 := h.smallS 2 (by decide)
  have smallJ0 := h.smallJ 0 (by decide)
  have smallJ1 := h.smallJ 1 (by decide)
  have smallJ2 := h.smallJ 2 (by decide)
  have smallT0 := h.smallT 0 (by decide)
  have smallT1 := h.smallT 1 (by decide)
  have smallT2 := h.smallT 2 (by decide)
  have smallI0 := h.smallI 0 (by decide)
  have smallI1 := h.smallI 1 (by decide)
  have smallI2 := h.smallI 2 (by decide)
  rcases astraTableRows j with rfl | rfl | rfl | rfl <;> simp [K] at ha
  all_goals
    rcases astraTableLows a with rfl | rfl | rfl | rfl | rfl <;> simp at ha
  all_goals
    rcases astraTableRows i with rfl | rfl | rfl | rfl <;>
      simp (disch := decide) [e,K,price,threeOneTails,crossedQuadHead,h.old.old_price,Finset.erase_insert_of_ne] at * <;> linarith

theorem GuardedCrossPrices.J_failure_choose_L_complete
    (hfail : price w base low 3 1 {4} < price w base low 3 0 {3,1,2})
    (hcut : w 1 (low 0) < w 1 (low 3))
    (hDr : price w base low 3 1 {0} ≤ w 3 (base 3))
    (hGE : price w base low 0 1 {4} ≤ w 0 (base 3))
    (hGr : price w base low 0 1 {0} ≤ w 0 (base 3))
    (hchoice : price w base low 2 1 {4,0} ≤ price w base low 2 0 {3,1,2})
    : ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  let e : Agent → Agent := ![3,2,0,1]
  let K : Agent → Finset (Fin 5) := ![∅,∅,{3,1,2},{4,0}]
  apply h.finish_layout e (by decide) K (by decide) (by decide)
  intro i j hij a ha
  have nb0 := h.old.nonnegative i (base 0)
  have nb1 := h.old.nonnegative i (base 1)
  have nb2 := h.old.nonnegative i (base 2)
  have nb3 := h.old.nonnegative i (base 3)
  have nl0 := h.old.nonnegative i (low 0)
  have nl1 := h.old.nonnegative i (low 1)
  have nl2 := h.old.nonnegative i (low 2)
  have nl3 := h.old.nonnegative i (low 3)
  have nl4 := h.old.nonnegative i (low 4)
  have oldC := h.old.source_budget i 0 (Or.inl rfl)
  have oldD := h.old.source_budget i 1 (Or.inr rfl)
  have gainS := h.S_gain
  have gainT := h.T_gain
  have floorTG := h.T_buys_G
  have rawDI := h.D_whole_I
  have hardJ := h.hardD
  have freeT := h.freeT
  have smallS0 := h.smallS 0 (by decide)
  have smallS1 := h.smallS 1 (by decide)
  have smallS2 := h.smallS 2 (by decide)
  have smallJ0 := h.smallJ 0 (by decide)
  have smallJ1 := h.smallJ 1 (by decide)
  have smallJ2 := h.smallJ 2 (by decide)
  have smallT0 := h.smallT 0 (by decide)
  have smallT1 := h.smallT 1 (by decide)
  have smallT2 := h.smallT 2 (by decide)
  have smallI0 := h.smallI 0 (by decide)
  have smallI1 := h.smallI 1 (by decide)
  have smallI2 := h.smallI 2 (by decide)
  rcases astraTableRows j with rfl | rfl | rfl | rfl <;> simp [K] at ha
  all_goals
    rcases astraTableLows a with rfl | rfl | rfl | rfl | rfl <;> simp at ha
  all_goals
    rcases astraTableRows i with rfl | rfl | rfl | rfl <;>
      simp (disch := decide) [e,K,price,threeOneTails,crossedQuadHead,h.old.old_price,Finset.erase_insert_of_ne] at * <;> linarith


end

end Pro22TwoClans
