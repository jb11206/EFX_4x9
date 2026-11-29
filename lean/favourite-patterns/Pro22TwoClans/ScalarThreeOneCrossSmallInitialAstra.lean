import Pro22TwoClans.ScalarThreeOneCrossSmallSetup

/-! The actual crossed S-small recuts through the last J mixed invoice.
The front has no hard-C hypothesis; its only residual is an explicit
strict D+sigma > G+rho > D+free chain at J.  UNCHECKED. -/

set_option maxHeartbeats 12000000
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
variable (h : CrossSmallPrices w B base low lower X)

include h

theorem CrossSmallPrices.initial_omit_two :
    (∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y) ∨
      (w 2 (base 3) ≤ price w base low 2 0 {3,0,1} ∧
       w 2 (base 1) ≤ price w base low 2 0 {3,0,1} ∧
       w 0 (base 3) + w 0 (low 2) < price w base low 0 0 {3,0}) := by
  by_cases hd : max (price w base low 2 0 {3,0,1}) (w 2 (base 3)) < w 2 (base 1)
  · left
    have hdL := (le_max_left _ _).trans_lt hd
    have hdG := (le_max_right _ _).trans_lt hd
    let e : Agent → Agent := ![0,2,1,3]
    let K : Agent → Finset (Fin 5) := ![{3,0,1},∅,{4},{2}]
    apply h.disjoint.finish_layout e (by decide) K (by decide) (by decide)
    intro i j hij a ha
    cross_small_prices h at i
    rcases astraTableRows j with rfl | rfl | rfl | rfl <;> simp [K] at ha
    all_goals
      rcases astraTableLows a with rfl | rfl | rfl | rfl | rfl <;> simp at ha
    all_goals
      rcases astraTableRows i with rfl | rfl | rfl | rfl <;>
        simp (disch := decide) [e,K,price,threeOneTails,Finset.erase_insert_of_ne] at * <;> linarith
  have hdle : w 2 (base 1) ≤ max (price w base low 2 0 {3,0,1}) (w 2 (base 3)) := le_of_not_gt hd
  by_cases hg : price w base low 2 0 {3,0,1} ≤ w 2 (base 3)
  · left
    have hdg : w 2 (base 1) ≤ w 2 (base 3) := by simpa [max_eq_right hg] using hdle
    let e : Agent → Agent := ![0,2,3,1]
    let K : Agent → Finset (Fin 5) := ![{3,0,1},∅,{2},{4}]
    apply h.disjoint.finish_layout e (by decide) K (by decide) (by decide)
    intro i j hij a ha
    cross_small_prices h at i
    rcases astraTableRows j with rfl | rfl | rfl | rfl <;> simp [K] at ha
    all_goals
      rcases astraTableLows a with rfl | rfl | rfl | rfl | rfl <;> simp at ha
    all_goals
      rcases astraTableRows i with rfl | rfl | rfl | rfl <;>
        simp (disch := decide) [e,K,price,threeOneTails,Finset.erase_insert_of_ne] at * <;> linarith
  have hgl : w 2 (base 3) ≤ price w base low 2 0 {3,0,1} := (lt_of_not_ge hg).le
  have hdl : w 2 (base 1) ≤ price w base low 2 0 {3,0,1} := by
    simpa [max_eq_left hgl] using hdle
  by_cases hs : price w base low 0 0 {3,0} ≤ w 0 (base 3) + w 0 (low 2)
  · left
    let e : Agent → Agent := ![3,2,0,1]
    let K : Agent → Finset (Fin 5) := ![{2},∅,{3,0,1},{4}]
    apply h.disjoint.finish_layout e (by decide) K (by decide) (by decide)
    intro i j hij a ha
    cross_small_prices h at i
    rcases astraTableRows j with rfl | rfl | rfl | rfl <;> simp [K] at ha
    all_goals
      rcases astraTableLows a with rfl | rfl | rfl | rfl | rfl <;> simp at ha
    all_goals
      rcases astraTableRows i with rfl | rfl | rfl | rfl <;>
        simp (disch := decide) [e,K,price,threeOneTails,Finset.erase_insert_of_ne] at * <;> linarith
  · exact Or.inr ⟨hgl,hdl,lt_of_not_ge hs⟩

theorem CrossSmallPrices.early_E
    (hE : price w base low 0 0 {3,0} ≤ price w base low 0 1 {4})
    (hG : w 2 (base 3) ≤ price w base low 2 0 {3,0,1})
    (hD : w 2 (base 1) ≤ price w base low 2 0 {3,0,1}) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  let e : Agent → Agent := ![1,2,0,3]
  let K : Agent → Finset (Fin 5) := ![{4},∅,{3,0,1},{2}]
  apply h.disjoint.finish_layout e (by decide) K (by decide) (by decide)
  intro i j hij a ha
  cross_small_prices h at i
  rcases astraTableRows j with rfl | rfl | rfl | rfl <;> simp [K] at ha
  all_goals
    rcases astraTableLows a with rfl | rfl | rfl | rfl | rfl <;> simp at ha
  all_goals
    rcases astraTableRows i with rfl | rfl | rfl | rfl <;>
      simp (disch := decide) [e,K,price,threeOneTails,Finset.erase_insert_of_ne] at * <;> linarith

theorem CrossSmallPrices.spend_T_G_one
    (hfail : w 1 (base 2) < w 1 (base 3) + w 1 (low 1)) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  let e : Agent → Agent := ![0,3,2,1]
  let K : Agent → Finset (Fin 5) := ![{3,0},{1},{2},{4}]
  apply h.disjoint.finish_layout e (by decide) K (by decide) (by decide)
  intro i j hij a ha
  cross_small_prices h at i
  rcases astraTableRows j with rfl | rfl | rfl | rfl <;> simp [K] at ha
  all_goals
    rcases astraTableLows a with rfl | rfl | rfl | rfl | rfl <;> simp at ha
  all_goals
    rcases astraTableRows i with rfl | rfl | rfl | rfl <;>
      simp (disch := decide) [e,K,price,threeOneTails,Finset.erase_insert_of_ne] at * <;> linarith


end

end Pro22TwoClans
