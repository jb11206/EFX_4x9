import Pro22TwoClans.ScalarThreeOneCrossSmallTwoOffersAstra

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

/-- The greatest-whole chooser at I.  When I takes U, the two remaining
packets are oriented at S/J using the actual E-versus-G+rho test. -/
theorem CrossSmallPrices.three_offer_paid
    (hEU : price w base low 0 1 {4} ≤ price w base low 0 0 {3,0})
    (hT1 : w 1 (base 3) + w 1 (low 1) ≤ w 1 (base 2))
    (hT2 : w 1 (base 3) + w 1 (low 2) ≤ w 1 (base 2))
    (hJ : price w base low 3 1 {4} < price w base low 3 3 {1})
    (hJD : price w base low 3 1 {2} ≤ price w base low 3 3 {1}) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  by_cases hUB : price w base low 2 1 {4,2} ≤ price w base low 2 0 {3,0}
  · by_cases hUK : price w base low 2 3 {1} ≤ price w base low 2 0 {3,0}
    · by_cases hSE : price w base low 0 1 {4} ≤ price w base low 0 3 {1}
      · let e : Agent → Agent := ![3,2,0,1]
        let K : Agent → Finset (Fin 5) := ![{1},∅,{3,0},{4,2}]
        apply h.disjoint.finish_layout e (by decide) K (by decide) (by decide)
        intro i j hij a ha
        cross_small_prices h at i
        rcases astraTableRows j with rfl | rfl | rfl | rfl <;> simp [K] at ha
        all_goals
          rcases astraTableLows a with rfl | rfl | rfl | rfl | rfl <;> simp at ha
        all_goals
          rcases astraTableRows i with rfl | rfl | rfl | rfl <;>
            simp (disch := decide) [e,K,price,threeOneTails,Finset.erase_insert_of_ne] at * <;> linarith
      · let e : Agent → Agent := ![1,2,0,3]
        let K : Agent → Finset (Fin 5) := ![{4,2},∅,{3,0},{1}]
        apply h.disjoint.finish_layout e (by decide) K (by decide) (by decide)
        intro i j hij a ha
        cross_small_prices h at i
        rcases astraTableRows j with rfl | rfl | rfl | rfl <;> simp [K] at ha
        all_goals
          rcases astraTableLows a with rfl | rfl | rfl | rfl | rfl <;> simp at ha
        all_goals
          rcases astraTableRows i with rfl | rfl | rfl | rfl <;>
            simp (disch := decide) [e,K,price,threeOneTails,Finset.erase_insert_of_ne] at * <;> linarith
    · have hKU : price w base low 2 0 {3,0} ≤ price w base low 2 3 {1} := (lt_of_not_ge hUK).le
      have hKB := hUB.trans hKU
      let e : Agent → Agent := ![0,2,3,1]
      let K : Agent → Finset (Fin 5) := ![{3,0},∅,{1},{4,2}]
      apply h.disjoint.finish_layout e (by decide) K (by decide) (by decide)
      intro i j hij a ha
      cross_small_prices h at i
      rcases astraTableRows j with rfl | rfl | rfl | rfl <;> simp [K] at ha
      all_goals
        rcases astraTableLows a with rfl | rfl | rfl | rfl | rfl <;> simp at ha
      all_goals
        rcases astraTableRows i with rfl | rfl | rfl | rfl <;>
          simp (disch := decide) [e,K,price,threeOneTails,Finset.erase_insert_of_ne] at * <;> linarith
  · have hBU : price w base low 2 0 {3,0} ≤ price w base low 2 1 {4,2} := (lt_of_not_ge hUB).le
    by_cases hBK : price w base low 2 3 {1} ≤ price w base low 2 1 {4,2}
    · let e : Agent → Agent := ![0,2,1,3]
      let K : Agent → Finset (Fin 5) := ![{3,0},∅,{4,2},{1}]
      apply h.disjoint.finish_layout e (by decide) K (by decide) (by decide)
      intro i j hij a ha
      cross_small_prices h at i
      rcases astraTableRows j with rfl | rfl | rfl | rfl <;> simp [K] at ha
      all_goals
        rcases astraTableLows a with rfl | rfl | rfl | rfl | rfl <;> simp at ha
      all_goals
        rcases astraTableRows i with rfl | rfl | rfl | rfl <;>
          simp (disch := decide) [e,K,price,threeOneTails,Finset.erase_insert_of_ne] at * <;> linarith
    · have hKB : price w base low 2 1 {4,2} ≤ price w base low 2 3 {1} := (lt_of_not_ge hBK).le
      have hKU := hBU.trans hKB
      let e : Agent → Agent := ![0,2,3,1]
      let K : Agent → Finset (Fin 5) := ![{3,0},∅,{1},{4,2}]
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
