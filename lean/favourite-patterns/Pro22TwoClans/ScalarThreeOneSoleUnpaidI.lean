import Pro22TwoClans.ScalarThreeOneSoleUnpaidMarkets

/-! The nonsource-I minimum witness in the sole-S unpaid-plain
market.  Whole choices, actual D heads, and the F+spare repairs exhaust
all scalar cutoffs.  UNCHECKED pending the pinned Lean replay. -/

set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo

private theorem astraTerminalRows (i : Agent) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide

private theorem astraTerminalLows (a : Fin 5) :
    a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by fin_cases a <;> decide

private theorem astraOtherOriginal0 : Equiv.swap (1 : Fin 5) 2 0 = 0 := by decide
private theorem astraOtherOriginal1 : Equiv.swap (1 : Fin 5) 2 1 = 2 := by decide
private theorem astraOtherOriginal2 : Equiv.swap (1 : Fin 5) 2 2 = 1 := by decide
private theorem astraOtherOriginal3 : Equiv.swap (1 : Fin 5) 2 3 = 3 := by decide
private theorem astraOtherOriginal4 : Equiv.swap (1 : Fin 5) 2 4 = 4 := by decide
attribute [local simp] astraOtherOriginal0 astraOtherOriginal1 astraOtherOriginal2 astraOtherOriginal3 astraOtherOriginal4

section

variable {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
  {lower : Agent → ℝ} {X : Agent → Finset Good}
variable (h : SoleUnpaidContext w B base low lower X 2)

include h

theorem SoleUnpaidContext.I_first : w 2 (base 2) < price w base low 2 0 {4,0} := by
  simpa [h.old.old_price,threeOneTails,price] using h.first

/-- Both prospective F observers buy W's literal heads.  J's whole
choice determines which right row receives the remaining active block. -/
theorem SoleUnpaidContext.complete_I_W_paid
    (hT1 : price w base low 1 1 {3,1} ≤ w 1 (base 2))
    (hT2 : price w base low 1 1 {3,2} ≤ w 1 (base 2))
    (hI1 : price w base low 2 1 {3,1} ≤ w 2 (base 2))
    (hI2 : price w base low 2 1 {3,2} ≤ w 2 (base 2)) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  have hL := h.I_first
  by_cases hchoice : price w base low 3 0 {4,0} ≤ price w base low 3 1 {3,1,2}
  · let e : Agent → Agent := ![3,2,0,1]
    let K : Agent → Finset (Fin 5) := ![∅,∅,{4,0},{3,1,2}]
    apply h.nohard.disjoint.finish_layout e (by decide) K (by decide) (by decide)
    intro i j hij a ha
    sole_unpaid_prices h at i
    rcases astraTerminalRows j with rfl | rfl | rfl | rfl <;> simp [K] at ha
    all_goals
      rcases astraTerminalLows a with rfl | rfl | rfl | rfl | rfl <;> simp at ha
    all_goals
      rcases astraTerminalRows i with rfl | rfl | rfl | rfl <;>
        simp (disch := decide) [e,K,price,threeOneTails,Finset.erase_insert_of_ne] at * <;> linarith
  · have hchoice' := le_of_not_ge hchoice
    let e : Agent → Agent := ![3,1,2,0]
    let K : Agent → Finset (Fin 5) := ![∅,{3,1,2},∅,{4,0}]
    apply h.nohard.disjoint.finish_layout e (by decide) K (by decide) (by decide)
    intro i j hij a ha
    sole_unpaid_prices h at i
    rcases astraTerminalRows j with rfl | rfl | rfl | rfl <;> simp [K] at ha
    all_goals
      rcases astraTerminalLows a with rfl | rfl | rfl | rfl | rfl <;> simp at ha
    all_goals
      rcases astraTerminalRows i with rfl | rfl | rfl | rfl <;>
        simp (disch := decide) [e,K,price,threeOneTails,Finset.erase_insert_of_ne] at * <;> linarith

/-- I can take either whole once L buys W's heads and W exceeds F.
T and S retain the prospective F,G budgets in both orientations. -/
theorem SoleUnpaidContext.complete_I_mutual_W
    (hT1 : price w base low 1 1 {3,1} ≤ w 1 (base 2))
    (hT2 : price w base low 1 1 {3,2} ≤ w 1 (base 2))
    (hI1 : price w base low 2 1 {3,1} ≤ price w base low 2 0 {4,0})
    (hI2 : price w base low 2 1 {3,2} ≤ price w base low 2 0 {4,0})
    (hW : w 2 (base 2) < price w base low 2 1 {3,1,2}) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  have hL := h.I_first
  by_cases hchoice : price w base low 3 0 {4,0} ≤ price w base low 3 1 {3,1,2}
  · let e : Agent → Agent := ![3,2,0,1]
    let K : Agent → Finset (Fin 5) := ![∅,∅,{4,0},{3,1,2}]
    apply h.nohard.disjoint.finish_layout e (by decide) K (by decide) (by decide)
    intro i j hij a ha
    sole_unpaid_prices h at i
    rcases astraTerminalRows j with rfl | rfl | rfl | rfl <;> simp [K] at ha
    all_goals
      rcases astraTerminalLows a with rfl | rfl | rfl | rfl | rfl <;> simp at ha
    all_goals
      rcases astraTerminalRows i with rfl | rfl | rfl | rfl <;>
        simp (disch := decide) [e,K,price,threeOneTails,Finset.erase_insert_of_ne] at * <;> linarith
  · have hchoice' := le_of_not_ge hchoice
    let e : Agent → Agent := ![3,2,1,0]
    let K : Agent → Finset (Fin 5) := ![∅,∅,{3,1,2},{4,0}]
    apply h.nohard.disjoint.finish_layout e (by decide) K (by decide) (by decide)
    intro i j hij a ha
    sole_unpaid_prices h at i
    rcases astraTerminalRows j with rfl | rfl | rfl | rfl <;> simp [K] at ha
    all_goals
      rcases astraTerminalLows a with rfl | rfl | rfl | rfl | rfl <;> simp at ha
    all_goals
      rcases astraTerminalRows i with rfl | rfl | rfl | rfl <;>
        simp (disch := decide) [e,K,price,threeOneTails,Finset.erase_insert_of_ne] at * <;> linarith

/-- Spend B=D+t+q above L at I, retaining the other actual original
inside L'=C+v+p+r.  Any failed T head of L' is another disjoint
right-row strict desire and uses the already-proved F+spare switch. -/
theorem SoleUnpaidContext.complete_I_large_D
    (hB : price w base low 2 0 {4,0} < price w base low 2 1 {3,1}) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  have hL := h.I_first
  have hnative := h.native 2 (by decide)
  have hBI : w 2 (base 2) < price w base low 2 1 {3,1} := hL.trans hB
  by_cases hT0 : price w base low 1 0 {4,0} ≤ w 1 (base 2)
  · by_cases hT2 : price w base low 1 0 {4,2} ≤ w 1 (base 2)
    · by_cases hchoice : price w base low 3 0 {4,0,2} ≤ price w base low 3 1 {3,1}
      · let e : Agent → Agent := ![3,2,0,1]
        let K : Agent → Finset (Fin 5) := ![∅,∅,{4,0,2},{3,1}]
        apply h.nohard.disjoint.finish_layout e (by decide) K (by decide) (by decide)
        intro i j hij a ha
        sole_unpaid_prices h at i
        rcases astraTerminalRows j with rfl | rfl | rfl | rfl <;> simp [K] at ha
        all_goals
          rcases astraTerminalLows a with rfl | rfl | rfl | rfl | rfl <;> simp at ha
        all_goals
          rcases astraTerminalRows i with rfl | rfl | rfl | rfl <;>
            simp (disch := decide) [e,K,price,threeOneTails,Finset.erase_insert_of_ne] at * <;> linarith
      · have hchoice' := le_of_not_ge hchoice
        let e : Agent → Agent := ![3,2,1,0]
        let K : Agent → Finset (Fin 5) := ![∅,∅,{3,1},{4,0,2}]
        apply h.nohard.disjoint.finish_layout e (by decide) K (by decide) (by decide)
        intro i j hij a ha
        sole_unpaid_prices h at i
        rcases astraTerminalRows j with rfl | rfl | rfl | rfl <;> simp [K] at ha
        all_goals
          rcases astraTerminalLows a with rfl | rfl | rfl | rfl | rfl <;> simp at ha
        all_goals
          rcases astraTerminalRows i with rfl | rfl | rfl | rfl <;>
            simp (disch := decide) [e,K,price,threeOneTails,Finset.erase_insert_of_ne] at * <;> linarith
    · exact h.finish_double_switch 2 1 0 (by decide) (Or.inl rfl)
        1 2 (Or.inl rfl) (Or.inr rfl) (by decide) (lt_of_not_ge hT2) hBI
  · exact h.finish_double_switch 0 1 2 (by decide) (Or.inl rfl)
      1 2 (Or.inl rfl) (Or.inr rfl) (by decide) (lt_of_not_ge hT0) hBI

theorem SoleUnpaidContext.complete_I :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  have hL := h.I_first
  by_cases hT1 : price w base low 1 1 {3,1} ≤ w 1 (base 2)
  · by_cases hT2 : price w base low 1 1 {3,2} ≤ w 1 (base 2)
    · by_cases hI : price w base low 2 1 {3,1} ≤ w 2 (base 2) ∧
          price w base low 2 1 {3,2} ≤ w 2 (base 2)
      · exact h.complete_I_W_paid hT1 hT2 hI.1 hI.2
      have hW : w 2 (base 2) < price w base low 2 1 {3,1,2} := by
        by_contra! hn
        apply hI
        have hq := h.old.nonnegative 2 (low 1)
        have hr := h.old.nonnegative 2 (low 2)
        simp [price] at hn ⊢
        constructor <;> linarith
      by_cases hB1 : price w base low 2 1 {3,1} ≤ price w base low 2 0 {4,0}
      · by_cases hB2 : price w base low 2 1 {3,2} ≤ price w base low 2 0 {4,0}
        · exact h.complete_I_mutual_W hT1 hT2 hB1 hB2 hW
        · have hs := h.swap_other_originals
          apply hs.complete_I_large_D
          simpa [price] using (lt_of_not_ge hB2)
      · exact h.complete_I_large_D (lt_of_not_ge hB1)
    · exact h.finish_double_switch 0 2 1 (by decide) (Or.inr rfl)
        2 1 (Or.inr rfl) (Or.inl rfl) (by decide) hL (lt_of_not_ge hT2)
  · exact h.finish_double_switch 0 1 2 (by decide) (Or.inl rfl)
      2 1 (Or.inr rfl) (Or.inl rfl) (by decide) hL (lt_of_not_ge hT1)

end

end Pro22TwoClans
