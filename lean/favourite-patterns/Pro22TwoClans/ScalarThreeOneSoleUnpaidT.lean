import Pro22TwoClans.ScalarThreeOneSoleUnpaidI

/-! The source-T-only depth-one witness.  I need only buy all
physical first-depth C quotes; no assertion about larger-depth quotes
is used.  Every terminal assigns all five lows.  UNCHECKED. -/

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
variable (h : SoleUnpaidContext w B base low lower X 1)

include h

theorem SoleUnpaidContext.T_first :
    price w base low 1 1 {3} < price w base low 1 0 {4,0} := by
  simpa [h.old.old_price,threeOneTails] using h.first

theorem SoleUnpaidContext.complete_T_W_paid
    (hI1 : price w base low 2 1 {3,1} ≤ w 2 (base 2))
    (hI2 : price w base low 2 1 {3,2} ≤ w 2 (base 2))
    (hT1 : price w base low 1 1 {3,1} ≤ price w base low 1 0 {4,0})
    (hT2 : price w base low 1 1 {3,2} ≤ price w base low 1 0 {4,0}) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  have hL := h.T_first
  by_cases hchoice : price w base low 3 0 {4,0} ≤ price w base low 3 1 {3,1,2}
  · let e : Agent → Agent := ![3,0,2,1]
    let K : Agent → Finset (Fin 5) := ![∅,{4,0},∅,{3,1,2}]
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

/-- T's actual large D head and the complementary C triple are
mutually affordable at T.  The absence of an I first-depth witness
pays the C triple at the unchanged I:F. -/
theorem SoleUnpaidContext.complete_T_large_D
    (hI : ∀ a ∈ ({0,1,2} : Finset (Fin 5)), price w base low 2 0 {4,a} ≤ w 2 (base 2))
    (hB : price w base low 1 0 {4,0} < price w base low 1 1 {3,1}) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  have hL := h.T_first
  have hnative := h.native 2 (by decide)
  have hIp := hI 0 (by decide)
  have hIr := hI 2 (by decide)
  by_cases hchoice : price w base low 3 0 {4,0,2} ≤ price w base low 3 1 {3,1}
  · let e : Agent → Agent := ![3,0,2,1]
    let K : Agent → Finset (Fin 5) := ![∅,{4,0,2},∅,{3,1}]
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
    let K : Agent → Finset (Fin 5) := ![∅,{3,1},∅,{4,0,2}]
    apply h.nohard.disjoint.finish_layout e (by decide) K (by decide) (by decide)
    intro i j hij a ha
    sole_unpaid_prices h at i
    rcases astraTerminalRows j with rfl | rfl | rfl | rfl <;> simp [K] at ha
    all_goals
      rcases astraTerminalLows a with rfl | rfl | rfl | rfl | rfl <;> simp at ha
    all_goals
      rcases astraTerminalRows i with rfl | rfl | rfl | rfl <;>
        simp (disch := decide) [e,K,price,threeOneTails,Finset.erase_insert_of_ne] at * <;> linarith

/-- The guarded-depth-one port: J's greater whole determines whether
T takes the C triple or I takes its desired D double.  T's exposed bare
F is used only in the latter orientation and pays all C heads. -/
theorem SoleUnpaidContext.complete_T_guarded
    (hI : ∀ a ∈ ({0,1,2} : Finset (Fin 5)), price w base low 2 0 {4,a} ≤ w 2 (base 2))
    (hB : w 2 (base 2) < price w base low 2 1 {3,1})
    (hTF : price w base low 1 0 {4,0} ≤ w 1 (base 2)) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  have hL := h.T_first
  have hnative := h.native 2 (by decide)
  have hIp := hI 0 (by decide)
  have hIr := hI 2 (by decide)
  by_cases hchoice : price w base low 3 0 {4,0,2} ≤ price w base low 3 1 {3,1}
  · let e : Agent → Agent := ![3,0,2,1]
    let K : Agent → Finset (Fin 5) := ![∅,{4,0,2},∅,{3,1}]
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

theorem SoleUnpaidContext.swap_other_I_paid
    (hI : ∀ a ∈ ({0,1,2} : Finset (Fin 5)), price w base low 2 0 {4,a} ≤ w 2 (base 2)) :
    ∀ a ∈ ({0,1,2} : Finset (Fin 5)),
      price w base (fun k => low (Equiv.swap 1 2 k)) 2 0 {4,a} ≤ w 2 (base 2) := by
  intro a ha
  fin_cases a
  · simpa [price] using hI 0 (by decide)
  · simpa [price] using hI 2 (by decide)
  · simpa [price] using hI 1 (by decide)
  · simp at ha
  · simp at ha

theorem SoleUnpaidContext.complete_T
    (hI : ∀ a ∈ ({0,1,2} : Finset (Fin 5)), price w base low 2 0 {4,a} ≤ w 2 (base 2)) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  have hs := h.swap_other_originals
  have hIs := h.swap_other_I_paid hI
  by_cases hI1 : price w base low 2 1 {3,1} ≤ w 2 (base 2)
  · by_cases hI2 : price w base low 2 1 {3,2} ≤ w 2 (base 2)
    · by_cases hT1 : price w base low 1 1 {3,1} ≤ price w base low 1 0 {4,0}
      · by_cases hT2 : price w base low 1 1 {3,2} ≤ price w base low 1 0 {4,0}
        · exact h.complete_T_W_paid hI1 hI2 hT1 hT2
        · apply hs.complete_T_large_D hIs
          simpa [price] using (lt_of_not_ge hT2)
      · exact h.complete_T_large_D hI (lt_of_not_ge hT1)
    · by_cases hTF : price w base low 1 0 {4,0} ≤ w 1 (base 2)
      · apply hs.complete_T_guarded hIs
        · simpa [price] using (lt_of_not_ge hI2)
        · simpa [price] using hTF
      · exact h.finish_double_switch 0 2 1 (by decide) (Or.inr rfl)
          1 2 (Or.inl rfl) (Or.inr rfl) (by decide) (lt_of_not_ge hTF) (lt_of_not_ge hI2)
  · by_cases hTF : price w base low 1 0 {4,0} ≤ w 1 (base 2)
    · exact h.complete_T_guarded hI (lt_of_not_ge hI1) hTF
    · exact h.finish_double_switch 0 1 2 (by decide) (Or.inl rfl)
        1 2 (Or.inl rfl) (Or.inr rfl) (by decide) (lt_of_not_ge hTF) (lt_of_not_ge hI1)

end

end Pro22TwoClans
