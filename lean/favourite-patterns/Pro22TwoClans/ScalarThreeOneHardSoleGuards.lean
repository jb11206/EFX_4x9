import Pro22TwoClans.ScalarThreeOneHardSoleGuardJExitAstra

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

theorem HardSoleGuards.large_failure
    (r : Agent) (hr : r = 0 ∨ r = 3) (k : Fin 5)
    (hk : k ∈ ({3,0,1,2} : Finset (Fin 5)))
    (hbad : (if r = 0 then price w base low 0 1 {4} else w 3 (base 3)) <
      price w base low r 0 (({3,0,1,2} : Finset (Fin 5)).erase k)) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  have h02_1 : (Equiv.swap (0 : Fin 5) 2) 1 = 1 := by decide
  have h02_3 : (Equiv.swap (0 : Fin 5) 2) 3 = 3 := by decide
  have h02_4 : (Equiv.swap (0 : Fin 5) 2) 4 = 4 := by decide
  have h12_0 : (Equiv.swap (1 : Fin 5) 2) 0 = 0 := by decide
  have h12_3 : (Equiv.swap (1 : Fin 5) 2) 3 = 3 := by decide
  have h12_4 : (Equiv.swap (1 : Fin 5) 2) 4 = 4 := by decide
  have g02 := g.permute_originals (Equiv.swap 0 2) (by decide) (by decide)
  have g12 := g.permute_originals (Equiv.swap 1 2) (by decide) (by decide)
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
    fin_cases k <;> simp_all
  rcases hr with rfl | rfl
  · rcases hk' with rfl | rfl | rfl | rfl
    · apply g02.large_failure_S
      simpa (disch := decide) [price,h02_1,h02_3,h02_4,h12_0,h12_3,h12_4,
        Finset.erase_insert_of_ne,add_comm,add_left_comm,add_assoc] using hbad
    · apply g12.large_failure_S
      simpa (disch := decide) [price,h02_1,h02_3,h02_4,h12_0,h12_3,h12_4,
        Finset.erase_insert_of_ne,add_comm,add_left_comm,add_assoc] using hbad
    · apply g.large_failure_S
      simpa (disch := decide) [Finset.erase_insert_of_ne] using hbad
    · have hh := h.hardD
      simp [h.receipt,threeOneTails,price] at hh hbad
      exact False.elim (by linarith)
  · rcases hk' with rfl | rfl | rfl | rfl
    · apply g02.large_failure_J
      simpa (disch := decide) [price,h02_1,h02_3,h02_4,h12_0,h12_3,h12_4,
        Finset.erase_insert_of_ne,add_comm,add_left_comm,add_assoc] using hbad
    · apply g12.large_failure_J
      simpa (disch := decide) [price,h02_1,h02_3,h02_4,h12_0,h12_3,h12_4,
        Finset.erase_insert_of_ne,add_comm,add_left_comm,add_assoc] using hbad
    · apply g.large_failure_J
      simpa (disch := decide) [Finset.erase_insert_of_ne] using hbad
    · have hh := h.old.source_budget 3 0 (Or.inl rfl)
      simp [h.receipt,threeOneTails,price] at hh hbad
      exact False.elim (by linarith)

/-- Complete the entire two-small-guards sector, including all large
head failures and both physical choices of every released original. -/
theorem HardSoleGuards.complete :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  classical
  by_cases hS : ∀ k ∈ ({3,0,1,2} : Finset (Fin 5)),
      price w base low 0 0 (({3,0,1,2} : Finset (Fin 5)).erase k) ≤ price w base low 0 1 {4}
  · by_cases hJ : ∀ k ∈ ({3,0,1,2} : Finset (Fin 5)),
        price w base low 3 0 (({3,0,1,2} : Finset (Fin 5)).erase k) ≤ w 3 (base 3)
    · have s0 := hS 0 (by decide)
      have s1 := hS 1 (by decide)
      have s2 := hS 2 (by decide)
      have s3 := hS 3 (by decide)
      have j0 := hJ 0 (by decide)
      have j1 := hJ 1 (by decide)
      have j2 := hJ 2 (by decide)
      have j3 := hJ 3 (by decide)
      have t01 := g.large_T 0 1 (by decide) (by decide) (by decide)
      have t02 := g.large_T 0 2 (by decide) (by decide) (by decide)
      have t12 := g.large_T 1 2 (by decide) (by decide) (by decide)
      let e : Agent → Agent := ![1,2,0,3]
      let K : Agent → Finset (Fin 5) := ![{4},∅,{3,0,1,2},∅]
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
      obtain ⟨k,hk,hbad⟩ := hJ
      exact g.large_failure 3 (Or.inr rfl) k hk (by simpa using hbad)
  · push_neg at hS
    obtain ⟨k,hk,hbad⟩ := hS
    exact g.large_failure 0 (Or.inl rfl) k hk (by simpa using hbad)

end

end Pro22TwoClans
