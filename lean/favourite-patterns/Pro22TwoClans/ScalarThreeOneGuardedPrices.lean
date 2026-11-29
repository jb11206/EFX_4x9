import Pro22TwoClans.ScalarThreeOneGuardedPricesJEPortsAstra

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

theorem GuardedCrossPrices.quad_head_zero (i : Agent) :
    crossedQuadHead w low X i 0 = price w base low i 0 {3,1,2} := by
  unfold crossedQuadHead
  rw [h.old.old_price]
  simp [threeOneTails,price] <;> ring

theorem GuardedCrossPrices.S_failure_complete
    (hfail : w 0 (base 3) < price w base low 0 0 {3,1,2}) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  by_cases hLG : w 2 (base 3) ≤ price w base low 2 0 {3,1,2}
  · by_cases hLD : w 2 (base 1) ≤ price w base low 2 0 {3,1,2}
    · exact h.L_raw_max_complete hLG hLD
    · have hDL := (lt_of_not_ge hLD).le
      exact h.S_failure_D_max_complete hfail hDL (hLG.trans hDL)
  · have hGL := (lt_of_not_ge hLG).le
    by_cases hGD : w 2 (base 1) ≤ w 2 (base 3)
    · exact h.S_failure_G_max_complete hfail hGL hGD
    · have hDG := (lt_of_not_ge hGD).le
      exact h.S_failure_D_max_complete hfail (hGL.trans hDG) hDG

theorem GuardedCrossPrices.J_failure_complete
    (hfail : price w base low 3 1 {4} < price w base low 3 0 {3,1,2})
    (hDr : price w base low 3 1 {0} ≤ w 3 (base 3)) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  have hcut := h.J_failed_omission_T_cutoff 0 (by decide)
    (by simpa only [h.quad_head_zero] using hfail)
  by_cases hLG : w 2 (base 3) ≤ price w base low 2 0 {3,1,2}
  · by_cases hLD : w 2 (base 1) ≤ price w base low 2 0 {3,1,2}
    · exact h.L_raw_max_complete hLG hLD
    · have hDL := (lt_of_not_ge hLD).le
      exact h.J_failure_D_max_complete hfail hDL (hLG.trans hDL)
  have hGL := (lt_of_not_ge hLG).le
  by_cases hDG : w 2 (base 3) ≤ w 2 (base 1)
  · exact h.J_failure_D_max_complete hfail (hGL.trans hDG) hDG
  have hGD := (lt_of_not_ge hDG).le
  by_cases hEG : w 0 (base 3) ≤ price w base low 0 1 {4}
  · exact h.J_failure_G_max_E_complete hfail hGL hGD hEG
  have hGE := (lt_of_not_ge hEG).le
  by_cases hGr : price w base low 0 1 {0} ≤ w 0 (base 3)
  · rcases le_total (price w base low 2 1 {4,0}) (price w base low 2 0 {3,1,2}) with hc | hc
    · exact h.J_failure_choose_L_complete hfail hcut hDr hGE hGr hc
    · exact h.J_failure_choose_Er_complete hfail hcut hDr hGE hGr hc
  · exact h.J_failure_spend_Dr_complete hfail hGL hGD (lt_of_not_ge hGr)

theorem GuardedCrossPrices.S_failure_at
    (r : Fin 5) (hr : r ∈ ({0,1,2} : Finset (Fin 5)))
    (hfail : w 0 (base 3) < crossedQuadHead w low X 0 r) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  let e : Equiv.Perm (Fin 5) := Equiv.swap 0 r
  have he0 : e 0 = r := by simp [e]
  have he3 : e 3 = 3 := original_swap_three r hr
  have he4 : e 4 = 4 := original_swap_four r hr
  have hn := h.permute_originals e he3 he4
  apply hn.S_failure_complete
  rw [← hn.quad_head_zero]
  simpa only [crossedQuadHead,he0,he3] using hfail

theorem GuardedCrossPrices.J_failure_at
    (r : Fin 5) (hr : r ∈ ({0,1,2} : Finset (Fin 5)))
    (hfail : price w base low 3 1 {4} < crossedQuadHead w low X 3 r)
    (hDr : price w base low 3 1 {r} ≤ w 3 (base 3)) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  let e : Equiv.Perm (Fin 5) := Equiv.swap 0 r
  have he0 : e 0 = r := by simp [e]
  have he3 : e 3 = 3 := original_swap_three r hr
  have he4 : e 4 = 4 := original_swap_four r hr
  have hn := h.permute_originals e he3 he4
  apply hn.J_failure_complete
  · rw [← hn.quad_head_zero]
    simpa only [crossedQuadHead,price,Finset.sum_singleton,he0,he3,he4] using hfail
  · simpa only [price,Finset.sum_singleton,he0] using hDr

/-- Full generic both-small-guards crossed endpoint.  The weakest
physical original at each tested row is chosen first in the fixed
physical tie order; no unproved head-cap or completion lemma is a field. -/
theorem GuardedCrossPrices.complete :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  classical
  obtain ⟨s,hs,hminS,_⟩ := exists_first_original_min w low 0
  by_cases hS : crossedQuadHead w low X 0 s ≤ w 0 (base 3)
  · have hSall : ∀ r ∈ ({0,1,2} : Finset (Fin 5)),
        crossedQuadHead w low X 0 r ≤ w 0 (base 3) := by
      intro r hr
      have hh := hminS r hr
      unfold crossedQuadHead at hS ⊢
      linarith
    obtain ⟨r,hr,hminJ,_⟩ := exists_first_original_min w low 3
    by_cases hJ : crossedQuadHead w low X 3 r ≤ price w base low 3 1 {4}
    · apply h.trial_complete hSall
      intro a ha
      have hh := hminJ a ha
      unfold crossedQuadHead at hJ ⊢
      linarith
    · have hDr : price w base low 3 1 {r} ≤ w 3 (base 3) := by
        obtain ⟨a,ha,hDa⟩ := h.some_D_J
        have hh := hminJ a ha
        simp only [price,Finset.sum_singleton] at hDa ⊢
        linarith
      exact h.J_failure_at r hr (lt_of_not_ge hJ) hDr
  · exact h.S_failure_at s hs (lt_of_not_ge hS)

end

end Pro22TwoClans
