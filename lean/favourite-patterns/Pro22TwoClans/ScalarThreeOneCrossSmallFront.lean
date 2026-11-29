import Pro22TwoClans.ScalarThreeOneCrossSmallThreeOffersAstra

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

/-- The only unfinished branch of the shared front is concrete: the
actual J-dearer original rho and its physical mate sigma satisfy the
displayed strict mixed-head chain. -/
theorem CrossSmallPrices.complete_or_mixed_collision :
    (∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y) ∨
      ∃ rho sigma : Fin 5, ((rho = 1 ∧ sigma = 2) ∨ (rho = 2 ∧ sigma = 1)) ∧
        w 3 (low sigma) ≤ w 3 (low rho) ∧
        price w base low 3 1 {4} < price w base low 3 3 {rho} ∧
        price w base low 3 3 {rho} < price w base low 3 1 {sigma} := by
  classical
  have hs0 : (Equiv.swap (1 : Fin 5) 2) 0 = 0 := by decide
  have hs1 : (Equiv.swap (1 : Fin 5) 2) 1 = 2 := by decide
  have hs2 : (Equiv.swap (1 : Fin 5) 2) 2 = 1 := by decide
  have hs3 : (Equiv.swap (1 : Fin 5) 2) 3 = 3 := by decide
  have hs4 : (Equiv.swap (1 : Fin 5) 2) 4 = 4 := by decide
  rcases h.initial_omit_two with hdone | ⟨hLG,hLD,hS2⟩
  · exact Or.inl hdone
  rcases h.swap_remainders.initial_omit_two with hdone | ⟨_,_,hS1'⟩
  · exact Or.inl hdone
  have hS1 : w 0 (base 3) + w 0 (low 1) < price w base low 0 0 {3,0} := by
    simpa [price,hs0,hs1,hs2,hs3,hs4] using hS1'
  by_cases hEU : price w base low 0 0 {3,0} ≤ price w base low 0 1 {4}
  · exact Or.inl (h.early_E hEU hLG hLD)
  have hEU' : price w base low 0 1 {4} ≤ price w base low 0 0 {3,0} := (lt_of_not_ge hEU).le
  by_cases hT : ∀ a ∈ ({1,2} : Finset (Fin 5)), w 1 (base 3) + w 1 (low a) ≤ w 1 (base 2)
  · by_cases hJ : ∀ a ∈ ({1,2} : Finset (Fin 5)),
        w 3 (base 3) + w 3 (low a) ≤ price w base low 3 1 {4}
    · exact Or.inl (h.two_offer_trial hS1.le hS2.le (hT 1 (by decide)) (hT 2 (by decide))
        (hJ 1 (by decide)) (hJ 2 (by decide)))
    obtain ⟨rho,hrho,hmax,_⟩ := exists_first_low_max w low 3 {1,2} (by simp)
    have hquote : price w base low 3 1 {4} < price w base low 3 3 {rho} := by
      by_contra! hn
      apply hJ
      intro a ha
      have hh := hmax a ha
      simp only [price,Finset.sum_singleton] at hn ⊢
      linarith only [hh,hn]
    have hr : rho = 1 ∨ rho = 2 := by simpa using hrho
    rcases hr with rfl | rfl
    · by_cases hpaid : price w base low 3 1 {2} ≤ price w base low 3 3 {1}
      · exact Or.inl (h.three_offer_paid hEU' (hT 1 (by decide)) (hT 2 (by decide)) hquote hpaid)
      · exact Or.inr ⟨1,2,Or.inl ⟨rfl,rfl⟩,hmax 2 (by decide),hquote,lt_of_not_ge hpaid⟩
    · by_cases hpaid : price w base low 3 1 {1} ≤ price w base low 3 3 {2}
      · left
        apply h.swap_remainders.three_offer_paid
        · simpa [price,hs0,hs1,hs2,hs3,hs4] using hEU'
        · simpa [hs0,hs1,hs2,hs3,hs4] using hT 2 (by decide)
        · simpa [hs0,hs1,hs2,hs3,hs4] using hT 1 (by decide)
        · simpa [price,hs0,hs1,hs2,hs3,hs4] using hquote
        · simpa [price,hs0,hs1,hs2,hs3,hs4] using hpaid
      · exact Or.inr ⟨2,1,Or.inr ⟨rfl,rfl⟩,hmax 1 (by decide),hquote,lt_of_not_ge hpaid⟩
  · obtain ⟨a,ha,hm,_⟩ := exists_first_low_max w low 1 {1,2} (by simp)
    have hfail : w 1 (base 2) < w 1 (base 3) + w 1 (low a) := by
      by_contra! hn
      apply hT
      intro b hb
      linarith [hm b hb]
    have ha' : a = 1 ∨ a = 2 := by simpa using ha
    rcases ha' with rfl | rfl
    · exact Or.inl (h.spend_T_G_one hfail)
    · exact Or.inl (h.swap_remainders.spend_T_G_one (by simpa [hs0,hs1,hs2,hs3,hs4] using hfail))

end

end Pro22TwoClans
