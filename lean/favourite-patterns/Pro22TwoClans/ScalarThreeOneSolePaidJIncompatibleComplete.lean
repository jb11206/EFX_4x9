import Pro22TwoClans.ScalarThreeOneSolePaidJIncompatibleCuts

/-!
# Entire incompatible paid-J-small-guard family

The failed physical remainder is normalized to slot 1.  Weak S currency,
the padded-G market, actual F vetoes, and both J G-head quotes are all
proved exits.  There is no remaining scalar or opposite-source callback.

                                                
-/

set_option maxHeartbeats 8000000
set_option maxRecDepth 4000

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo

section

variable {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
  {lower : Agent → ℝ} {X : Agent → Finset Good}

theorem SolePaidJIncompatibleContext.complete
    (h : SolePaidJIncompatibleContext w B base low lower X) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  classical
  by_cases hS : price w base low 0 1 {1} ≤ price w base low 0 3 {4}
  · exact h.complete_weak_S hS
  have hS' := lt_of_not_ge hS
  by_cases hJ4 : price w base low 3 3 {4} ≤ price w base low 3 0 {3,0}
  · by_cases hJ2 : price w base low 3 3 {2} ≤ price w base low 3 0 {3,0}
    · by_cases hT4 : price w base low 1 3 {4} ≤ w 1 (base 2)
      · by_cases hT2 : price w base low 1 3 {2} ≤ w 1 (base 2)
        · exact h.complete_X_market hS' hT4 hT2 hJ4 hJ2
        · exact h.complete_F_veto 1 (Or.inl rfl) 2 (Or.inl rfl) (lt_of_not_ge hT2)
      · exact h.complete_F_veto 1 (Or.inl rfl) 4 (Or.inr rfl) (lt_of_not_ge hT4)
    · have hJ2' := lt_of_not_ge hJ2
      have hvc : w 3 (low 4) ≤ w 3 (low 2) := by
        simp [price] at hJ4 hJ2'
        linarith
      exact h.complete_G_other_quote hS' hJ2' hvc
  · exact h.complete_G_free_quote (lt_of_not_ge hJ4)

/-- The complete incompatible branch under the shared canonical
J-dearest-original entrance.  Either failing remainder is an actual
physical low; swapping their slot names leaves every good unchanged. -/
theorem SolePaidJContext.complete_incompatible
    (h : SolePaidJContext w B base low lower X)
    (hbad : ¬ (price w base low 0 1 {1} ≤ w 0 (base 3) ∧
      price w base low 0 1 {2} ≤ w 0 (base 3))) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  classical
  by_cases h1 : price w base low 0 1 {1} ≤ w 0 (base 3)
  · have h2 : w 0 (base 3) < price w base low 0 1 {2} := by
      apply lt_of_not_ge
      intro h2
      exact hbad ⟨h1,h2⟩
    let hs : SolePaidJIncompatibleContext w B base
        (fun a => low (Equiv.swap 1 2 a)) lower X :=
      ⟨h.swap_remainders,by simpa [price] using h2⟩
    exact hs.complete
  · exact (SolePaidJIncompatibleContext.complete
      (⟨h,lt_of_not_ge h1⟩ : SolePaidJIncompatibleContext w B base low lower X))

end

end Pro22TwoClans

#print axioms Pro22TwoClans.SolePaidJContext.complete_incompatible
