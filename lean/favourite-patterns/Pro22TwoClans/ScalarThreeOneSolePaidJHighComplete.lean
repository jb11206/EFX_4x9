import Pro22TwoClans.ScalarThreeOneSolePaidJPairLateAstra

/-! Complete compatible J failure, when S's G pays its actual E and
both remainder D singles. All recuts have independently stated literal
heads; physical tie breaking only renames the two remainder labels. -/
set_option maxHeartbeats 1400000

namespace Pro22TwoClans
open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo

section
variable {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
  {lower : Agent → ℝ} {X : Agent → Finset Good}
variable (h : SolePaidJHighContext w B base low lower X)
include h

theorem SolePaidJHighContext.J_pair_veto
    (s41 : price w base low 0 1 {4,1} ≤ w 0 (base 3))
    (s42 : price w base low 0 1 {4,2} ≤ w 0 (base 3))
    (s12 : price w base low 0 1 {1,2} ≤ w 0 (base 3))
    (hmax : w 3 (low 2) ≤ w 3 (low 1))
    (hbad : w 3 (base 3) < price w base low 3 1 {4,1}) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  by_cases hBU : price w base low 3 0 {3,0} ≤ price w base low 3 1 {4,1}
  · exact h.complete_J_pair_high_astra hBU
  refine h.complete_J_pair_low_astra ?_ hmax hbad (le_of_not_ge hBU)
  intro k hk
  have he : k = 4 ∨ k = 1 ∨ k = 2 := by simpa using hk
  rcases he with rfl|rfl|rfl
  · exact s12
  · exact s42
  · exact s41

theorem SolePaidJHighContext.complete :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  classical
  by_cases hS : ∀ k ∈ ({4,1,2} : Finset (Fin 5)),
      price w base low 0 1 (({4,1,2} : Finset (Fin 5)).erase k) ≤ w 0 (base 3)
  · have s41 : price w base low 0 1 {4,1} ≤ w 0 (base 3) := hS 2 (by decide)
    have s42 : price w base low 0 1 {4,2} ≤ w 0 (base 3) := hS 1 (by decide)
    have s12 : price w base low 0 1 {1,2} ≤ w 0 (base 3) := hS 4 (by decide)
    by_cases hJ : ∀ k ∈ ({4,1,2} : Finset (Fin 5)),
        price w base low 3 1 (({4,1,2} : Finset (Fin 5)).erase k) ≤ w 3 (base 3)
    · exact h.complete_of_no_J_pair_veto_astra hS hJ
    · push_neg at hJ
      obtain ⟨k,hk,hbad⟩ := hJ
      have hsmall : price w base low 3 1 {1,2} ≤ w 3 (base 3) := by
        have ht := h.j.J_pad_above_remainders
        have hd := h.old.source_budget 3 1 (Or.inr rfl)
        simp [h.j.sole.receipt,price,threeOneTails] at hd ⊢
        linarith
      have hb : w 3 (base 3) < price w base low 3 1 {4,1} ∨
          w 3 (base 3) < price w base low 3 1 {4,2} := by
        have he : k = 4 ∨ k = 1 ∨ k = 2 := by simpa using hk
        rcases he with rfl|rfl|rfl
        · exact False.elim ((not_lt_of_ge hsmall) hbad)
        · exact Or.inr hbad
        · exact Or.inl hbad
      by_cases hfirst : w 3 (low 2) < w 3 (low 1) ∨
          (w 3 (low 2) = w 3 (low 1) ∧ low 1 ≤ low 2)
      · have hmax : w 3 (low 2) ≤ w 3 (low 1) := by
          rcases hfirst with hlt | ⟨heq,_⟩
          · exact hlt.le
          · exact heq.le
        refine h.J_pair_veto s41 s42 s12 hmax ?_
        rcases hb with hb|hb
        · exact hb
        · simp [price] at hb ⊢
          linarith
      · have hmax : w 3 (low 1) ≤ w 3 (low 2) :=
          le_of_not_gt (fun hlt => hfirst (Or.inl hlt))
        have hb' : w 3 (base 3) < price w base low 3 1 {4,2} := by
          rcases hb with hb|hb
          · simp [price] at hb ⊢
            linarith
          · exact hb
        have hn := h.swap_remainders
        exact hn.J_pair_veto
          (by simpa [price,Equiv.swap_apply_def] using s42)
          (by simpa [price,Equiv.swap_apply_def] using s41)
          (by simpa [price,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using s12)
          (by simpa [Equiv.swap_apply_def] using hmax)
          (by simpa [price,Equiv.swap_apply_def] using hb')
  · push_neg at hS
    obtain ⟨k,hk,hbad⟩ := hS
    exact h.S_pair_veto k hk hbad

end

theorem SolePaidJContext.complete_high_G
    {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
    {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : SolePaidJContext w B base low lower X)
    (hE : price w base low 0 1 {4} ≤ w 0 (base 3))
    (hD1 : price w base low 0 1 {1} ≤ w 0 (base 3))
    (hD2 : price w base low 0 1 {2} ≤ w 0 (base 3)) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y :=
  (show SolePaidJHighContext w B base low lower X from ⟨h,hE,hD1,hD2⟩).complete

end Pro22TwoClans

#print axioms Pro22TwoClans.SolePaidJContext.complete_high_G
