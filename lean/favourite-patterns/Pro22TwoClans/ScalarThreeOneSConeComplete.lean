import Pro22TwoClans.ScalarThreeOneSConeOne

/-! Complete 3+1 occupancy when both bare rows are S-reachable.
This covers the pinned common-reachable nonsource veto and both-S
chapters, including every additional permitted strict arc.
                                          -/

set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo

section

variable {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
  {lower : Agent → ℝ} {X : Agent → Finset Good}
variable (h : ScalarThreeOneContext w B base low lower X)

include h

theorem ScalarThreeOneContext.complete_S_cone
    (hScone : ∀ i : Agent, i ≠ 1 → Relation.ReflTransGen (StrictWholeEnvy w X) 0 i) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  classical
  by_cases hD : OldPaidHeads w X (insert (low 4) (X 1))
  · exact h.append_complete 1 hD
  obtain ⟨j,hj,hjreach⟩ := h.simple_failed_quote hD
  have hfree (i : Agent) : price w base low i 0 {4} ≤ value w i (X i) := by
    by_cases hi1 : i = 1
    · subst i
      exact h.C_free_paid_at_T_of_D_veto j hj
    · exact h.C_free_paid_on_S i (hScone i hi1)
  by_cases hC : OldPaidHeads w X (insert (low 4) (X 0))
  · exact h.append_complete 0 hC
  obtain ⟨R,K,hK,hcard,hquote,hheads,hRreach⟩ := h.failed_C_quote hC
  have hR1 : R = 1 := by
    by_contra hR1
    exact hRreach (hScone R hR1)
  subst R
  have hcard0 : K.card ≠ 0 := by
    intro hz
    have hnil := Finset.card_eq_zero.mp hz
    have hh : value w 1 (X 1) < price w base low 1 0 {4} := by simpa [hnil] using hquote
    exact (not_lt_of_ge (hfree 1)) hh
  have hcases : K.card = 1 ∨ K.card = 2 := by omega
  rcases hcases with hcard1 | hcard2
  · obtain ⟨p,hKp⟩ := Finset.card_eq_one.mp hcard1
    have hp : p ∈ ({0,1,2} : Finset (Fin 5)) := hK (by rw [hKp]; simp)
    have hp4 : p ≠ 4 := by fin_cases p <;> simp_all
    have hq : value w 1 (X 1) < price w base low 1 0 {4,p} := by simpa [hKp] using hquote
    obtain ⟨a,ha,hamax,_⟩ := exists_first_original_max w low 1
    have ha4 : a ≠ 4 := by fin_cases a <;> simp_all
    have hL : value w 1 (X 1) < price w base low 1 0 {4,a} := by
      have hpmax := hamax p hp
      have hle : price w base low 1 0 {4,p} ≤ price w base low 1 0 {4,a} := by
        simp [price,hp4.symm,ha4.symm]
        linarith
      exact hq.trans_le hle
    fin_cases a
    · exact h.complete_S_cone_depth_one hScone hfree j hj 0 1 2 (by decide) (by decide) (by decide)
        rfl hamax hL
    · exact h.complete_S_cone_depth_one hScone hfree j hj 1 0 2 (by decide) (by decide) (by decide)
        (by decide) hamax hL
    · exact h.complete_S_cone_depth_one hScone hfree j hj 2 0 1 (by decide) (by decide) (by decide)
        (by decide) hamax hL
    · simp at ha
    · simp at ha
  · obtain ⟨a,b,hab,hKab⟩ := Finset.card_eq_two.mp hcard2
    let R : Finset (Fin 5) := {0,1,2} \ K
    have hRc : R.card = 1 := by
      change ((({0,1,2} : Finset (Fin 5)) \ K)).card = 1
      rw [Finset.card_sdiff_of_subset hK,hcard2]
      norm_num
    obtain ⟨c,hR⟩ := Finset.card_eq_one.mp hRc
    have hcR : c ∈ R := by rw [hR]; simp
    have hcK : c ∉ K := (Finset.mem_sdiff.mp hcR).2
    have haK : a ∈ K := by rw [hKab]; simp
    have hbK : b ∈ K := by rw [hKab]; simp
    have hac : a ≠ c := fun he => hcK (he ▸ haK)
    have hbc : b ≠ c := fun he => hcK (he ▸ hbK)
    have hABC : ({a,b,c} : Finset (Fin 5)) = {0,1,2} := by
      have hh := Finset.union_sdiff_of_subset hK
      change K ∪ R = ({0,1,2} : Finset (Fin 5)) at hh
      rw [hKab,hR] at hh
      simpa only [Finset.insert_union,Finset.singleton_union] using hh
    apply h.complete_S_cone_depth_two hScone j hj a b c hab hac hbc hABC
    · simpa [hKab] using hquote
    · simpa [hKab] using hheads

end

end Pro22TwoClans
