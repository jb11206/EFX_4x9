import Pro22TwoClans.ScalarThreeOneConeGuarded
import Pro22TwoClans.ScalarThreeOneHardCrossBudgets

/-!
Complete generic 3+1 T-cone occupancy.  The hard and no-hard chapters
share the same actual final recuts; a literal C reset supplies the
recipient who pays the raw D invoice in the guarded first attempt.
                                                            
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

/-- The whole hard/no-hard cone sector, including all shared bare-path
topologies: both bare rows are T-reachable, with no restriction on the
remaining old arcs. No completion callback is assumed. -/
theorem ScalarThreeOneContext.complete_T_cone
    (hcone : ∀ i : Agent, i ≠ 0 → Relation.ReflTransGen (StrictWholeEnvy w X) 1 i) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  classical
  by_cases hD : OldPaidHeads w X (insert (low 4) (X 1))
  · exact h.append_complete 1 hD
  obtain ⟨j,hj,hjreach⟩ := h.simple_failed_quote hD
  have hj0 : j = 0 := by
    by_contra hj0
    exact hjreach (hcone j hj0)
  have hE : value w 0 (X 0) < price w base low 0 1 {4} := by simpa only [hj0] using hj
  by_cases hC : OldPaidHeads w X (insert (low 4) (X 0))
  · exact h.append_complete 0 hC
  obtain ⟨R,K,hK,hKcard,hquote,hheads,hRreach⟩ := h.failed_C_quote hC
  have hR0 : R ≠ 0 := by
    intro he
    subst R
    exact hRreach Relation.ReflTransGen.refl
  have h4K : (4 : Fin 5) ∉ K := by
    intro hh
    have hh' := hK hh
    norm_num at hh'
  have hCK : w R (base 1) ≤ price w base low R 0 K := by
    have hDE := h.D_free_paid_on_T R (hcone R hR0)
    simp [price,h4K] at hquote hDE ⊢
    linarith
  have hRD : w R (base 1) ≤ price w base low R 0 {3,0,1,2} := by
    exact hCK.trans (h.price_mono R 0 (hK.trans (by simp)))
  by_cases hguard : ∀ a ∈ ({0,1,2} : Finset (Fin 5)),
      price w base low 0 0 {3,a} ≤ price w base low 0 1 {4}
  · exact h.complete_cone_guarded hcone hE hguard R hR0 hRD
  push_neg at hguard
  obtain ⟨m,hm,hfail⟩ := hguard
  obtain ⟨a,ha,hamax,_⟩ := exists_first_original_max w low 0
  have ha3 : a ≠ 3 := by fin_cases a <;> simp_all
  have hm3 : m ≠ 3 := by fin_cases m <;> simp_all
  have hU : price w base low 0 1 {4} < price w base low 0 0 {3,a} := by
    have hma := hamax m hm
    have hma' : price w base low 0 0 {3,m} ≤ price w base low 0 0 {3,a} := by
      simp [price,ha3,ha3.symm,hm3,hm3.symm]
      linarith
    exact hfail.trans_le hma'
  fin_cases a
  · exact h.complete_cone_small_failure hcone hE 0 1 2 (by decide) (by decide) (by decide)
      rfl hamax hU
  · exact h.complete_cone_small_failure hcone hE 1 0 2 (by decide) (by decide) (by decide)
      (by decide) hamax hU
  · exact h.complete_cone_small_failure hcone hE 2 0 1 (by decide) (by decide) (by decide)
      (by decide) hamax hU
  · simp at ha
  · simp at ha

end

end Pro22TwoClans
