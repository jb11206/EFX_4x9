import Pro22TwoClans.ScalarThreeOneSolePaidJHighComplete
import Pro22TwoClans.ScalarThreeOneSolePaidJLowComplete
import Pro22TwoClans.ScalarThreeOneSolePaidJIncompatibleComplete

/-! Complete J-small-guard failure in the no-hard sole-S market.
The physical J-dearest original is selected with the fixed physical tie
order before relabeling.  Both compatible price regions and every
incompatible opposite-source repair are discharged.  UNCHECKED. -/

set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo

theorem SolePaidJContext.complete
    {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
    {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : SolePaidJContext w B base low lower X) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  by_cases hc : price w base low 0 1 {1} ≤ w 0 (base 3) ∧
      price w base low 0 1 {2} ≤ w 0 (base 3)
  · by_cases he : price w base low 0 1 {4} ≤ w 0 (base 3)
    · exact h.complete_high_G he hc.1 hc.2
    · exact h.complete_compatible_low_G hc.1 hc.2 (lt_of_not_ge he)
  · exact h.complete_incompatible hc

theorem SolePaidContext.complete_J_failure
    {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
    {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : SolePaidContext w B base low lower X)
    (hbad : ¬ ∀ a ∈ ({0,1,2} : Finset (Fin 5)),
      price w base low 3 0 {3,a} ≤ w 3 (base 3)) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  classical
  push_neg at hbad
  obtain ⟨a,ha,haq⟩ := hbad
  obtain ⟨p,hp,hmax,_⟩ := exists_first_original_max w low 3
  have ha3 : a ≠ 3 := by fin_cases a <;> simp_all
  have hp3 : p ≠ 3 := by fin_cases p <;> simp_all
  have hq : w 3 (base 3) < price w base low 3 0 {3,p} := by
    have hh := hmax a ha
    simp [price,ha3,ha3.symm,hp3,hp3.symm] at haq ⊢
    linarith
  let e : Equiv.Perm (Fin 5) := Equiv.swap 0 p
  have he0 : e 0 = p := by simp [e]
  have he3 : e 3 = 3 := original_swap_three p hp
  have he4 : e 4 = 4 := original_swap_four p hp
  let hn : SolePaidJContext w B base (fun k => low (e k)) lower X := {
    sole := h.permute_originals e he3 he4
    maximum_J := original_max_after_swap w low 3 p hp hmax
    offender_J := by simpa [price,he0,he3,hp3,hp3.symm] using hq }
  exact hn.complete

end Pro22TwoClans
