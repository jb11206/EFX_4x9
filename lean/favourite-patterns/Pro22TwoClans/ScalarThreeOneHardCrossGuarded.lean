import Pro22TwoClans.ScalarThreeOneHardCrossLiveBoundsAstra
import Pro22TwoClans.ScalarThreeOneGuardedPrices
import Pro22TwoClans.ScalarThreeOneClanGeometry

/-!
# Hard crossed guards in the actual two-clan scope

The cheap-D offending-original terminal is proved directly.  Actual
global paid-pair geometry makes every D+original cheap at T, so the
distinct-spend and coincident-spend high-T sectors cannot arise here.
The shared generic both-guards endpoint supplies the remaining guarded
case, with every physical head retained.

                                         
-/

set_option maxHeartbeats 6000000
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
variable (h : HardCrossContext w B base low lower X)

include h

theorem HardCrossContext.guarded_prices
    (hS : ∀ a ∈ ({0,1,2} : Finset (Fin 5)), price w base low 0 0 {3,a} ≤ w 0 (base 3))
    (hJ : ∀ a ∈ ({0,1,2} : Finset (Fin 5)), price w base low 3 0 {3,a} ≤ w 3 (base 3)) :
    GuardedCrossPrices w B base low lower X := by
  have hp : price w base low 0 0 {3} ≤ w 0 (base 3) := by
    have hh := hS 0 (by decide)
    have hn := h.old.nonnegative 0 (low 0)
    simp [price] at hh ⊢
    linarith
  exact {
    old := h.old
    S_gain := h.S_gain
    T_gain := h.T_gain
    T_buys_G := h.T_buys_G
    D_whole_I := h.D_le_C_old_I
    hardD := h.hardD
    freeT := h.old.simple_pad_ge_free
    smallS := hS
    smallJ := hJ
    smallT := h.force_small_C hp 1 (Or.inl rfl)
    smallI := h.force_small_C hp 2 (Or.inr rfl)
    some_D_J := ⟨0,by decide,by
      simpa [h.receipt,threeOneTails,price] using h.force_D_original 3 (Or.inr rfl) 0 (by decide)⟩ }

theorem HardCrossContext.complete_both_guards
    (hS : ∀ a ∈ ({0,1,2} : Finset (Fin 5)), price w base low 0 0 {3,a} ≤ w 0 (base 3))
    (hJ : ∀ a ∈ ({0,1,2} : Finset (Fin 5)), price w base low 3 0 {3,a} ≤ w 3 (base 3)) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y :=
  (h.guarded_prices hS hJ).complete

theorem HardCrossContext.J_offender_cheap_D_complete
    (hbad : w 3 (base 3) < price w base low 3 0 {3,0})
    (hcheap : price w base low 1 1 {0} ≤ w 1 (base 2)) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  let e : Agent → Agent := ![3,2,0,1]
  let K : Agent → Finset (Fin 5) := ![{1},{2},{4},{3,0}]
  apply h.finish_layout e (by decide) K (by decide) (by decide)
  intro i j hij a ha
  have nb0 := h.old.nonnegative i (base 0)
  have nb1 := h.old.nonnegative i (base 1)
  have nb2 := h.old.nonnegative i (base 2)
  have nb3 := h.old.nonnegative i (base 3)
  have nl0 := h.old.nonnegative i (low 0)
  have nl1 := h.old.nonnegative i (low 1)
  have nl2 := h.old.nonnegative i (low 2)
  have nl3 := h.old.nonnegative i (low 3)
  have nl4 := h.old.nonnegative i (low 4)
  have oldC := h.old.source_budget i 0 (Or.inl rfl)
  have oldD := h.old.source_budget i 1 (Or.inr rfl)
  have gainS := h.S_gain
  have gainT := h.T_gain
  have floorSF := h.S_buys_F
  have floorTG := h.T_buys_G
  have floorIG := h.I_buys_G
  have floorJF := h.J_buys_F
  have freeI := h.D_free_I
  have freeJ := h.C_free_J
  have hardI := h.hardC
  have hardJ := h.hardD
  have capI := h.original_le_free_I 0 (by decide)
  have capS := h.force_D_original 0 (Or.inl rfl) 0 (by decide)
  rcases astraTableRows j with rfl | rfl | rfl | rfl <;> simp [K] at ha
  all_goals
    rcases astraTableLows a with rfl | rfl | rfl | rfl | rfl <;> simp at ha
  all_goals
    rcases astraTableRows i with rfl | rfl | rfl | rfl <;>
      simp (disch := decide) [e,K,price,threeOneTails,h.old.old_price,Finset.erase_insert_of_ne] at * <;> linarith

theorem HardCrossContext.complete_J_failure_of_D_bounds
    (hbad : ¬ ∀ a ∈ ({0,1,2} : Finset (Fin 5)),
      price w base low 3 0 {3,a} ≤ w 3 (base 3))
    (hcheap : ∀ a ∈ ({0,1,2} : Finset (Fin 5)),
      price w base low 1 1 {a} ≤ w 1 (base 2)) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  classical
  push_neg at hbad
  obtain ⟨a,ha,haBad⟩ := hbad
  obtain ⟨p,hp,hmax,_⟩ := exists_first_original_max w low 3
  have ha3 : a ≠ 3 := by fin_cases a <;> simp_all
  have hp3 : p ≠ 3 := by fin_cases p <;> simp_all
  have hbadP : w 3 (base 3) < price w base low 3 0 {3,p} := by
    have hh := hmax a ha
    simp [price,ha3,ha3.symm,hp3,hp3.symm] at haBad ⊢
    linarith
  let e : Equiv.Perm (Fin 5) := Equiv.swap 0 p
  have he0 : e 0 = p := by simp [e]
  have he3 : e 3 = 3 := original_swap_three p hp
  have he4 : e 4 = 4 := original_swap_four p hp
  have hn := h.permute_originals e he3 he4
  apply hn.J_offender_cheap_D_complete
  · change w 3 (base 3) < price w base (fun a => low (e a)) 3 0 {3,0}
    simpa [price,he3,he0,hp3,hp3.symm] using hbadP
  · change price w base (fun a => low (e a)) 1 1 {0} ≤ w 1 (base 2)
    simpa [price,he0] using hcheap p hp

end

end Pro22TwoClans
