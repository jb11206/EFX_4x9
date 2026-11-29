import Pro22TwoClans.ScalarThreeOneSCone

/-! The actual depth-two C reset in the S-cone 3+1 sector.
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

theorem ScalarThreeOneContext.complete_S_cone_depth_two
    (hScone : ∀ i : Agent, i ≠ 1 → Relation.ReflTransGen (StrictWholeEnvy w X) 0 i)
    (j : Agent) (hj : value w j (X j) < price w base low j 1 {4})
    (a b c : Fin 5) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hABC : ({a,b,c} : Finset (Fin 5)) = {0,1,2})
    (hL : value w 1 (X 1) < price w base low 1 0 {4,a,b})
    (hLH : OldPaidHeads w X (packet base low 0 {4,a,b})) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  have ha : a ∈ ({0,1,2} : Finset (Fin 5)) := by rw [← hABC]; simp
  have hb : b ∈ ({0,1,2} : Finset (Fin 5)) := by rw [← hABC]; simp
  have hc : c ∈ ({0,1,2} : Finset (Fin 5)) := by rw [← hABC]; simp
  have ha3 : a ≠ 3 := by fin_cases a <;> simp_all
  have hb3 : b ≠ 3 := by fin_cases b <;> simp_all
  have hc3 : c ≠ 3 := by fin_cases c <;> simp_all
  have ha4 : a ≠ 4 := by fin_cases a <;> simp_all
  have hb4 : b ≠ 4 := by fin_cases b <;> simp_all
  have hc4 : c ≠ 4 := by fin_cases c <;> simp_all
  have hcv : w 1 (low c) < w 1 (low 4) := by
    have hsource := h.source_budget 1 0 (Or.inl rfl)
    have hquote := hL
    have hold : price w base low 1 0 (threeOneTails 0) = price w base low 1 0 {a,b,c} := by
      simp [threeOneTails,hABC]
    rw [hold] at hsource
    simp [price,hab,hac,hbc,ha4.symm,hb4.symm] at hsource hquote
    linarith
  have hDcT : price w base low 1 1 {c} ≤ value w 1 (X 1) := by
    rw [h.old_price 1 1]
    simp [threeOneTails,price]
    linarith [h.simple_pad_ge_free]
  have hDc (r : Agent) (hr : r ≠ 1) : price w base low r 1 {c} ≤ value w r (X r) := by
    exact h.force_D_on_S {4,a,b} {c}
      (by simp [Finset.disjoint_left,hc4.symm,hac,hbc])
      (by simp [ha4.symm,hb4.symm,hab]) hL hLH (h.simple_heads 1 (Or.inr rfl) c) r (hScone r hr)
  have hSj := (h.source_reach j).resolve_right (h.no_reachable_D_quote j hj)
  obtain ⟨h1j,e,he1,hej,hother⟩ := h.cross_S_root j hSj
  apply h.choose_active_pair 1 j h1j e he1 hej {4,a,b} {3,c}
    (by simp [Finset.disjoint_left,ha3,hb3,hc4.symm,hac,hbc])
    (by simp [ha4.symm,hb4.symm,hab,hc3.symm])
  · exact h.two_heads 1 1 3 c hc3.symm _ (h.price_nonnegative 1 0 {4,a,b})
      (by simpa [h.old_price 1 1,threeOneTails] using hL.le) (hDcT.trans hL.le)
  · intro g hg
    have hTW : value w 1 (X 1) ≤ price w base low 1 1 {3,c} := by
      rw [h.old_price 1 1]
      simpa [threeOneTails] using h.price_mono 1 1 (show ({3} : Finset (Fin 5)) ⊆ {3,c} by simp)
    exact (hLH 1 g hg).trans hTW
  · intro r _ _
    exact hLH r
  · intro r hr _
    exact h.two_heads r 1 3 c hc3.symm _ (value_nonnegative w h.nonnegative r _)
      (by simpa [threeOneTails] using h.source_budget r 1 (Or.inr rfl)) (hDc r hr)
  · exact hother

end

end Pro22TwoClans
