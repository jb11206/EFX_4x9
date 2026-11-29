import Pro22TwoClans.ScalarThreeOneConeSmall

/-! Guarded small-C invoices and the failed large invoice in the
pinned 3+1 T-cone proof. UNCHECKED pending the pinned Lean replay. -/

set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo

private theorem scalarConeGuardErase0 : ({3,0,1,2} : Finset (Fin 5)).erase 0 = {3,1,2} := by decide
private theorem scalarConeGuardErase1 : ({3,0,1,2} : Finset (Fin 5)).erase 1 = {3,0,2} := by decide
private theorem scalarConeGuardErase2 : ({3,0,1,2} : Finset (Fin 5)).erase 2 = {3,0,1} := by decide
private theorem scalarConeGuardErase3 : ({3,0,1,2} : Finset (Fin 5)).erase 3 = {0,1,2} := by decide
attribute [local simp] scalarConeGuardErase0 scalarConeGuardErase1 scalarConeGuardErase2 scalarConeGuardErase3

section

variable {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
  {lower : Agent → ℝ} {X : Agent → Finset Good}
variable (h : ScalarThreeOneContext w B base low lower X)

include h

theorem ScalarThreeOneContext.C_triple_guarded_heads
    (hcone : ∀ i : Agent, i ≠ 0 → Relation.ReflTransGen (StrictWholeEnvy w X) 1 i)
    (hE : value w 0 (X 0) < price w base low 0 1 {4})
    (hguard : ∀ a ∈ ({0,1,2} : Finset (Fin 5)), price w base low 0 0 {3,a} ≤ price w base low 0 1 {4})
    (a b : Fin 5) (ha : a ∈ ({0,1,2} : Finset (Fin 5)))
    (hb : b ∈ ({0,1,2} : Finset (Fin 5))) (hab : a ≠ b) (i : Agent) :
    HeadBound w i (packet base low 0 {3,a,b})
      (if i = 0 then price w base low 0 1 {4} else value w i (X i)) := by
  have ha3 : a ≠ 3 := by fin_cases a <;> simp_all
  have hb3 : b ≠ 3 := by fin_cases b <;> simp_all
  have hsub : ({a,b} : Finset (Fin 5)) ⊆ threeOneTails 0 := by
    intro g hg
    change g ∈ ({0,1,2} : Finset (Fin 5))
    rcases Finset.mem_insert.mp hg with hh | hh
    · rw [hh]
      exact ha
    · rw [Finset.mem_singleton.mp hh]
      exact hb
  have hpair := h.source_subpacket i 0 (Or.inl rfl) {a,b} hsub
  by_cases hi0 : i = 0
  · subst i
    simp only [if_pos rfl]
    exact h.three_heads 0 0 3 a b ha3.symm hb3.symm hab _ (h.price_nonnegative 0 1 {4})
      (hguard a ha) (hguard b hb) (hpair.trans hE.le)
  · simp only [hi0,if_false]
    exact h.three_heads i 0 3 a b ha3.symm hb3.symm hab _ (value_nonnegative w h.nonnegative i _)
      (h.C_small_paid_on_T hcone hE i hi0 a ha)
      (h.C_small_paid_on_T hcone hE i hi0 b hb) hpair

theorem ScalarThreeOneContext.C_triple_paid_on_T
    (hcone : ∀ i : Agent, i ≠ 0 → Relation.ReflTransGen (StrictWholeEnvy w X) 1 i)
    (hE : value w 0 (X 0) < price w base low 0 1 {4})
    (hguard : ∀ a ∈ ({0,1,2} : Finset (Fin 5)), price w base low 0 0 {3,a} ≤ price w base low 0 1 {4})
    (a b : Fin 5) (ha : a ∈ ({0,1,2} : Finset (Fin 5)))
    (hb : b ∈ ({0,1,2} : Finset (Fin 5))) (hab : a ≠ b) :
    ∀ i, i ≠ 0 → price w base low i 0 {3,a,b} ≤ value w i (X i) := by
  have ha3 : a ≠ 3 := by fin_cases a <;> simp_all
  have hb3 : b ≠ 3 := by fin_cases b <;> simp_all
  have ha4 : a ≠ 4 := by fin_cases a <;> simp_all
  have hb4 : b ≠ 4 := by fin_cases b <;> simp_all
  apply h.cone_force_C hcone hE {3,a,b} (by simp [ha4.symm,hb4.symm])
    (by simp [ha3.symm,hb3.symm,hab])
  · simpa using h.C_triple_guarded_heads hcone hE hguard a b ha hb hab 0
  · intro r hr
    simpa only [hr,if_false] using h.C_triple_guarded_heads hcone hE hguard a b ha hb hab r

theorem ScalarThreeOneContext.C_full_heads_on_T
    (hcone : ∀ i : Agent, i ≠ 0 → Relation.ReflTransGen (StrictWholeEnvy w X) 1 i)
    (hE : value w 0 (X 0) < price w base low 0 1 {4})
    (hguard : ∀ a ∈ ({0,1,2} : Finset (Fin 5)), price w base low 0 0 {3,a} ≤ price w base low 0 1 {4}) :
    ∀ i, i ≠ 0 → HeadBound w i (packet base low 0 {3,0,1,2}) (value w i (X i)) := by
  intro i hi
  apply packet_head_bound h.inventory w h.premium i 0 {3,0,1,2} _ (value_nonnegative w h.nonnegative i _)
  intro a ha
  fin_cases a
  · simpa using h.C_triple_paid_on_T hcone hE hguard 1 2 (by decide) (by decide) (by decide) i hi
  · simpa using h.C_triple_paid_on_T hcone hE hguard 0 2 (by decide) (by decide) (by decide) i hi
  · simpa using h.C_triple_paid_on_T hcone hE hguard 0 1 (by decide) (by decide) (by decide) i hi
  · simpa [threeOneTails] using h.source_budget i 0 (Or.inl rfl)
  · simp at ha

theorem ScalarThreeOneContext.complete_cone_large_failure
    (hcone : ∀ i : Agent, i ≠ 0 → Relation.ReflTransGen (StrictWholeEnvy w X) 1 i)
    (hE : value w 0 (X 0) < price w base low 0 1 {4})
    (hguard : ∀ a ∈ ({0,1,2} : Finset (Fin 5)), price w base low 0 0 {3,a} ≤ price w base low 0 1 {4})
    (a b c : Fin 5) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hABC : ({a,b,c} : Finset (Fin 5)) = {0,1,2})
    (hL : price w base low 0 1 {4} < price w base low 0 0 {3,a,b}) :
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
  have hLold := hE.trans hL
  have hLheads0 : HeadBound w 0 (packet base low 0 {3,a,b}) (price w base low 0 1 {4}) := by
    simpa using h.C_triple_guarded_heads hcone hE hguard a b ha hb hab 0
  have hLheads (r : Agent) (hr : r ≠ 0) :
      HeadBound w r (packet base low 0 {3,a,b}) (value w r (X r)) := by
    simpa only [hr,if_false] using h.C_triple_guarded_heads hcone hE hguard a b ha hb hab r
  have hDc : ∀ r, r ≠ 0 → price w base low r 1 {c} ≤ value w r (X r) := by
    apply h.cone_force_D hcone {3,a,b} {c}
      (by simp [Finset.disjoint_left,hc3,hc3.symm,hac,hbc])
      (by simp [ha3.symm,hb3.symm,hab]) hLold hLheads
      (fun g hg => (h.simple_heads 1 (Or.inr rfl) c 0 g hg).trans hLold.le)
      (fun r _ => h.simple_heads 1 (Or.inr rfl) c r)
  have hct : w 0 (low c) < w 0 (low 3) := by
    have hh := hLold
    have hold : value w 0 (X 0) = price w base low 0 0 {a,b,c} := by
      simpa [threeOneTails,hABC] using h.old_price 0 0
    rw [hold] at hh
    simp [price,hab,hac,hbc,ha3.symm,hb3.symm] at hh
    linarith
  have htv : w 0 (low 3) < w 0 (low 4) := by
    have hh := h.source_budget 0 1 (Or.inr rfl)
    have he := hE
    simp [threeOneTails,price] at hh he
    linarith
  have hDcE : price w base low 0 1 {c} ≤ price w base low 0 1 {4} := by
    simp [price]
    linarith
  apply h.choose_active_pair 0 1 (by decide) (Equiv.refl Agent) rfl rfl {3,a,b} {4,c}
    (by simp [Finset.disjoint_left,ha4,hb4,hc3.symm,hac,hbc])
    (by simp [ha3.symm,hb3.symm,hab,hc4.symm])
    (h.two_heads 0 1 4 c hc4.symm _ (h.price_nonnegative 0 0 {3,a,b}) hL.le (hDcE.trans hL.le))
  · intro g hg
    exact (hLheads0 g hg).trans (h.price_mono 0 1 (by simp))
  · intro r hr _
    exact hLheads r hr
  · intro r hr _
    exact h.two_heads r 1 4 c hc4.symm _ (value_nonnegative w h.nonnegative r _)
      (h.D_free_paid_on_T r (hcone r hr)) (hDc r hr)
  · intro r _ _
    exact le_rfl

theorem ScalarThreeOneContext.complete_cone_guarded
    (hcone : ∀ i : Agent, i ≠ 0 → Relation.ReflTransGen (StrictWholeEnvy w X) 1 i)
    (hE : value w 0 (X 0) < price w base low 0 1 {4})
    (hguard : ∀ a ∈ ({0,1,2} : Finset (Fin 5)), price w base low 0 0 {3,a} ≤ price w base low 0 1 {4})
    (R : Agent) (hR : R ≠ 0) (hRD : w R (base 1) ≤ price w base low R 0 {3,0,1,2}) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  classical
  by_cases hhead : HeadBound w 0 (packet base low 0 {3,0,1,2}) (price w base low 0 1 {4})
  · obtain ⟨_,e,heR,he0,hother⟩ := h.cross_T_root R (hcone R hR)
    refine h.finish_active_pair R 0 hR e heR he0 {3,0,1,2} {4} (by decide) (by norm_num) ?_ hhead ?_ ?_ ?_
    · apply packet_head_bound h.inventory w h.premium R 1 {4} _ (h.price_nonnegative R 0 {3,0,1,2})
      intro a ha
      have he := Finset.mem_singleton.mp ha
      subst a
      simpa [price] using hRD
    · intro r _ hr0
      exact h.C_full_heads_on_T hcone hE hguard r hr0
    · intro r _ _
      exact h.simple_heads 1 (Or.inr rfl) 4 r
    · exact hother
  have hbad : ¬ ∀ a ∈ ({3,0,1,2} : Finset (Fin 5)),
      price w base low 0 0 (({3,0,1,2} : Finset (Fin 5)).erase a) ≤ price w base low 0 1 {4} := by
    intro hh
    exact hhead (packet_head_bound h.inventory w h.premium 0 0 {3,0,1,2} _
      (h.price_nonnegative 0 1 {4}) hh)
  push_neg at hbad
  obtain ⟨a,ha,hh⟩ := hbad
  fin_cases a
  · apply h.complete_cone_large_failure hcone hE hguard 1 2 0 (by decide) (by decide) (by decide)
      (by decide)
    simpa using hh
  · apply h.complete_cone_large_failure hcone hE hguard 0 2 1 (by decide) (by decide) (by decide)
      (by decide)
    simpa using hh
  · apply h.complete_cone_large_failure hcone hE hguard 0 1 2 (by decide) (by decide) (by decide) rfl
    simpa using hh
  · have hp := (h.source_budget 0 0 (Or.inl rfl)).trans hE.le
    have hh' : price w base low 0 1 {4} < price w base low 0 0 {0,1,2} := by simpa using hh
    exact False.elim ((not_lt_of_ge (by simpa [threeOneTails] using hp)) hh')
  · simp at ha

end

end Pro22TwoClans
