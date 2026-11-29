import Pro22TwoClans.ScalarThreeOneCone

/-! The failed small-C guard in the pinned 3+1 cone proof.  This is
the shared hard/no-hard physical U/W and L/B router.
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

theorem ScalarThreeOneContext.complete_cone_small_failure
    (hcone : ∀ i : Agent, i ≠ 0 → Relation.ReflTransGen (StrictWholeEnvy w X) 1 i)
    (hE : value w 0 (X 0) < price w base low 0 1 {4})
    (a b c : Fin 5) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hABC : ({a,b,c} : Finset (Fin 5)) = {0,1,2})
    (hamax : ∀ m ∈ ({0,1,2} : Finset (Fin 5)), w 0 (low m) ≤ w 0 (low a))
    (hU : price w base low 0 1 {4} < price w base low 0 0 {3,a}) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  classical
  have ha : a ∈ ({0,1,2} : Finset (Fin 5)) := by rw [← hABC]; simp
  have hb : b ∈ ({0,1,2} : Finset (Fin 5)) := by rw [← hABC]; simp
  have hc : c ∈ ({0,1,2} : Finset (Fin 5)) := by rw [← hABC]; simp
  have ha3 : a ≠ 3 := by fin_cases a <;> simp_all
  have hb3 : b ≠ 3 := by fin_cases b <;> simp_all
  have hc3 : c ≠ 3 := by fin_cases c <;> simp_all
  have ha4 : a ≠ 4 := by fin_cases a <;> simp_all
  have hb4 : b ≠ 4 := by fin_cases b <;> simp_all
  have hc4 : c ≠ 4 := by fin_cases c <;> simp_all
  have hUold : value w 0 (X 0) < price w base low 0 0 {3,a} := hE.trans hU
  have htbc : w 0 (low b) + w 0 (low c) < w 0 (low 3) := by
    have hh := hUold
    have hold : value w 0 (X 0) = price w base low 0 0 {a,b,c} := by
      simpa [threeOneTails,hABC] using h.old_price 0 0
    rw [hold] at hh
    simp [price,hab,hac,hbc,ha3,ha3.symm] at hh
    linarith
  have hvt : w 0 (low 3) < w 0 (low 4) := by
    have hh := h.source_budget 0 1 (Or.inr rfl)
    have he := hE
    simp [threeOneTails,price] at hh he
    linarith
  have hvb : w 0 (low b) ≤ w 0 (low 4) := by linarith [h.nonnegative 0 (low c)]
  have hvc : w 0 (low c) ≤ w 0 (low 4) := by linarith [h.nonnegative 0 (low b)]
  have hplain := h.C_plain_paid hcone hE
  have hUheads := h.C_small_heads hplain a ha
  have hsmall := h.C_small_paid_on_T hcone hE
  have force_single (m : Fin 5) (hm : m = b ∨ m = c) :
      ∀ r, r ≠ 0 → price w base low r 1 {m} ≤ value w r (X r) := by
    have hm3 : m ≠ 3 := by rcases hm with rfl | rfl <;> assumption
    have hma : m ≠ a := by rcases hm with rfl | rfl <;> exact Ne.symm (by assumption)
    apply h.cone_force_D hcone {3,a} {m}
      (by simp [Finset.disjoint_left,hm3,hm3.symm,hma,hma.symm])
      (by simp [ha3,ha3.symm]) hUold (fun r _ => hUheads r)
      (fun g hg => (h.simple_heads 1 (Or.inr rfl) m 0 g hg).trans hUold.le)
      (fun r _ => h.simple_heads 1 (Or.inr rfl) m r)
  have hDsingle (r : Agent) (hr : r ≠ 0) (m : Fin 5) (hm : m ∈ ({4,b,c} : Finset (Fin 5))) :
      price w base low r 1 {m} ≤ value w r (X r) := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with hm | hm | hm
    · simpa only [hm] using h.D_free_paid_on_T r (hcone r hr)
    · exact force_single m (Or.inl hm) r hr
    · exact force_single m (Or.inr hm) r hr
  have hD0 (m : Fin 5) (hm : m ∈ ({4,b,c} : Finset (Fin 5))) :
      price w base low 0 1 {m} ≤ price w base low 0 1 {4} := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact le_rfl
    · simpa [price] using add_le_add_left hvb (w 0 (base 1))
    · simpa [price] using add_le_add_left hvc (w 0 (base 1))
  have hDdouble (r : Agent) (hr : r ≠ 0) (m n : Fin 5)
      (hm : m ∈ ({4,b,c} : Finset (Fin 5))) (hn : n ∈ ({4,b,c} : Finset (Fin 5))) (hmn : m ≠ n) :
      price w base low r 1 {m,n} ≤ value w r (X r) := by
    have hmn3 (t : Fin 5) (ht : t ∈ ({4,b,c} : Finset (Fin 5))) : t ≠ 3 := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> simp_all
    have hmna (t : Fin 5) (ht : t ∈ ({4,b,c} : Finset (Fin 5))) : t ≠ a := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at ht
      rcases ht with ht | ht | ht
      · simpa only [ht] using ha4.symm
      · simpa only [ht] using hab.symm
      · simpa only [ht] using hac.symm
    apply h.cone_force_D hcone {3,a} {m,n}
      (by simp [Finset.disjoint_left,hmn3 m hm,hmn3 n hn,(hmn3 m hm).symm,(hmn3 n hn).symm,
        hmna m hm,hmna n hn,(hmna m hm).symm,(hmna n hn).symm])
      (by simp [ha3,ha3.symm,hmn]) hUold (fun i _ => hUheads i)
      (h.two_heads 0 1 m n hmn _ (h.price_nonnegative 0 0 {3,a})
        ((hD0 m hm).trans hU.le) ((hD0 n hn).trans hU.le))
      (fun i hi => h.two_heads i 1 m n hmn _ (value_nonnegative w h.nonnegative i _)
        (hDsingle i hi m hm) (hDsingle i hi n hn)) r hr
  have hWheads (r : Agent) (hr : r ≠ 0) :
      HeadBound w r (packet base low 1 {4,b,c}) (value w r (X r)) := by
    exact h.three_heads r 1 4 b c hb4.symm hc4.symm hbc _
      (value_nonnegative w h.nonnegative r _)
      (hDdouble r hr 4 b (by simp) (by simp) hb4.symm)
      (hDdouble r hr 4 c (by simp) (by simp) hc4.symm)
      (hDdouble r hr b c (by simp) (by simp) hbc)
  by_cases hUW : HeadBound w 0 (packet base low 1 {4,b,c}) (price w base low 0 0 {3,a})
  · apply h.choose_active_pair 0 1 (by decide) (Equiv.refl Agent) rfl rfl {3,a} {4,b,c}
      (by simp [Finset.disjoint_left,ha3,hb3,hc3,ha4,hb4,hc4,hab,hac,ha3.symm,hb3.symm,hc3.symm])
      (by simp [ha3,ha3.symm,hb4,hc4,hb4.symm,hc4.symm,hbc]) hUW
    · intro g hg
      have hEW : price w base low 0 1 {4} ≤ price w base low 0 1 {4,b,c} :=
        h.price_mono 0 1 (by simp)
      exact (hUheads 0 g hg).trans (hE.le.trans hEW)
    · intro r _ _
      exact hUheads r
    · intro r hr _
      exact hWheads r hr
    · intro r _ _
      exact le_rfl
  have finish (m n : Fin 5) (hmn : (m = b ∧ n = c) ∨ (m = c ∧ n = b))
      (horder : w 0 (low n) ≤ w 0 (low m)) :
      ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
    have hm4 : m ≠ 4 := by rcases hmn with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> assumption
    have hn3 : n ≠ 3 := by rcases hmn with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> assumption
    have hm3 : m ≠ 3 := by rcases hmn with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> assumption
    have hn4 : n ≠ 4 := by rcases hmn with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> assumption
    have ham : a ≠ m := by rcases hmn with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> assumption
    have han : a ≠ n := by rcases hmn with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> assumption
    have hmnne : m ≠ n := by
      rcases hmn with ⟨hm,hn⟩ | ⟨hm,hn⟩
      · simpa only [hm,hn] using hbc
      · simpa only [hm,hn] using hbc.symm
    have hnA : n ∈ ({0,1,2} : Finset (Fin 5)) := by rcases hmn with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> assumption
    have hmW : m ∈ ({4,b,c} : Finset (Fin 5)) := by rcases hmn with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
    have hbM : w 0 (low b) ≤ w 0 (low m) := by rcases hmn with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp_all
    have hcM : w 0 (low c) ≤ w 0 (low m) := by rcases hmn with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp_all
    have hbcM : w 0 (low b) + w 0 (low c) ≤ w 0 (low 4) + w 0 (low m) := by
      rcases hmn with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> linarith
    have hWB : HeadBound w 0 (packet base low 1 {4,b,c}) (price w base low 0 1 {4,m}) := by
      apply h.three_heads 0 1 4 b c hb4.symm hc4.symm hbc _ (h.price_nonnegative 0 1 {4,m})
      · simp [price,hb4,hb4.symm,hm4,hm4.symm]; linarith
      · simp [price,hc4,hc4.symm,hm4,hm4.symm]; linarith
      · simp [price,hbc,hm4,hm4.symm]; linarith
    have hBU : price w base low 0 0 {3,a} < price w base low 0 1 {4,m} := by
      by_contra! hle
      exact hUW (fun g hg => (hWB g hg).trans hle)
    have hLmono : price w base low 0 0 {3,a} ≤ price w base low 0 0 {3,a,n} :=
      h.price_mono 0 0 (by simp)
    have hsub : ({a,n} : Finset (Fin 5)) ⊆ threeOneTails 0 := by
      intro g hg
      change g ∈ ({0,1,2} : Finset (Fin 5))
      rcases Finset.mem_insert.mp hg with hh | hh
      · rwa [hh]
      · rw [Finset.mem_singleton.mp hh]
        exact hnA
    have hLB : HeadBound w 0 (packet base low 0 {3,a,n}) (price w base low 0 1 {4,m}) := by
      apply h.three_heads 0 0 3 a n ha3.symm hn3.symm han _ (h.price_nonnegative 0 1 {4,m}) hBU.le
      · have hna := hamax n hnA
        have hh : price w base low 0 0 {3,n} ≤ price w base low 0 0 {3,a} := by
          simp [price,hn3,hn3.symm,ha3,ha3.symm]; linarith
        exact hh.trans hBU.le
      · have hh := h.source_subpacket 0 0 (Or.inl rfl) {a,n} hsub
        exact hh.trans (hUold.le.trans hBU.le)
    have hBL : HeadBound w 0 (packet base low 1 {4,m}) (price w base low 0 0 {3,a,n}) := by
      exact h.two_heads 0 1 4 m hm4.symm _ (h.price_nonnegative 0 0 {3,a,n})
        (hU.le.trans hLmono) ((hD0 m hmW).trans (hU.le.trans hLmono))
    apply h.choose_active_pair 0 1 (by decide) (Equiv.refl Agent) rfl rfl {3,a,n} {4,m}
      (by simp [Finset.disjoint_left,ha4,hm3,hm3.symm,hn4,ham,hmnne,hmnne.symm])
      (by simp [ha3,ha3.symm,hn3,hn3.symm,han,hm4,hm4.symm]) hBL hLB
    · intro r hr _
      exact h.three_heads r 0 3 a n ha3.symm hn3.symm han _ (value_nonnegative w h.nonnegative r _)
        (hsmall r hr a ha) (hsmall r hr n hnA)
        (h.source_subpacket r 0 (Or.inl rfl) {a,n} hsub)
    · intro r hr _
      exact h.two_heads r 1 4 m hm4.symm _ (value_nonnegative w h.nonnegative r _)
        (hDsingle r hr 4 (by simp)) (hDsingle r hr m hmW)
    · intro r _ _
      exact le_rfl
  rcases le_total (w 0 (low b)) (w 0 (low c)) with hbcprice | hcbprice
  · exact finish c b (Or.inr ⟨rfl,rfl⟩) hbcprice
  · exact finish b c (Or.inl ⟨rfl,rfl⟩) hcbprice

end

end Pro22TwoClans
