import Pro22TwoClans.ScalarThreeOneDisjoint
import Pro22TwoClans.ScalarThreeOneHardCrossBudgets

/-! Global minimum physical C resets in the no-hard disjoint 3+1
market.  The one- and two-original witnesses are obtained from actual
unpaid deletions.  UNCHECKED pending pinned Lean replay. -/

set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo

structure NoHardThreeOneContext (w : Valuation) (B : Finset Good)
    (base : Agent → Good) (low : Fin 5 → Good) (lower : Agent → ℝ)
    (X : Agent → Finset Good) : Prop where
  disjoint : DisjointThreeOneContext w B base low lower X
  free_paid : ∀ i, price w base low i 0 {4} ≤ value w i (X i)

section

variable {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
  {lower : Agent → ℝ} {X : Agent → Finset Good}
variable (h : NoHardThreeOneContext w B base low lower X)

include h

theorem NoHardThreeOneContext.left_old_le_G (i : Agent) (hi : i = 0 ∨ i = 3) :
    value w i (X i) ≤ w i (base 3) := by
  rcases hi with rfl | rfl
  · exact h.disjoint.S_gain.le
  · simp [h.disjoint.old.old_price,threeOneTails,price]

theorem NoHardThreeOneContext.first_left (i : Agent) (hi : i = 0 ∨ i = 3)
    (a : Fin 5) (ha : a ∈ ({0,1,2} : Finset (Fin 5))) :
    price w base low i 0 {4,a} ≤ value w i (X i) :=
  h.disjoint.old.C_first_paid_on_S h.free_paid i (h.disjoint.S_reaches i hi) a ha

theorem NoHardThreeOneContext.D_free_right (i : Agent) (hi : i = 1 ∨ i = 2) :
    price w base low i 1 {4} ≤ value w i (X i) :=
  h.disjoint.old.D_free_paid_on_T i (h.disjoint.T_reaches i hi)

theorem NoHardThreeOneContext.free_gt_pad_at_D_veto (j : Agent)
    (hj : value w j (X j) < price w base low j 1 {4}) :
    w j (low 3) < w j (low 4) := by
  have hh := h.disjoint.old.source_budget j 1 (Or.inr rfl)
  simp [price,threeOneTails] at hh hj
  linarith

theorem NoHardThreeOneContext.plain_at_D_veto (j : Agent)
    (hj : value w j (X j) < price w base low j 1 {4}) :
    price w base low j 0 {3} ≤ value w j (X j) := by
  have hh := h.free_paid j
  have ht := h.free_gt_pad_at_D_veto j hj
  simp only [price,Finset.sum_singleton] at hh ⊢
  linarith

theorem NoHardThreeOneContext.small_at_D_veto (j : Agent) (hjl : j = 0 ∨ j = 3)
    (hj : value w j (X j) < price w base low j 1 {4})
    (a : Fin 5) (ha : a ∈ ({0,1,2} : Finset (Fin 5))) :
    price w base low j 0 {3,a} ≤ value w j (X j) := by
  have hh := h.first_left j hjl a ha
  have ht := h.free_gt_pad_at_D_veto j hj
  have ha3 : a ≠ 3 := by fin_cases a <;> simp_all
  have ha4 : a ≠ 4 := by fin_cases a <;> simp_all
  simp [price,ha3,ha3.symm,ha4,ha4.symm] at hh ⊢
  linarith

theorem NoHardThreeOneContext.plain_right (j : Agent) (hjl : j = 0 ∨ j = 3)
    (hj : value w j (X j) < price w base low j 1 {4}) :
    ∀ i, i = 1 ∨ i = 2 → price w base low i 0 {3} ≤ value w i (X i) := by
  exact h.disjoint.force_C j hjl {3} {4} (by decide) (by norm_num) hj
    (h.disjoint.old.simple_heads 0 (Or.inl rfl) 3)
    (h.disjoint.old.simple_heads 1 (Or.inr rfl) 4)

theorem NoHardThreeOneContext.small_right (j : Agent) (hjl : j = 0 ∨ j = 3)
    (hj : value w j (X j) < price w base low j 1 {4})
    (hplain : ∀ r, r = 0 ∨ r = 3 → r ≠ j → price w base low r 0 {3} ≤ w r (base 3))
    (a : Fin 5) (ha : a ∈ ({0,1,2} : Finset (Fin 5))) :
    ∀ i, i = 1 ∨ i = 2 → price w base low i 0 {3,a} ≤ value w i (X i) := by
  have ha3 : a ≠ 3 := by fin_cases a <;> simp_all
  have ha4 : a ≠ 4 := by fin_cases a <;> simp_all
  have hCa (r : Agent) := h.disjoint.old.source_subpacket r 0 (Or.inl rfl) {a}
    (by simp [threeOneTails,ha])
  apply h.disjoint.force_C_with_G j hjl {3,a} {4}
    (by simp [ha4,ha4.symm]) (by simp [ha3,ha3.symm]) hj
  · exact h.disjoint.old.two_heads j 0 3 a ha3.symm _
      (value_nonnegative w h.disjoint.old.nonnegative j _) (h.plain_at_D_veto j hj) (hCa j)
  · intro r hr
    exact h.disjoint.old.two_heads r 0 3 a ha3.symm _
      (value_nonnegative w h.disjoint.old.nonnegative r _) (h.plain_right j hjl hj r hr) (hCa r)
  · intro r hr hrj
    exact h.disjoint.old.two_heads r 0 3 a ha3.symm _
      (h.disjoint.old.nonnegative r _) (hplain r hr hrj) ((hCa r).trans (h.left_old_le_G r hr))
  · exact h.disjoint.old.simple_heads 1 (Or.inr rfl) 4

/-- A genuinely global first-depth choice: a depth-two witness is used
only when every physical first-depth quote is old-paid at every row. -/
theorem NoHardThreeOneContext.minimum_C
    (hbad : ¬ OldPaidHeads w X (insert (low 4) (X 0))) :
    ∃ (i : Agent) (K : Finset (Fin 5)), (i = 1 ∨ i = 2) ∧ K ⊆ {0,1,2} ∧
      (K.card = 1 ∨ (K.card = 2 ∧
        ∀ r a, a ∈ ({0,1,2} : Finset (Fin 5)) → price w base low r 0 {4,a} ≤ value w r (X r))) ∧
      value w i (X i) < price w base low i 0 (insert 4 K) ∧
      OldPaidHeads w X (packet base low 0 (insert 4 K)) := by
  classical
  by_cases hfirst : ∀ r a, a ∈ ({0,1,2} : Finset (Fin 5)) →
      price w base low r 0 {4,a} ≤ value w r (X r)
  · obtain ⟨i,K,hK,hcard,hq,hheads,hreach⟩ := h.disjoint.old.failed_C_quote hbad
    have hi : i = 1 ∨ i = 2 := by
      by_contra hn
      have hil : i = 0 ∨ i = 3 := by fin_cases i <;> simp_all
      exact hreach (h.disjoint.S_reaches i hil)
    have hc0 : K.card ≠ 0 := by
      intro he
      have hnil := Finset.card_eq_zero.mp he
      have hq' : value w i (X i) < price w base low i 0 {4} := by simpa [hnil] using hq
      exact (not_lt_of_ge (h.free_paid i)) hq'
    have hc1 : K.card ≠ 1 := by
      intro he
      obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp he
      have ha : a ∈ ({0,1,2} : Finset (Fin 5)) := hK (by simp)
      exact (not_lt_of_ge (hfirst i a ha)) (by simpa using hq)
    exact ⟨i,K,hi,hK,Or.inr ⟨by omega,hfirst⟩,hq,hheads⟩
  · push_neg at hfirst
    obtain ⟨i,a,ha,hq⟩ := hfirst
    have hh := h.disjoint.old.C_first_heads h.free_paid a ha
    have hn := h.disjoint.old.no_reachable_C_quote i {a} (by simpa using ha)
      (by simp) (by simpa using hq) (by simpa using hh)
    have hi : i = 1 ∨ i = 2 := by
      by_contra hn'
      have hil : i = 0 ∨ i = 3 := by fin_cases i <;> simp_all
      exact hn (h.disjoint.S_reaches i hil)
    exact ⟨i,{a},hi,by simpa using ha,Or.inl (by simp),by simpa using hq,by simpa using hh⟩

theorem NoHardThreeOneContext.witness_raw_D
    (i : Agent) (hi : i = 1 ∨ i = 2) (K : Finset (Fin 5))
    (hK : K ⊆ ({0,1,2} : Finset (Fin 5)))
    (hq : value w i (X i) < price w base low i 0 (insert 4 K)) :
    w i (base 1) < price w base low i 0 K := by
  have h4 : (4 : Fin 5) ∉ K := fun hm => by have hh := hK hm; norm_num at hh
  have hd := h.D_free_right i hi
  simp [price,h4] at hq hd ⊢
  linarith

theorem NoHardThreeOneContext.free_gt_omitted
    (i : Agent) (K : Finset (Fin 5)) (hK : K ⊆ ({0,1,2} : Finset (Fin 5)))
    (hq : value w i (X i) < price w base low i 0 (insert 4 K))
    (a : Fin 5) (ha : a ∈ ({0,1,2} : Finset (Fin 5))) (haK : a ∉ K) :
    w i (low a) < w i (low 4) := by
  have h4 : (4 : Fin 5) ∉ K := fun hm => by have hh := hK hm; norm_num at hh
  have hp := h.disjoint.old.source_subpacket i 0 (Or.inl rfl) (insert a K)
    (by simpa [threeOneTails] using Finset.insert_subset ha hK)
  simp [price,h4,haK] at hq hp
  linarith

theorem NoHardThreeOneContext.rankS_unpaid
    (hentry : w 0 (base 3) < price w base low 0 0 {3}) :
    ∀ a ∈ ({0,1,2,4} : Finset (Fin 5)), w 0 (low a) < w 0 (low 3) := by
  intro a ha
  have hgain := h.disjoint.S_gain
  have hp : price w base low 0 0 {a} ≤ value w 0 (X 0) := by
    by_cases ha4 : a = 4
    · simpa only [ha4] using h.free_paid 0
    · have haA : a ∈ ({0,1,2} : Finset (Fin 5)) := by fin_cases a <;> simp_all
      exact h.disjoint.old.source_subpacket 0 0 (Or.inl rfl) {a}
        (by simp [threeOneTails,haA])
  simp only [price,Finset.sum_singleton] at hp hentry
  linarith

theorem NoHardThreeOneContext.rankT_unpaid
    (hentry : w 0 (base 3) < price w base low 0 0 {3}) :
    ∀ a ∈ ({0,1,2,4} : Finset (Fin 5)), w 1 (low a) < w 1 (low 3) := by
  intro a ha
  apply h.disjoint.old.T_pad_dominates_from_S_plain_veto 0 Relation.ReflTransGen.refl
    (h.disjoint.S_gain.trans hentry) a
  fin_cases a <;> simp_all

end

end Pro22TwoClans
