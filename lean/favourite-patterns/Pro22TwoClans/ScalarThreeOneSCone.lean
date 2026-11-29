import Pro22TwoClans.ScalarThreeOneConeComplete

/-! Shared S-reachability in the original 3+1 proof.  A D-append
veto supplies a genuine S-path; the T source has the minimum C reset.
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

theorem ScalarThreeOneContext.C_free_paid_on_S (i : Agent)
    (hr : Relation.ReflTransGen (StrictWholeEnvy w X) 0 i) :
    price w base low i 0 {4} ≤ value w i (X i) := by
  by_contra! hquote
  exact h.no_reachable_C_quote i ∅ (by simp) (by simp)
    (by simpa using hquote) (by simpa using h.simple_heads 0 (Or.inl rfl) 4) hr

theorem ScalarThreeOneContext.C_free_paid_at_T_of_D_veto (j : Agent)
    (hj : value w j (X j) < price w base low j 1 {4}) :
    price w base low 1 0 {4} ≤ value w 1 (X 1) := by
  by_contra! hhard
  have hSj := (h.source_reach j).resolve_right (h.no_reachable_D_quote j hj)
  obtain ⟨h1j,e,he1,hej,hother⟩ := h.cross_S_root j hSj
  have hgain : value w 1 (X 1) < price w base low 1 0 {3} := by
    have hpad := h.simple_pad_ge_free
    simp only [price,Finset.sum_singleton] at hhard ⊢
    linarith
  exact h.no_old_paid_turnover_gain 1 j h1j e he1 hej {3} {4} (by decide) (by norm_num)
    (h.simple_heads 0 (Or.inl rfl) 3) (h.simple_heads 1 (Or.inr rfl) 4)
    hgain.le hj.le (Or.inl hgain) hother

theorem ScalarThreeOneContext.C_first_heads
    (hfree : ∀ i, price w base low i 0 {4} ≤ value w i (X i))
    (a : Fin 5) (ha : a ∈ ({0,1,2} : Finset (Fin 5))) :
    OldPaidHeads w X (packet base low 0 {4,a}) := by
  have ha4 : a ≠ 4 := by fin_cases a <;> simp_all
  intro i
  exact h.two_heads i 0 4 a ha4.symm _ (value_nonnegative w h.nonnegative i _)
    (hfree i) (h.source_subpacket i 0 (Or.inl rfl) {a} (by simp [threeOneTails,ha]))

theorem ScalarThreeOneContext.C_first_paid_on_S
    (hfree : ∀ i, price w base low i 0 {4} ≤ value w i (X i))
    (i : Agent) (hr : Relation.ReflTransGen (StrictWholeEnvy w X) 0 i)
    (a : Fin 5) (ha : a ∈ ({0,1,2} : Finset (Fin 5))) :
    price w base low i 0 {4,a} ≤ value w i (X i) := by
  by_contra! hh
  exact h.no_reachable_C_quote i {a} (by simpa using ha) (by simp)
    (by simpa using hh) (by simpa using h.C_first_heads hfree a ha) hr

theorem ScalarThreeOneContext.root_S_path (j : Agent)
    (hr : Relation.ReflTransGen (StrictWholeEnvy w X) 0 j) :
    j ≠ 1 ∧ ∃ e : Equiv.Perm Agent, e j = 0 ∧ e 1 = 1 ∧
      ∀ k, k ≠ j → k ≠ 1 → value w k (X k) ≤ value w k (X (e k)) := by
  obtain ⟨h1j,e,he1,hej,hother⟩ := h.cross_S_root j hr
  let f := e.trans (Equiv.swap 0 1)
  refine ⟨h1j.symm,f,?_,?_,?_⟩
  · simp [f,Equiv.trans_apply,hej]
  · simp [f,Equiv.trans_apply,he1]
  · intro k hkj hk1
    have hk0 : e k ≠ 0 := fun he => hk1 (e.injective (he.trans he1.symm))
    have hk1' : e k ≠ 1 := fun he => hkj (e.injective (he.trans hej.symm))
    simpa [f,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne hk0 hk1'] using hother k hk1 hkj

theorem ScalarThreeOneContext.force_D_on_S
    (K L : Finset (Fin 5)) (hd : Disjoint K L) (hcard : K.card + L.card ≤ 4)
    (hquote : value w 1 (X 1) < price w base low 1 0 K)
    (hC : OldPaidHeads w X (packet base low 0 K))
    (hD : OldPaidHeads w X (packet base low 1 L)) :
    ∀ j, Relation.ReflTransGen (StrictWholeEnvy w X) 0 j →
      price w base low j 1 L ≤ value w j (X j) := by
  intro j hr
  by_contra! hj
  obtain ⟨h1j,e,he1,hej,hother⟩ := h.cross_S_root j hr
  exact h.no_old_paid_turnover_gain 1 j h1j e he1 hej K L hd hcard hC hD
    hquote.le hj.le (Or.inl hquote) hother

theorem ScalarThreeOneContext.T_pad_dominates_from_S_plain_veto
    (r : Agent) (hr : Relation.ReflTransGen (StrictWholeEnvy w X) 0 r)
    (hP : value w r (X r) < price w base low r 0 {3}) :
    ∀ f : Fin 5, f ≠ 3 → w 1 (low f) < w 1 (low 3) := by
  intro f hf
  by_contra! hweak
  obtain ⟨hr1,e,her,he1,hother⟩ := h.root_S_path r hr
  have hT : value w 1 (X 1) ≤ price w base low 1 1 {f} := by
    rw [h.old_price 1 1]
    simpa [threeOneTails,price] using add_le_add_left hweak (w 1 (base 1))
  exact h.no_old_paid_turnover_gain r 1 hr1 e her he1 {3} {f}
    (by simp [hf,hf.symm]) (by norm_num)
    (h.simple_heads 0 (Or.inl rfl) 3) (h.simple_heads 1 (Or.inr rfl) f)
    hP.le hT (Or.inl hP) hother

/-- A depth-one T reset forces an actual plain C+t veto on the S side;
otherwise the simultaneous C+t+original / D+free trade strictly raises
receipts with three physical lows used. -/
theorem ScalarThreeOneContext.S_plain_veto_of_T_first
    (hScone : ∀ i : Agent, i ≠ 1 → Relation.ReflTransGen (StrictWholeEnvy w X) 0 i)
    (j : Agent) (hj : value w j (X j) < price w base low j 1 {4})
    (p : Fin 5) (hp : p ∈ ({0,1,2} : Finset (Fin 5)))
    (hquote : value w 1 (X 1) < price w base low 1 0 {4,p}) :
    ∃ r, r ≠ 1 ∧ value w r (X r) < price w base low r 0 {3} := by
  classical
  by_contra! hplain
  have hp3 : p ≠ 3 := by fin_cases p <;> simp_all
  have hp4 : p ≠ 4 := by fin_cases p <;> simp_all
  have hSj := (h.source_reach j).resolve_right (h.no_reachable_D_quote j hj)
  obtain ⟨h1j,e,he1,hej,hother⟩ := h.cross_S_root j hSj
  have hT : value w 1 (X 1) < price w base low 1 0 {3,p} := by
    have ht := h.simple_pad_ge_free
    simp [price,hp3,hp3.symm,hp4,hp4.symm] at hquote ⊢
    linarith
  let Y := pooledTurnover X e 1 j (packet base low 0 {3,p}) (packet base low 1 {4})
  have gains (r : Agent) : value w r (X r) ≤ value w r (Y r) := by
    by_cases hr1 : r = 1
    · subst r
      simpa [Y,pooledTurnover,packet_value h.inventory] using hT.le
    by_cases hrj : r = j
    · subst r
      simpa [Y,pooledTurnover,h1j.symm,packet_value h.inventory] using hj.le
    · simpa [Y,pooledTurnover,hr1,hrj] using hother r hr1 hrj
  apply h.no_turnover_gain 1 j h1j e he1 hej {3,p} {4}
    (by simp [hp4,hp4.symm]) (by simp [hp3,hp3.symm]) ?_ hT.le hj.le (Or.inl hT) hother
  apply h.turnover_efx 1 j e he1 hej {3,p} {4}
  · intro r g hg
    by_cases hr1 : r = 1
    · subst r
      simpa [Y,pooledTurnover] using value_erase_le w h.nonnegative 1 _ g hg
    · have hh := h.two_heads r 0 3 p hp3.symm _ (value_nonnegative w h.nonnegative r _)
        (hplain r hr1) (h.source_subpacket r 0 (Or.inl rfl) {p} (by simp [threeOneTails,hp]))
      exact (hh g hg).trans (gains r)
  · intro r g hg
    exact (h.simple_heads 1 (Or.inr rfl) 4 r g hg).trans (gains r)

end

end Pro22TwoClans
