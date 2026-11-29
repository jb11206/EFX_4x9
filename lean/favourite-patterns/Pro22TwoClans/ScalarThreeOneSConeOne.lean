import Pro22TwoClans.ScalarThreeOneSConeTwo

/-! The actual depth-one C reset and complete two-packet switch in
the S-cone 3+1 sector. UNCHECKED pending the pinned Lean replay. -/

set_option maxHeartbeats 7000000
set_option maxRecDepth 4000

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo

section

variable {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
  {lower : Agent → ℝ} {X : Agent → Finset Good}
variable (h : ScalarThreeOneContext w B base low lower X)

include h

theorem ScalarThreeOneContext.complete_S_cone_depth_one
    (hScone : ∀ i : Agent, i ≠ 1 → Relation.ReflTransGen (StrictWholeEnvy w X) 0 i)
    (hfree : ∀ i, price w base low i 0 {4} ≤ value w i (X i))
    (j : Agent) (hj : value w j (X j) < price w base low j 1 {4})
    (p q r : Fin 5) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hPQR : ({p,q,r} : Finset (Fin 5)) = {0,1,2})
    (hpmax : ∀ a ∈ ({0,1,2} : Finset (Fin 5)), w 1 (low a) ≤ w 1 (low p))
    (hL : value w 1 (X 1) < price w base low 1 0 {4,p}) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  classical
  have hp : p ∈ ({0,1,2} : Finset (Fin 5)) := by rw [← hPQR]; simp
  have hq : q ∈ ({0,1,2} : Finset (Fin 5)) := by rw [← hPQR]; simp
  have hr : r ∈ ({0,1,2} : Finset (Fin 5)) := by rw [← hPQR]; simp
  have hp3 : p ≠ 3 := by fin_cases p <;> simp_all
  have hq3 : q ≠ 3 := by fin_cases q <;> simp_all
  have hr3 : r ≠ 3 := by fin_cases r <;> simp_all
  have hp4 : p ≠ 4 := by fin_cases p <;> simp_all
  have hq4 : q ≠ 4 := by fin_cases q <;> simp_all
  have hr4 : r ≠ 4 := by fin_cases r <;> simp_all
  have hLH := h.C_first_heads hfree p hp
  obtain ⟨s,hs1,hsP⟩ := h.S_plain_veto_of_T_first hScone j hj p hp hL
  have ht := h.T_pad_dominates_from_S_plain_veto s (hScone s hs1) hsP
  have hDsingle (i : Agent) (m : Fin 5) (hm : m ∈ ({3,q,r} : Finset (Fin 5))) :
      price w base low i 1 {m} ≤ value w i (X i) := by
    by_cases hm3 : m = 3
    · subst m
      simpa [threeOneTails] using h.source_budget i 1 (Or.inr rfl)
    have hmq : m = q ∨ m = r := by simpa [hm3] using hm
    have hmp : m ≠ p := by rcases hmq with rfl | rfl <;> exact Ne.symm (by assumption)
    have hm4 : m ≠ 4 := by rcases hmq with rfl | rfl <;> assumption
    by_cases hi1 : i = 1
    · subst i
      rw [h.old_price 1 1]
      simpa [threeOneTails,price] using add_le_add_left (ht m hm3).le (w 1 (base 1))
    · exact h.force_D_on_S {4,p} {m}
        (by simp [Finset.disjoint_left,hm4,hm4.symm,hmp,hmp.symm])
        (by simp [hp4.symm]) hL hLH (h.simple_heads 1 (Or.inr rfl) m) i (hScone i hi1)
  have hDdouble (i : Agent) (hi1 : i ≠ 1) (m n : Fin 5)
      (hm : m ∈ ({3,q,r} : Finset (Fin 5))) (hn : n ∈ ({3,q,r} : Finset (Fin 5))) (hmn : m ≠ n) :
      price w base low i 1 {m,n} ≤ value w i (X i) := by
    have avoid (a : Fin 5) (ha : a ∈ ({3,q,r} : Finset (Fin 5))) : a ≠ 4 ∧ a ≠ p := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with ha | ha | ha
      · rcases ha with rfl
        exact ⟨by decide,hp3.symm⟩
      · simpa only [ha] using And.intro hq4 hpq.symm
      · simpa only [ha] using And.intro hr4 hpr.symm
    have hDH : OldPaidHeads w X (packet base low 1 {m,n}) := by
      intro a
      exact h.two_heads a 1 m n hmn _ (value_nonnegative w h.nonnegative a _)
        (hDsingle a m hm) (hDsingle a n hn)
    exact h.force_D_on_S {4,p} {m,n}
      (by simp [Finset.disjoint_left,(avoid m hm).1,(avoid n hn).1,
        (avoid m hm).1.symm,(avoid n hn).1.symm,(avoid m hm).2,(avoid n hn).2,
        (avoid m hm).2.symm,(avoid n hn).2.symm])
      (by simp [hp4.symm,hmn]) hL hLH hDH i (hScone i hi1)
  have hWH (i : Agent) (hi1 : i ≠ 1) :
      HeadBound w i (packet base low 1 {3,q,r}) (value w i (X i)) := by
    exact h.three_heads i 1 3 q r hq3.symm hr3.symm hqr _ (value_nonnegative w h.nonnegative i _)
      (hDdouble i hi1 3 q (by simp) (by simp) hq3.symm)
      (hDdouble i hi1 3 r (by simp) (by simp) hr3.symm)
      (hDdouble i hi1 q r (by simp) (by simp) hqr)
  have hSj := (h.source_reach j).resolve_right (h.no_reachable_D_quote j hj)
  obtain ⟨h1j,e,he1,hej,hother⟩ := h.cross_S_root j hSj
  by_cases hLW : HeadBound w 1 (packet base low 1 {3,q,r}) (price w base low 1 0 {4,p})
  · apply h.choose_active_pair 1 j h1j e he1 hej {4,p} {3,q,r}
      (by simp [Finset.disjoint_left,hq4.symm,hr4.symm,hp3,hpq,hpr])
      (by simp [hp4.symm,hq3.symm,hr3.symm,hqr]) hLW
    · intro g hg
      have hTW : value w 1 (X 1) ≤ price w base low 1 1 {3,q,r} := by
        rw [h.old_price 1 1]
        simpa [threeOneTails] using h.price_mono 1 1 (show ({3} : Finset (Fin 5)) ⊆ {3,q,r} by simp)
      exact (hLH 1 g hg).trans hTW
    · intro i _ _
      exact hLH i
    · intro i hi _
      exact hWH i hi
    · exact hother
  have finish (m n : Fin 5) (hmn : (m = q ∧ n = r) ∨ (m = r ∧ n = q))
      (horder : w 1 (low n) ≤ w 1 (low m)) :
      ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
    have hm3 : m ≠ 3 := by rcases hmn with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> assumption
    have hm4 : m ≠ 4 := by rcases hmn with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> assumption
    have hn3 : n ≠ 3 := by rcases hmn with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> assumption
    have hn4 : n ≠ 4 := by rcases hmn with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> assumption
    have hpm : p ≠ m := by rcases hmn with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> assumption
    have hpn : p ≠ n := by rcases hmn with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> assumption
    have hmnne : m ≠ n := by
      rcases hmn with ⟨hm,hn⟩ | ⟨hm,hn⟩
      · simpa only [hm,hn] using hqr
      · simpa only [hm,hn] using hqr.symm
    have hnA : n ∈ ({0,1,2} : Finset (Fin 5)) := by rcases hmn with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> assumption
    have hmW : m ∈ ({3,q,r} : Finset (Fin 5)) := by rcases hmn with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
    have hqM : w 1 (low q) ≤ w 1 (low m) := by rcases hmn with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp_all
    have hrM : w 1 (low r) ≤ w 1 (low m) := by rcases hmn with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp_all
    have hqrM : w 1 (low q) + w 1 (low r) ≤ w 1 (low 3) + w 1 (low m) := by
      have hh := (ht n hn3).le
      rcases hmn with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> linarith
    have hWB : HeadBound w 1 (packet base low 1 {3,q,r}) (price w base low 1 1 {3,m}) := by
      apply h.three_heads 1 1 3 q r hq3.symm hr3.symm hqr _ (h.price_nonnegative 1 1 {3,m})
      · simp [price,hq3.symm,hm3.symm]; linarith
      · simp [price,hr3.symm,hm3.symm]; linarith
      · simp [price,hqr,hm3.symm]; linarith
    have hBL : price w base low 1 0 {4,p} < price w base low 1 1 {3,m} := by
      by_contra! hle
      exact hLW (fun g hg => (hWB g hg).trans hle)
    have hLmono : price w base low 1 0 {4,p} ≤ price w base low 1 0 {4,p,n} :=
      h.price_mono 1 0 (by simp)
    have hsub : ({p,n} : Finset (Fin 5)) ⊆ threeOneTails 0 := by
      intro g hg
      change g ∈ ({0,1,2} : Finset (Fin 5))
      rcases Finset.mem_insert.mp hg with hh | hh
      · rw [hh]
        exact hp
      · rw [Finset.mem_singleton.mp hh]
        exact hnA
    have hLH' : HeadBound w 1 (packet base low 0 {4,p,n}) (price w base low 1 1 {3,m}) := by
      apply h.three_heads 1 0 4 p n hp4.symm hn4.symm hpn _ (h.price_nonnegative 1 1 {3,m}) hBL.le
      · have hnp := hpmax n hnA
        have hh : price w base low 1 0 {4,n} ≤ price w base low 1 0 {4,p} := by
          simp [price,hn4.symm,hp4.symm]; linarith
        exact hh.trans hBL.le
      · exact (h.source_subpacket 1 0 (Or.inl rfl) {p,n} hsub).trans
          (hL.le.trans hBL.le)
    have hBH : HeadBound w 1 (packet base low 1 {3,m}) (price w base low 1 0 {4,p,n}) := by
      exact h.two_heads 1 1 3 m hm3.symm _ (h.price_nonnegative 1 0 {4,p,n})
        ((hDsingle 1 3 (by simp)).trans (hL.le.trans hLmono))
        ((hDsingle 1 m hmW).trans (hL.le.trans hLmono))
    apply h.choose_active_pair 1 j h1j e he1 hej {4,p,n} {3,m}
      (by simp [Finset.disjoint_left,hm4.symm,hp3,hn3,hpm,hmnne,hmnne.symm])
      (by simp [hp4.symm,hn4.symm,hpn,hm3.symm]) hBH hLH'
    · intro i hi _
      exact h.three_heads i 0 4 p n hp4.symm hn4.symm hpn _ (value_nonnegative w h.nonnegative i _)
        (h.C_first_paid_on_S hfree i (hScone i hi) p hp)
        (h.C_first_paid_on_S hfree i (hScone i hi) n hnA)
        (h.source_subpacket i 0 (Or.inl rfl) {p,n} hsub)
    · intro i _ _
      exact h.two_heads i 1 3 m hm3.symm _ (value_nonnegative w h.nonnegative i _)
        (hDsingle i 3 (by simp)) (hDsingle i m hmW)
    · exact hother
  rcases le_total (w 1 (low q)) (w 1 (low r)) with hqrprice | hrqprice
  · exact finish r q (Or.inr ⟨rfl,rfl⟩) hqrprice
  · exact finish q r (Or.inl ⟨rfl,rfl⟩) hrqprice

end

end Pro22TwoClans
