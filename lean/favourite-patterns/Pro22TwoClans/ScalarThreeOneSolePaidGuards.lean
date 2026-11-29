import Pro22TwoClans.ScalarThreeOneSolePaidGuardMarketsAstra

/-! Same-route literal both-guards price recuts. -/
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

namespace Pro22TwoClans
open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo

section
variable {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
  {lower : Agent → ℝ} {X : Agent → Finset Good}
variable {h : SolePaidContext w B base low lower X} (g : SolePaidGuards h)
include g

/-- The cheapest physical J original pays D+r from one genuinely
omitted-witness invoice.  All relative orders of L, G and D at I and
of E, G and D+r at S are exhausted. -/
theorem SolePaidGuards.large_failure_J
    (hmin : ∀ a ∈ ({0,1,2} : Finset (Fin 5)), w 3 (low 2) ≤ w 3 (low a))
    (hbad : w 3 (base 3) < price w base low 3 0 {3,0,1}) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  have hdJ := h.cheapest_D_J 2 hmin
  by_cases hSG : w 0 (base 3) < price w base low 0 1 {2}
  · by_cases hLG : w 2 (base 3) ≤ price w base low 2 0 {3,0,1}
    · by_cases hLD : w 2 (base 1) ≤ price w base low 2 0 {3,0,1}
      · exact g.J_raw_L hbad hSG hLD hLG
      · exact g.J_raw_D hbad (le_of_not_ge hLD) (hLG.trans (le_of_not_ge hLD))
    · by_cases hGD : w 2 (base 1) ≤ w 2 (base 3)
      · exact g.J_raw_G hbad hSG hGD (le_of_not_ge hLG)
      · exact g.J_raw_D hbad ((le_of_not_ge hLG).trans (le_of_not_ge hGD)) (le_of_not_ge hGD)
  have hDGS : price w base low 0 1 {2} ≤ w 0 (base 3) := le_of_not_gt hSG
  by_cases hGE : w 0 (base 3) ≤ price w base low 0 1 {4}
  · by_cases hLG : w 2 (base 3) ≤ price w base low 2 0 {3,0,1}
    · by_cases hLD : w 2 (base 1) ≤ price w base low 2 0 {3,0,1}
      · exact g.J_E_L hbad hGE hLD hLG
      · exact g.J_raw_D hbad (le_of_not_ge hLD) (hLG.trans (le_of_not_ge hLD))
    · by_cases hGD : w 2 (base 1) ≤ w 2 (base 3)
      · exact g.J_E_G hbad hGE hGD (le_of_not_ge hLG)
      · exact g.J_raw_D hbad ((le_of_not_ge hLG).trans (le_of_not_ge hGD)) (le_of_not_ge hGD)
  let L : Finset (Fin 5) := {3,0,1}
  let R : Finset (Fin 5) := {4,2}
  have oldJ : value w 3 (X 3) = w 3 (base 3) := by simp [h.receipt,threeOneTails,price]
  have hsmall : w 1 (low 2) < w 1 (low 3) := by
    by_contra! hnot
    let e : Agent → Agent := ![3,1,2,0]
    let K : Agent → Finset (Fin 5) := ![∅,{2},∅,L]
    have gains (i : Agent) : value w i (X i) ≤ price w base low i (e i) (K i) := by
      fin_cases i
      · simpa [e,K,price] using h.nh.disjoint.S_gain.le
      · simp [e,K,h.receipt,threeOneTails,price,hnot]
      · simp [e,K,h.receipt,threeOneTails]
      · change value w 3 (X 3) ≤ price w base low 3 0 L
        rw [oldJ]; exact hbad.le
    refine h.old.no_layout e (by decide) K (by decide) (by decide) ?_ gains ?_
    · apply layout_efx h.old.inventory w h.old.nonnegative h.old.premium e K
      intro i j hij k hk
      fin_cases j
      · simp [K] at hk
      · have he : k = 2 := by simpa [K] using hk
        subst k
        have hc := h.old.core_budget i 1 (Or.inr rfl)
        simpa [K,e,price] using hc.trans (gains i)
      · simp [K] at hk
      · exact (g.L_head i k hk).trans (gains i)
    · refine ⟨0,?_⟩
      simpa [e,K,price] using h.nh.disjoint.S_gain
  have hdT : price w base low 1 1 {2} ≤ value w 1 (X 1) := by
    simp [h.receipt,threeOneTails,price,hsmall.le]
  have headD_T (k : Fin 5) (hk : k ∈ R) :
      price w base low 1 1 (R.erase k) ≤ value w 1 (X 1) := by
    rcases (show k = 4 ∨ k = 2 by simpa [R] using hk) with rfl|rfl
    · exact hdT
    · exact h.sole_D 1 (by decide)
  have headD_J (k : Fin 5) (hk : k ∈ R) :
      price w base low 3 1 (R.erase k) ≤ w 3 (base 3) := by
    rcases (show k = 4 ∨ k = 2 by simpa [R] using hk) with rfl|rfl
    · exact hdJ
    · rw [← oldJ]; exact h.sole_D 3 (by decide)
  have headD_S (k : Fin 5) (hk : k ∈ R) :
      price w base low 0 1 (R.erase k) ≤ w 0 (base 3) := by
    rcases (show k = 4 ∨ k = 2 by simpa [R] using hk) with rfl|rfl
    · exact hDGS
    · exact le_of_not_ge hGE
  have gainR : value w 0 (X 0) ≤ price w base low 0 1 R :=
    h.S_veto.le.trans (h.old.price_mono 0 1 (by decide))
  have gainJ : value w 3 (X 3) ≤ price w base low 3 0 L := by rw [oldJ]; exact hbad.le
  have gainT := h.nh.disjoint.T_gain.le
  by_cases hcut : ∀ k ∈ L, price w base low 2 0 (L.erase k) ≤ price w base low 2 1 R
  · let e : Agent → Agent := ![3,2,1,0]
    let K : Agent → Finset (Fin 5) := ![∅,∅,R,L]
    apply h.nh.disjoint.finish_layout e (by decide) K (by decide) (by decide)
    intro i j hij k hk
    fin_cases j
    · simp [K] at hk
    · simp [K] at hk
    · change k ∈ R at hk
      fin_cases i
      · simpa [e,K,price] using headD_S k hk
      · exact (headD_T k hk).trans (by simpa [e,K,price] using gainT)
      · exact False.elim (hij rfl)
      · exact (headD_J k hk).trans hbad.le
    · change k ∈ L at hk
      fin_cases i
      · exact (g.L_head 0 k hk).trans (by simpa [e,K,price] using h.nh.disjoint.S_gain.le)
      · exact (g.L_head 1 k hk).trans (by simpa [e,K,price] using gainT)
      · exact hcut k hk
      · exact False.elim (hij rfl)
  · have hwhole : price w base low 2 1 R < price w base low 2 0 L := by
      by_contra! hnot
      exact hcut (fun k _ => (h.old.price_mono 2 0 (Finset.erase_subset _ _)).trans hnot)
    let e : Agent → Agent := ![1,2,0,3]
    let K : Agent → Finset (Fin 5) := ![R,∅,L,∅]
    apply h.nh.disjoint.finish_layout e (by decide) K (by decide) (by decide)
    intro i j hij k hk
    fin_cases j
    · change k ∈ R at hk
      fin_cases i
      · exact False.elim (hij rfl)
      · exact (headD_T k hk).trans (by simpa [e,K,price] using gainT)
      · exact (h.old.price_mono 2 1 (Finset.erase_subset _ _)).trans hwhole.le
      · simpa [e,K,price] using headD_J k hk
    · simp [K] at hk
    · change k ∈ L at hk
      fin_cases i
      · exact (g.L_head 0 k hk).trans gainR
      · exact (g.L_head 1 k hk).trans (by simpa [e,K,price] using gainT)
      · exact False.elim (hij rfl)
      · simpa [e,K,price,oldJ] using g.L_head 3 k hk
    · simp [K] at hk

theorem SolePaidGuards.quad_head_two (i : Agent) :
    solePaidQuadHead w low X i 2 = price w base low i 0 {3,0,1} := by
  simp [solePaidQuadHead,h.old.old_price,threeOneTails,price]
  ring

theorem SolePaidGuards.large_failure_S_at (r : Fin 5)
    (hr : r ∈ ({0,1,2} : Finset (Fin 5)))
    (hbad : price w base low 0 1 {4} < solePaidQuadHead w low X 0 r) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  let e : Equiv.Perm (Fin 5) := Equiv.swap 2 r
  have he3 : e 3 = 3 := by fin_cases r <;> simp_all [e,Equiv.swap_apply_def]
  have he4 : e 4 = 4 := by fin_cases r <;> simp_all [e,Equiv.swap_apply_def]
  have gn := g.permute_originals e he3 he4
  apply gn.large_failure_S
  rw [← gn.quad_head_two]
  have h4r : (4 : Fin 5) ≠ r := by intro he; subst r; simp at hr
  simpa [solePaidQuadHead,price,e,he3,he4,h4r,Equiv.swap_apply_def] using hbad

theorem SolePaidGuards.large_failure_J_at (r : Fin 5)
    (hr : r ∈ ({0,1,2} : Finset (Fin 5)))
    (hmin : ∀ a ∈ ({0,1,2} : Finset (Fin 5)), w 3 (low r) ≤ w 3 (low a))
    (hbad : w 3 (base 3) < solePaidQuadHead w low X 3 r) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  let e : Equiv.Perm (Fin 5) := Equiv.swap 2 r
  have he3 : e 3 = 3 := by fin_cases r <;> simp_all [e,Equiv.swap_apply_def]
  have he4 : e 4 = 4 := by fin_cases r <;> simp_all [e,Equiv.swap_apply_def]
  have gn := g.permute_originals e he3 he4
  apply gn.large_failure_J
  · intro a ha
    have hm : e a ∈ ({0,1,2} : Finset (Fin 5)) := by
      fin_cases r <;> fin_cases a <;> simp_all [e,Equiv.swap_apply_def]
    simpa [e,Equiv.swap_apply_def] using hmin (e a) hm
  · rw [← gn.quad_head_two]
    simpa [solePaidQuadHead,e,he3,Equiv.swap_apply_def] using hbad

/-- Exhaustive both-guards completion.  Each largest large head uses
the first cheapest physical original in that observer's fixed order. -/
theorem SolePaidGuards.complete :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  obtain ⟨s,hs,hsmin,_⟩ := exists_sole_paid_original_min w low 0
  obtain ⟨r,hr,hrmin,_⟩ := exists_sole_paid_original_min w low 3
  by_cases hS : solePaidQuadHead w low X 0 s ≤ price w base low 0 1 {4}
  · by_cases hJ : solePaidQuadHead w low X 3 r ≤ w 3 (base 3)
    · have capS (k : Fin 5) (hk : k ∈ ({0,1,2} : Finset (Fin 5))) :
          solePaidQuadHead w low X 0 k ≤ price w base low 0 1 {4} := by
        have hm := hsmin k hk
        unfold solePaidQuadHead at hS ⊢
        linarith
      have capJ (k : Fin 5) (hk : k ∈ ({0,1,2} : Finset (Fin 5))) :
          solePaidQuadHead w low X 3 k ≤ w 3 (base 3) := by
        have hm := hrmin k hk
        unfold solePaidQuadHead at hJ ⊢
        linarith
      let V : Finset (Fin 5) := {3,0,1,2}
      have gainT := h.nh.disjoint.T_gain.le
      have oldJ : value w 3 (X 3) = w 3 (base 3) := by simp [h.receipt,threeOneTails,price]
      have guardI : w 2 (base 1) ≤ price w base low 2 0 V := by
        have hm := h.old.price_mono 2 0 (show ({0,1,2} : Finset (Fin 5)) ⊆ V by decide)
        exact h.D_raw_I.trans (by simpa [h.old.old_price,threeOneTails] using hm)
      have quad (i : Agent) (k : Fin 5) (hk : k ∈ ({0,1,2} : Finset (Fin 5))) :
          price w base low i 0 (V.erase k) = solePaidQuadHead w low X i k := by
        have he : k = 0 ∨ k = 1 ∨ k = 2 := by simpa using hk
        rcases he with rfl|rfl|rfl <;>
          simp [V,solePaidQuadHead,h.old.old_price,threeOneTails,price] <;> ring
      let e : Agent → Agent := ![1,2,0,3]
      let K : Agent → Finset (Fin 5) := ![{4},∅,V,∅]
      apply h.nh.disjoint.finish_layout e (by decide) K (by decide) (by decide)
      intro i j hij k hk
      fin_cases j
      · have he : k = 4 := by simpa [K] using hk
        subst k
        fin_cases i
        · exact False.elim (hij rfl)
        · simpa [e,K,price] using (h.old.core_budget 1 1 (Or.inr rfl)).trans gainT
        · simpa [e,K,price,V] using guardI
        · simpa [e,K,price,oldJ] using h.old.core_budget 3 1 (Or.inr rfl)
      · simp [K] at hk
      · change k ∈ V at hk
        by_cases hk3 : k = 3
        · subst k
          change price w base low i 0 ({0,1,2} : Finset (Fin 5)) ≤ price w base low i (e i) (K i)
          have oldC := h.old.source_budget i 0 (Or.inl rfl)
          fin_cases i
          · change price w base low 0 0 {0,1,2} ≤ price w base low 0 1 {4}
            simpa [threeOneTails] using oldC.trans h.S_veto.le
          · simpa [threeOneTails,e,K,price] using oldC.trans gainT
          · exact False.elim (hij rfl)
          · simpa [threeOneTails,e,K,price,oldJ] using oldC
        have hsmall : k ∈ ({0,1,2} : Finset (Fin 5)) := by simpa [V,hk3] using hk
        change price w base low i 0 (V.erase k) ≤ price w base low i (e i) (K i)
        fin_cases i
        · change price w base low 0 0 (V.erase k) ≤ price w base low 0 1 {4}
          rw [quad 0 k hsmall]
          exact capS k hsmall
        · change price w base low 1 0 (V.erase k) ≤ price w base low 1 2 ∅
          rw [show price w base low 1 2 (∅ : Finset (Fin 5)) = w 1 (base 2) by simp [price]]
          have he : k = 0 ∨ k = 1 ∨ k = 2 := by simpa using hsmall
          rcases he with rfl|rfl|rfl
          · exact g.large_T 1 2 (by decide) (by decide) (by decide)
          · exact g.large_T 0 2 (by decide) (by decide) (by decide)
          · exact g.large_T 0 1 (by decide) (by decide) (by decide)
        · exact False.elim (hij rfl)
        · change price w base low 3 0 (V.erase k) ≤ price w base low 3 3 ∅
          rw [quad 3 k hsmall,
            show price w base low 3 3 (∅ : Finset (Fin 5)) = w 3 (base 3) by simp [price]]
          exact capJ k hsmall
      · simp [K] at hk
    · exact g.large_failure_J_at r hr hrmin (lt_of_not_ge hJ)
  · exact g.large_failure_S_at s hs (lt_of_not_ge hS)

end

end Pro22TwoClans

#print axioms Pro22TwoClans.SolePaidGuards.complete
