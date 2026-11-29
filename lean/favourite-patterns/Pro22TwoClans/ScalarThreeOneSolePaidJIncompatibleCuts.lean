import Pro22TwoClans.ScalarThreeOneSolePaidJIncompatibleCutLayoutsAstra

/-! Actual market endpoints for both incompatible J G-head quotes. -/
set_option maxHeartbeats 1800000

namespace Pro22TwoClans
open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo
section
variable {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
  {lower : Agent → ℝ} {X : Agent → Finset Good}
variable (h : SolePaidJIncompatibleContext w B base low lower X)
include h

theorem SolePaidJIncompatibleContext.complete_D_currency
    (hG : w 2 (base 3) ≤ price w base low 2 1 {1})
    (hL : price w base low 2 0 {3,0,2} ≤ price w base low 2 1 {1}) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y :=
  h.D_currency_with_pads 1 4 (Or.inl rfl) (Or.inr rfl) (by decide) hG hL

theorem SolePaidJIncompatibleContext.complete_native_Lc
    (hJ : price w base low 3 0 {3,0} < price w base low 3 3 {4})
    (hG : w 2 (base 3) ≤ price w base low 2 0 {3,0,2})
    (hD : w 2 (base 1) ≤ price w base low 2 0 {3,0,2}) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y :=
  h.native_L_from_heads 2 4 (Or.inl rfl) (Or.inr rfl) (by decide)
    (h.head_Lc_old 0 (by decide))
    (fun k hk => (h.head_Lc_old 1 (by decide) k hk).trans h.T_F)
    (fun k hk => (h.head_Lc_at_U_J k hk).trans hJ.le) hG hD

theorem SolePaidJIncompatibleContext.complete_low_Lc
    (hG : price w base low 2 0 {3,0,2} < w 2 (base 3))
    (hD : price w base low 2 1 {1} < w 2 (base 3)) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  by_cases hE : price w base low 2 1 {4} ≤ w 2 (base 3)
  · exact h.low_L_from_heads 2 4 (Or.inl rfl) (Or.inr rfl) (by decide)
      (h.head_Lc_old 0 (by decide))
      (fun k hk => (h.head_Lc_old 1 (by decide) k hk).trans h.T_F) hG.le hD.le hE
  · have hG' := (lt_of_not_ge hE).le
    exact h.D_currency_with_pads 4 1 (Or.inr rfl) (Or.inl rfl) (by decide) hG' (hG.le.trans hG')

theorem SolePaidJIncompatibleContext.complete_T_free_plain_veto
    (hT : w 1 (base 2) < price w base low 1 0 {3,4}) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  let D : Finset (Fin 5) := {1,0}
  let C : Finset (Fin 5) := {3,4}
  let e : Agent → Agent := ![1,0,2,3]
  let K : Agent → Finset (Fin 5) := ![D,C,∅,{2}]
  have hpad := h.old.simple_pad_ge_free
  have hCT := h.j.sole.small_C 1 (by decide) 0 (by decide)
  have hVT : w 1 (low 0) < w 1 (low 4) := by
    have hh := hCT.trans h.T_F
    simp [price] at hh hT
    linarith
  have hDaT : price w base low 1 1 {0} ≤ value w 1 (X 1) := by
    rw [h.j.sole.receipt]
    simp [price,threeOneTails]
    linarith
  have hDb (i : Agent) (hi : i = 1 ∨ i = 2) :
      price w base low i 1 {1} ≤ value w i (X i) :=
    h.j.D_remainder_right 1 (Or.inl rfl) i hi
  have hDaI : price w base low 2 1 {0} ≤ w 2 (base 2) := by
    rcases h.invoices with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,q,_⟩
    exact q
  have hDaJ := h.omitted_D_left 0 (Or.inl rfl) 3 (Or.inr rfl)
  have gainS : value w 0 (X 0) ≤ price w base low 0 1 D :=
    h.j.sole.nh.disjoint.S_gain.le.trans (h.fails.le.trans (h.old.price_mono 0 1 (by decide)))
  have gainT := h.T_F.trans hT.le
  have gainJ : value w 3 (X 3) ≤ price w base low 3 3 {2} :=
    h.raw_old_J.le.trans (h.padded_core 3 3 2)
  have headC (i : Agent) (k : Fin 5) (hk : k ∈ C) :
      price w base low i 0 (C.erase k) ≤ value w i (X i) := by
    rcases (show k = 3 ∨ k = 4 by simpa [C] using hk) with rfl|rfl
    · exact h.j.sole.nh.free_paid i
    · exact h.j.sole.plain_C i
  have oldI : value w 2 (X 2) = w 2 (base 2) := by simp [h.old.old_price,threeOneTails,price]
  have hGI : w 2 (base 3) ≤ w 2 (base 2) := by
    have hh := h.j.sole.nh.disjoint.old_budget 2 3 (by decide)
    simpa [h.old.old_price,threeOneTails,price] using hh
  apply h.j.finish_layout e (by decide) K (by decide) (by decide)
  intro i j hij k hk
  fin_cases j
  · change k ∈ D at hk
    rcases (show k = 1 ∨ k = 0 by simpa [D] using hk) with rfl|rfl
    · fin_cases i
      · exact False.elim (hij rfl)
      · exact hDaT.trans gainT
      · have hh : price w base low 2 1 {0} ≤ price w base low 2 2 ∅ := by simpa [price] using hDaI
        exact hh
      · exact hDaJ.trans gainJ
    · fin_cases i
      · exact False.elim (hij rfl)
      · exact (hDb 1 (Or.inl rfl)).trans gainT
      · exact (hDb 2 (Or.inr rfl)).trans (by simpa [e,K,price] using oldI.le)
      · exact ((h.j.D_remainder_J 1 (Or.inl rfl)).trans h.raw_old_J.symm.le).trans gainJ
  · change k ∈ C at hk
    fin_cases i
    · exact (headC 0 k hk).trans gainS
    · exact False.elim (hij rfl)
    · exact (headC 2 k hk).trans (by simpa [e,K,price] using oldI.le)
    · exact (headC 3 k hk).trans gainJ
  · simp [K] at hk
  · have heq : k = 2 := by simpa [K] using hk
    subst k
    fin_cases i
    · simpa [e,K,price] using h.fails.le.trans (h.old.price_mono 0 1 (by decide : ({1} : Finset (Fin 5)) ⊆ D))
    · simpa [e,K,price,C] using h.T_raw_G.trans hT.le
    · simpa [e,K,price] using hGI
    · exact False.elim (hij rfl)

theorem SolePaidJIncompatibleContext.complete_native_Lv
    (hS : price w base low 0 3 {4} < price w base low 0 1 {1})
    (hJ : price w base low 3 0 {3,0} < price w base low 3 3 {2})
    (hvc : w 3 (low 4) ≤ w 3 (low 2))
    (hT : price w base low 1 0 {3,4} ≤ w 1 (base 2))
    (hG : w 2 (base 3) ≤ price w base low 2 0 {3,0,4})
    (hD : w 2 (base 1) ≤ price w base low 2 0 {3,0,4}) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y :=
  h.native_L_from_heads 4 2 (Or.inr rfl) (Or.inl rfl) (by decide)
    h.head_Lv_S (h.head_Lv_T hT)
    (fun k hk => (h.head_Lv_at_U_J hvc k hk).trans hJ.le) hG hD

theorem SolePaidJIncompatibleContext.complete_low_Lv
    (hS : price w base low 0 3 {4} < price w base low 0 1 {1})
    (hT : price w base low 1 0 {3,4} ≤ w 1 (base 2))
    (hG : price w base low 2 0 {3,0,4} < w 2 (base 3))
    (hD : price w base low 2 1 {1} < w 2 (base 3)) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  have hcb : w 2 (low 2) < w 2 (low 1) := by
    rcases h.invoices with ⟨_,_,_,_,_,_,_,_,_,_,q,_⟩
    exact q
  have hDc : price w base low 2 1 {2} ≤ w 2 (base 3) := by
    simp [price] at hD ⊢
    linarith
  exact h.low_L_from_heads 4 2 (Or.inr rfl) (Or.inl rfl) (by decide)
    h.head_Lv_S (h.head_Lv_T hT) hG.le hD.le hDc
theorem SolePaidJIncompatibleContext.complete_G_free_quote
    (hJ : price w base low 3 0 {3,0} < price w base low 3 3 {4}) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  have hb := h.old.nonnegative 2 (low 1)
  by_cases hG : w 2 (base 3) ≤ price w base low 2 0 {3,0,2}
  · by_cases hD : w 2 (base 1) ≤ price w base low 2 0 {3,0,2}
    · exact h.complete_native_Lc hJ hG hD
    · have hD' := lt_of_not_ge hD
      apply h.complete_D_currency
      · simp [price] at hG hD' ⊢
        linarith
      · simp [price] at hD' ⊢
        linarith
  · have hG' := lt_of_not_ge hG
    by_cases hD : w 2 (base 3) ≤ price w base low 2 1 {1}
    · exact h.complete_D_currency hD (hG'.le.trans hD)
    · exact h.complete_low_Lc hG' (lt_of_not_ge hD)

theorem SolePaidJIncompatibleContext.complete_G_other_quote
    (hS : price w base low 0 3 {4} < price w base low 0 1 {1})
    (hJ : price w base low 3 0 {3,0} < price w base low 3 3 {2})
    (hvc : w 3 (low 4) ≤ w 3 (low 2)) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  by_cases hT : price w base low 1 0 {3,4} ≤ w 1 (base 2)
  · have hb := h.old.nonnegative 2 (low 1)
    have hLc : price w base low 2 0 {3,0,2} ≤ price w base low 2 0 {3,0,4} := by
      sole_incompatible_prices h at 2
      simp [price,threeOneTails] at *
      linarith
    by_cases hG : w 2 (base 3) ≤ price w base low 2 0 {3,0,4}
    · by_cases hD : w 2 (base 1) ≤ price w base low 2 0 {3,0,4}
      · exact h.complete_native_Lv hS hJ hvc hT hG hD
      · have hD' := lt_of_not_ge hD
        apply h.complete_D_currency
        · simp [price] at hG hD' ⊢
          linarith
        · simp [price] at hLc hD' ⊢
          linarith
    · have hG' := lt_of_not_ge hG
      by_cases hD : w 2 (base 3) ≤ price w base low 2 1 {1}
      · exact h.complete_D_currency hD (hLc.trans (hG'.le.trans hD))
      · exact h.complete_low_Lv hS hT hG' (lt_of_not_ge hD)
  · exact h.complete_T_free_plain_veto (lt_of_not_ge hT)

end

end Pro22TwoClans
