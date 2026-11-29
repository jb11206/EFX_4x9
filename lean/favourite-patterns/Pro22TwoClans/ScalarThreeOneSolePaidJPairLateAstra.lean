import Pro22TwoClans.ScalarThreeOneSolePaidJPairEarlyAstra

/-! Complementary high-G J-pair veto: the actual C-packet can pay the
D-quartet's J head. Prove the literal market without a Cartesian enumeration. -/

set_option maxHeartbeats 2500000

namespace Pro22TwoClans
open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo

theorem SolePaidJHighContext.complete_J_pair_low_astra
    {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
    {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : SolePaidJHighContext w B base low lower X)
    (hS : ∀ k ∈ ({4,1,2} : Finset (Fin 5)),
      price w base low 0 1 (({4,1,2} : Finset (Fin 5)).erase k) ≤ w 0 (base 3))
    (hmax : w 3 (low 2) ≤ w 3 (low 1))
    (hbad : w 3 (base 3) < price w base low 3 1 {4,1})
    (hU : price w base low 3 1 {4,1} ≤ price w base low 3 0 {3,0}) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  let U : Finset (Fin 5) := {3,0}
  let R : Finset (Fin 5) := {4,1,2}
  let L : Finset (Fin 5) := {4,1}
  have headC (i : Agent) (a : Fin 5) (ha : a ∈ U) :
      price w base low i 0 (U.erase a) ≤ value w i (X i) := by
    have he : a = 3 ∨ a = 0 := by simpa [U] using ha
    rcases he with rfl|rfl
    · change price w base low i 0 {0} ≤ value w i (X i)
      exact h.old.source_subpacket i 0 (Or.inl rfl) {0} (by decide)
    · change price w base low i 0 {3} ≤ value w i (X i)
      exact h.j.sole.plain_C i
  have oldJ : value w 3 (X 3) = w 3 (base 3) := by simp [h.old.old_price,threeOneTails,price]
  have gainU : value w 3 (X 3) ≤ price w base low 3 0 U := by
    rw [oldJ]; exact h.j.offender_J.le
  have gainS : value w 0 (X 0) ≤ w 0 (base 3) := h.j.sole.nh.disjoint.S_gain.le
  have gainR0 : value w 0 (X 0) ≤ price w base low 0 1 R :=
    h.j.sole.S_veto.le.trans (h.old.price_mono 0 1 (by decide))
  have right_F (i : Agent) (hi : i = 1 ∨ i = 2) : value w i (X i) ≤ w i (base 2) := by
    rcases hi with rfl|rfl
    · exact h.j.sole.nh.disjoint.T_gain.le
    · simp [h.old.old_price,threeOneTails,price]
  have right_G (i : Agent) (hi : i = 1 ∨ i = 2) : w i (base 3) ≤ value w i (X i) := by
    have hp := h.j.sole.nh.disjoint.old_budget i 3 (by rcases hi with rfl|rfl <;> decide)
    simpa [h.old.old_price,threeOneTails,price] using hp
  have hGpad0 : w 0 (base 3) ≤ price w base low 0 3 {2} := by
    simp only [price,Finset.sum_singleton]; linarith [h.old.nonnegative 0 (low 2)]
  have headR_right (i : Agent) (hi : i = 1 ∨ i = 2) (a : Fin 5) (ha : a ∈ R) :
      price w base low i 1 (R.erase a) ≤ value w i (X i) := by
    have he : a = 4 ∨ a = 1 ∨ a = 2 := by simpa [R] using ha
    rcases he with rfl|rfl|rfl
    · exact h.double_right 1 2 (by decide) (by decide) (by decide) i hi
    · exact h.double_right 4 2 (by decide) (by decide) (by decide) i hi
    · exact h.double_right 4 1 (by decide) (by decide) (by decide) i hi
  have headR_J (a : Fin 5) (ha : a ∈ R) :
      price w base low 3 1 (R.erase a) ≤ price w base low 3 0 U := by
    have he : a = 4 ∨ a = 1 ∨ a = 2 := by simpa [R] using ha
    rcases he with rfl|rfl|rfl
    · change price w base low 3 1 {1,2} ≤ price w base low 3 0 U
      have ht := h.j.J_pad_above_remainders
      have hd := h.old.source_budget 3 1 (Or.inr rfl)
      simp [h.j.sole.receipt,price,threeOneTails,U] at hd gainU ⊢
      linarith
    · change price w base low 3 1 {4,2} ≤ price w base low 3 0 U
      change price w base low 3 1 {4,1} ≤ price w base low 3 0 U at hU
      simp [price,U] at hU ⊢
      linarith
    · exact hU
  have headL_S (a : Fin 5) (ha : a ∈ L) :
      price w base low 0 1 (L.erase a) ≤ w 0 (base 3) := by
    have he : a = 4 ∨ a = 1 := by simpa [L] using ha
    rcases he with rfl|rfl
    · exact h.D1
    · exact h.E
  have headL_right (i : Agent) (hi : i = 1 ∨ i = 2) (a : Fin 5) (ha : a ∈ L) :
      price w base low i 1 (L.erase a) ≤ value w i (X i) := by
    have he : a = 4 ∨ a = 1 := by simpa [L] using ha
    rcases he with rfl|rfl
    · exact h.j.D_remainder_right 1 (Or.inl rfl) i hi
    · exact h.j.sole.sole_D i (by rcases hi with rfl|rfl <;> decide)
  have Lsub : L ⊆ R := by decide
  have iAccept (i : Agent)
      (ht : price w base low i 0 {3} ≤ price w base low i 1 R)
      (ha : price w base low i 0 {0} ≤ price w base low i 1 R)
      (a : Fin 5) (ham : a ∈ U) :
      price w base low i 0 (U.erase a) ≤ price w base low i 1 R := by
    have he : a = 3 ∨ a = 0 := by simpa [U] using ham
    rcases he with rfl|rfl
    · exact ha
    · exact ht
  by_cases hI : price w base low 2 0 {3} ≤ price w base low 2 1 R ∧
      price w base low 2 0 {0} ≤ price w base low 2 1 R
  · let e : Agent → Agent := ![3,2,1,0]
    let K : Agent → Finset (Fin 5) := ![∅,∅,R,U]
    apply h.j.finish_layout e (by decide) K (by decide) (by decide)
    intro i j hij a ha
    fin_cases j
    · simp [K] at ha
    · simp [K] at ha
    · change a ∈ R at ha
      fin_cases i
      · simpa [e,K,price] using hS a ha
      · exact (headR_right 1 (Or.inl rfl) a ha).trans
          (by simpa [e,K,price] using right_F 1 (Or.inl rfl))
      · exact False.elim (hij rfl)
      · exact headR_J a ha
    · change a ∈ U at ha
      fin_cases i
      · exact (headC 0 a ha).trans (by simpa [e,K,price] using gainS)
      · exact (headC 1 a ha).trans (by simpa [e,K,price] using right_F 1 (Or.inl rfl))
      · exact iAccept 2 hI.1 hI.2 a ha
      · exact False.elim (hij rfl)
  by_cases hT : price w base low 1 0 {3} ≤ price w base low 1 1 R ∧
      price w base low 1 0 {0} ≤ price w base low 1 1 R
  · let e : Agent → Agent := ![3,1,2,0]
    let K : Agent → Finset (Fin 5) := ![∅,R,∅,U]
    apply h.j.finish_layout e (by decide) K (by decide) (by decide)
    intro i j hij a ha
    fin_cases j
    · simp [K] at ha
    · change a ∈ R at ha
      fin_cases i
      · simpa [e,K,price] using hS a ha
      · exact False.elim (hij rfl)
      · exact (headR_right 2 (Or.inr rfl) a ha).trans
          (by simpa [e,K,price] using right_F 2 (Or.inr rfl))
      · exact headR_J a ha
    · simp [K] at ha
    · change a ∈ U at ha
      fin_cases i
      · exact (headC 0 a ha).trans (by simpa [e,K,price] using gainS)
      · exact iAccept 1 hT.1 hT.2 a ha
      · exact (headC 2 a ha).trans (by simpa [e,K,price] using right_F 2 (Or.inr rfl))
      · exact False.elim (hij rfl)
  have hWI : price w base low 2 1 R < price w base low 2 0 U := by
    by_contra! hh
    exact hI ⟨(h.old.price_mono 2 0 (by decide : ({3} : Finset (Fin 5)) ⊆ U)).trans hh,
      (h.old.price_mono 2 0 (by decide : ({0} : Finset (Fin 5)) ⊆ U)).trans hh⟩
  have hWT : price w base low 1 1 R < price w base low 1 0 U := by
    by_contra! hh
    exact hT ⟨(h.old.price_mono 1 0 (by decide : ({3} : Finset (Fin 5)) ⊆ U)).trans hh,
      (h.old.price_mono 1 0 (by decide : ({0} : Finset (Fin 5)) ⊆ U)).trans hh⟩
  by_cases hIG : w 2 (base 3) ≤ price w base low 2 0 U
  · let e : Agent → Agent := ![3,2,0,1]
    let K : Agent → Finset (Fin 5) := ![{2},∅,U,L]
    apply h.j.finish_layout e (by decide) K (by decide) (by decide)
    intro i j hij a ha
    fin_cases j
    · have he : a = 2 := by simpa [K] using ha
      subst a
      fin_cases i
      · exact False.elim (hij rfl)
      · simpa [e,K,price] using (right_G 1 (Or.inl rfl)).trans (right_F 1 (Or.inl rfl))
      · simpa [e,K,price,U] using hIG
      · simpa [e,K,price,L] using hbad.le
    · simp [K] at ha
    · change a ∈ U at ha
      fin_cases i
      · exact (headC 0 a ha).trans (gainS.trans hGpad0)
      · exact (headC 1 a ha).trans (by simpa [e,K,price] using right_F 1 (Or.inl rfl))
      · exact False.elim (hij rfl)
      · exact (headC 3 a ha).trans (oldJ.le.trans hbad.le)
    · change a ∈ L at ha
      fin_cases i
      · exact (headL_S a ha).trans hGpad0
      · exact (headL_right 1 (Or.inl rfl) a ha).trans
          (by simpa [e,K,price] using right_F 1 (Or.inl rfl))
      · exact (h.old.price_mono 2 1 ((Finset.erase_subset _ _).trans Lsub)).trans hWI.le
      · exact False.elim (hij rfl)
  by_cases hTG : w 1 (base 3) ≤ price w base low 1 0 U
  · let e : Agent → Agent := ![3,0,2,1]
    let K : Agent → Finset (Fin 5) := ![{2},U,∅,L]
    apply h.j.finish_layout e (by decide) K (by decide) (by decide)
    intro i j hij a ha
    fin_cases j
    · have he : a = 2 := by simpa [K] using ha
      subst a
      fin_cases i
      · exact False.elim (hij rfl)
      · simpa [e,K,price,U] using hTG
      · simpa [e,K,price] using (right_G 2 (Or.inr rfl)).trans (right_F 2 (Or.inr rfl))
      · simpa [e,K,price,L] using hbad.le
    · change a ∈ U at ha
      fin_cases i
      · exact (headC 0 a ha).trans (gainS.trans hGpad0)
      · exact False.elim (hij rfl)
      · exact (headC 2 a ha).trans (by simpa [e,K,price] using right_F 2 (Or.inr rfl))
      · exact (headC 3 a ha).trans (oldJ.le.trans hbad.le)
    · simp [K] at ha
    · change a ∈ L at ha
      fin_cases i
      · exact (headL_S a ha).trans hGpad0
      · exact (h.old.price_mono 1 1 ((Finset.erase_subset _ _).trans Lsub)).trans hWT.le
      · exact (headL_right 2 (Or.inr rfl) a ha).trans
          (by simpa [e,K,price] using right_F 2 (Or.inr rfl))
      · exact False.elim (hij rfl)
  let e : Agent → Agent := ![1,2,3,0]
  let K : Agent → Finset (Fin 5) := ![R,∅,∅,U]
  have hG' := (lt_of_not_ge hIG).le
  apply h.j.finish_layout e (by decide) K (by decide) (by decide)
  intro i j hij a ha
  fin_cases j
  · change a ∈ R at ha
    fin_cases i
    · exact False.elim (hij rfl)
    · exact (headR_right 1 (Or.inl rfl) a ha).trans (by simpa [e,K,price] using right_F 1 (Or.inl rfl))
    · exact (h.old.price_mono 2 1 (Finset.erase_subset _ _)).trans
        (hWI.le.trans (by simpa [e,K,price] using hG'))
    · exact headR_J a ha
  · simp [K] at ha
  · simp [K] at ha
  · change a ∈ U at ha
    fin_cases i
    · exact (headC 0 a ha).trans gainR0
    · exact (headC 1 a ha).trans (by simpa [e,K,price] using right_F 1 (Or.inl rfl))
    · exact (h.old.price_mono 2 0 (Finset.erase_subset _ _)).trans
        (by simpa [e,K,price] using hG')
    · exact False.elim (hij rfl)

end Pro22TwoClans
