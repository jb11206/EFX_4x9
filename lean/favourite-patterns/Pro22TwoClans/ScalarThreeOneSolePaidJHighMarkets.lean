import Pro22TwoClans.ScalarThreeOneSolePaidJHighSetup

/-! Actual D-head spend when S's prospective G rejects the D triple.
The fixed I buyer either takes the literal padded G packet or a greater
whole C/D packet; no native price is substituted for that receipt.
                                          -/

set_option maxHeartbeats 900000
set_option maxRecDepth 4000

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo

section

variable {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
  {lower : Agent → ℝ} {X : Agent → Finset Good}
variable (h : SolePaidJHighContext w B base low lower X)

include h

theorem SolePaidJHighContext.S_pair_veto (k : Fin 5)
    (hk : k ∈ ({4,1,2} : Finset (Fin 5)))
    (hbad : w 0 (base 3) < price w base low 0 1 (({4,1,2} : Finset (Fin 5)).erase k)) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  let R : Finset (Fin 5) := {4,1,2}
  let U : Finset (Fin 5) := {3,0}
  let P := R.erase k
  have hPP : P ⊆ R := Finset.erase_subset _ _
  have hPk : k ∉ P := by simp [P]
  have hRk : k ∈ R := hk
  have hPc : P.card = 2 := by
    rw [show P = R.erase k from rfl,Finset.card_erase_of_mem hRk]
    decide
  have hR0 : (0 : Fin 5) ∉ R := by decide
  have hR3 : (3 : Fin 5) ∉ R := by decide
  have hP0 : (0 : Fin 5) ∉ P := fun h0 => hR0 (hPP h0)
  have hP3 : (3 : Fin 5) ∉ P := fun h3 => hR3 (hPP h3)
  have hk0 : k ≠ 0 := fun e => hR0 (e ▸ hRk)
  have hk3 : k ≠ 3 := fun e => hR3 (e ▸ hRk)
  have hbad' : w 0 (base 3) < price w base low 0 1 P := hbad
  have headC (i : Agent) (a : Fin 5) (ha : a ∈ U) :
      price w base low i 0 (U.erase a) ≤ value w i (X i) := by
    have haa : a = 3 ∨ a = 0 := by simpa [U] using ha
    rcases haa with rfl|rfl
    · change price w base low i 0 ({0} : Finset (Fin 5)) ≤ value w i (X i)
      exact h.old.source_subpacket i 0 (Or.inl rfl) {0} (by decide)
    · change price w base low i 0 ({3} : Finset (Fin 5)) ≤ value w i (X i)
      exact h.j.sole.plain_C i
  have headD (i : Agent) (b : Fin 5) (hb : b ∈ R) :
      price w base low i 1 {b} ≤ if i = 0 then w i (base 3) else value w i (X i) := by
    have hbb : b = 4 ∨ b = 1 ∨ b = 2 := by simpa [R] using hb
    by_cases hi : i = 0
    · subst i
      simp only [if_pos rfl]
      rcases hbb with rfl|rfl|rfl
      · exact h.E
      · exact h.D1
      · exact h.D2
    simp only [if_neg hi]
    rcases hbb with rfl|hbb
    · exact h.j.sole.sole_D i hi
    by_cases hj : i = 3
    · subst i
      simpa [h.j.sole.receipt,threeOneTails,price] using h.j.D_remainder_J b hbb
    exact h.j.D_remainder_right b hbb i (by fin_cases i <;> simp_all)
  have headDP (i : Agent) (a : Fin 5) (ha : a ∈ P) :
      price w base low i 1 (P.erase a) ≤ if i = 0 then w i (base 3) else value w i (X i) := by
    have hc : (P.erase a).card = 1 := by rw [Finset.card_erase_of_mem ha,hPc]
    obtain ⟨b,hb⟩ := Finset.card_eq_one.mp hc
    rw [hb]
    exact headD i b (hPP (Finset.mem_of_mem_erase (by rw [hb]; simp)))
  have rawG_T : w 1 (base 3) ≤ value w 1 (X 1) := by
    have hb := h.j.sole.nh.disjoint.old_budget 1 3 (by decide)
    simpa [h.old.old_price,threeOneTails,price] using hb
  have rawG_J : value w 3 (X 3) = w 3 (base 3) := by
    simp [h.old.old_price,threeOneTails,price]
  have rawG_S : value w 0 (X 0) ≤ w 0 (base 3) := h.j.sole.nh.disjoint.S_gain.le
  have CgainJ : value w 3 (X 3) ≤ price w base low 3 0 U := by
    rw [rawG_J]; exact h.j.offender_J.le
  have Gbelow (i : Agent) : w i (base 3) ≤ price w base low i 3 {k} := by
    simp only [price,Finset.sum_singleton]
    linarith [h.old.nonnegative i (low k)]
  have finish (e : Agent → Agent) (he : Function.Bijective e) (K : Agent → Finset (Fin 5))
      (hd : ∀ i j, i ≠ j → Disjoint (K i) (K j))
      (hsize : (∑ i : Agent, (K i).card) = 5)
      (types : ∀ j, (e j = 0 ∧ K j = U) ∨ (e j = 1 ∧ K j = P) ∨
        K j = ∅ ∨ (e j = 3 ∧ K j = {k}))
      (reg : ∀ i, i ≠ 2 → value w i (X i) ≤ price w base low i (e i) (K i) ∧
        w i (base 3) ≤ price w base low i (e i) (K i))
      (IC : ∀ a ∈ U, price w base low 2 0 (U.erase a) ≤ price w base low 2 (e 2) (K 2))
      (ID : ∀ a ∈ P, price w base low 2 1 (P.erase a) ≤ price w base low 2 (e 2) (K 2))
      (IG : w 2 (base 3) ≤ price w base low 2 (e 2) (K 2)) :
      ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
    apply h.j.finish_layout e he K hd hsize
    intro i j hij a ha
    rcases types j with hC|hD|hF|hG
    · rw [hC.1,hC.2]; rw [hC.2] at ha
      by_cases hi : i = 2
      · subst i; exact IC a ha
      exact (headC i a ha).trans (reg i hi).1
    · rw [hD.1,hD.2]; rw [hD.2] at ha
      by_cases hi : i = 2
      · subst i; exact ID a ha
      have hh := headDP i a ha
      by_cases hi0 : i = 0
      · simp only [if_pos hi0] at hh
        exact hh.trans (reg i hi).2
      · simp only [if_neg hi0] at hh
        exact hh.trans (reg i hi).1
    · rw [hF] at ha
      exact False.elim (by simpa using ha)
    · rw [hG.1,hG.2]; rw [hG.2] at ha
      have ae := Finset.mem_singleton.mp ha
      subst a
      rw [Finset.erase_singleton]
      by_cases hi : i = 2
      · subst i; simpa [price] using IG
      simpa [price] using (reg i hi).2
  by_cases hgate :
      (∀ a ∈ U, price w base low 2 0 (U.erase a) ≤ price w base low 2 3 {k}) ∧
      (∀ a ∈ P, price w base low 2 1 (P.erase a) ≤ price w base low 2 3 {k})
  · let e : Agent → Agent := ![1,2,3,0]
    let K : Agent → Finset (Fin 5) := ![P,∅,{k},U]
    refine finish e (by decide) K ?_ ?_ ?_ ?_ hgate.1 hgate.2 (Gbelow 2)
    · intro i j hij
      fin_cases i <;> fin_cases j
      all_goals first | exact False.elim (hij rfl) | skip
      all_goals simp [K,U,Finset.disjoint_left,hk0,hk3,hk0.symm,hk3.symm,hP0,hP3,hPk]
      all_goals intro a ha; exact ⟨fun he => hP3 (he ▸ ha),fun he => hP0 (he ▸ ha)⟩
    · simp [K,U,Fin.sum_univ_four,hPc]
    · intro j; fin_cases j <;> simp [e,K]
    · intro i hi
      fin_cases i
      · exact ⟨rawG_S.trans hbad'.le,hbad'.le⟩
      · exact ⟨by simpa [e,K,price] using h.j.sole.nh.disjoint.T_gain.le,
          by simpa [e,K,price] using rawG_T.trans h.j.sole.nh.disjoint.T_gain.le⟩
      · exact False.elim (hi rfl)
      · exact ⟨CgainJ,rawG_J.symm.le.trans CgainJ⟩
  have hwhole : price w base low 2 3 {k} <
      max (price w base low 2 1 P) (price w base low 2 0 U) := by
    by_contra! hnot
    apply hgate
    constructor
    · intro a _
      exact (h.old.price_mono 2 0 (Finset.erase_subset _ _)).trans ((le_max_right _ _).trans hnot)
    · intro a _
      exact (h.old.price_mono 2 1 (Finset.erase_subset _ _)).trans ((le_max_left _ _).trans hnot)
  by_cases hchoose : price w base low 2 0 U ≤ price w base low 2 1 P
  · have hBK : price w base low 2 3 {k} < price w base low 2 1 P := by
      simpa [max_eq_left hchoose] using hwhole
    let e : Agent → Agent := ![3,2,1,0]
    let K : Agent → Finset (Fin 5) := ![{k},∅,P,U]
    refine finish e (by decide) K ?_ ?_ ?_ ?_ ?_ ?_ ((Gbelow 2).trans hBK.le)
    · intro i j hij
      fin_cases i <;> fin_cases j
      all_goals first | exact False.elim (hij rfl) | skip
      all_goals simp [K,U,Finset.disjoint_left,hk0,hk3,hk0.symm,hk3.symm,hP0,hP3,hPk]
      all_goals intro a ha; exact ⟨fun he => hP3 (he ▸ ha),fun he => hP0 (he ▸ ha)⟩
    · simp [K,U,Fin.sum_univ_four,hPc]
    · intro j; fin_cases j <;> simp [e,K]
    · intro i hi
      fin_cases i
      · exact ⟨rawG_S.trans (Gbelow 0),Gbelow 0⟩
      · exact ⟨by simpa [e,K,price] using h.j.sole.nh.disjoint.T_gain.le,
          by simpa [e,K,price] using rawG_T.trans h.j.sole.nh.disjoint.T_gain.le⟩
      · exact False.elim (hi rfl)
      · exact ⟨CgainJ,rawG_J.symm.le.trans CgainJ⟩
    · intro a _
      exact (h.old.price_mono 2 0 (Finset.erase_subset _ _)).trans hchoose
    · intro a _
      exact h.old.price_mono 2 1 (Finset.erase_subset _ _)
  · have hUB : price w base low 2 1 P ≤ price w base low 2 0 U := le_of_not_ge hchoose
    have hUK : price w base low 2 3 {k} < price w base low 2 0 U := by
      simpa [max_eq_right hUB] using hwhole
    let e : Agent → Agent := ![1,2,0,3]
    let K : Agent → Finset (Fin 5) := ![P,∅,U,{k}]
    refine finish e (by decide) K ?_ ?_ ?_ ?_ ?_ ?_ ((Gbelow 2).trans hUK.le)
    · intro i j hij
      fin_cases i <;> fin_cases j
      all_goals first | exact False.elim (hij rfl) | skip
      all_goals simp [K,U,Finset.disjoint_left,hk0,hk3,hk0.symm,hk3.symm,hP0,hP3,hPk]
      all_goals intro a ha; exact ⟨fun he => hP3 (he ▸ ha),fun he => hP0 (he ▸ ha)⟩
    · simp [K,U,Fin.sum_univ_four,hPc]
    · intro j; fin_cases j <;> simp [e,K]
    · intro i hi
      fin_cases i
      · exact ⟨rawG_S.trans hbad'.le,hbad'.le⟩
      · exact ⟨by simpa [e,K,price] using h.j.sole.nh.disjoint.T_gain.le,
          by simpa [e,K,price] using rawG_T.trans h.j.sole.nh.disjoint.T_gain.le⟩
      · exact False.elim (hi rfl)
      · exact ⟨rawG_J.le.trans (Gbelow 3),Gbelow 3⟩
    · intro a _
      exact h.old.price_mono 2 0 (Finset.erase_subset _ _)
    · intro a _
      exact (h.old.price_mono 2 1 (Finset.erase_subset _ _)).trans hUB

end

end Pro22TwoClans
