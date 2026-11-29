import Pro22TwoClans.ScalarThreeOneSolePaidGuardFailureSAstra

/-! Five literal J large-debt exits, factored by which of raw D, L,
or raw G is largest at I. No extra rank or price assumption is used. -/
set_option maxHeartbeats 1800000

namespace Pro22TwoClans
open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo

section
variable {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
  {lower : Agent → ℝ} {X : Agent → Finset Good}
variable {h : SolePaidContext w B base low lower X} (g : SolePaidGuards h)
include g

theorem SolePaidGuards.L_head (i : Agent) (k : Fin 5)
    (hk : k ∈ ({3,0,1} : Finset (Fin 5))) :
    price w base low i 0 (({3,0,1} : Finset (Fin 5)).erase k) ≤ value w i (X i) := by
  have he : k = 3 ∨ k = 0 ∨ k = 1 := by simpa using hk
  rcases he with rfl|rfl|rfl
  · exact h.old.source_subpacket i 0 (Or.inl rfl) {0,1} (by decide)
  · rw [h.receipt]; exact g.small 1 (by decide) i
  · rw [h.receipt]; exact g.small 0 (by decide) i

private theorem SolePaidGuards.raw_G_T : w 1 (base 3) ≤ value w 1 (X 1) := by
  have hh := h.nh.disjoint.old_budget 1 3 (by decide)
  simpa [h.receipt,threeOneTails,h.old.old_price,price] using hh

private theorem SolePaidGuards.raw_G_old_J : value w 3 (X 3) = w 3 (base 3) := by
  simp [h.receipt,threeOneTails,price]

private theorem pad_price (i : Agent) (c : Agent) (a : Fin 5) :
    w i (base c) ≤ price w base low i c {a} := by
  simp only [price,Finset.sum_singleton]
  linarith [h.old.nonnegative i (low a)]

/-- Raw-D release when D is the largest I invoice. -/
theorem SolePaidGuards.J_raw_D
    (hbad : w 3 (base 3) < price w base low 3 0 {3,0,1})
    (hDL : price w base low 2 0 {3,0,1} ≤ w 2 (base 1))
    (hDG : w 2 (base 3) ≤ w 2 (base 1)) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  let L : Finset (Fin 5) := {3,0,1}
  let e : Agent → Agent := ![3,2,1,0]
  let K : Agent → Finset (Fin 5) := ![{4},∅,{2},L]
  have jgain := g.raw_G_old_J.le.trans hbad.le
  have sgain := h.nh.disjoint.S_gain.le.trans (pad_price g 0 3 4)
  have tgain := h.nh.disjoint.T_gain.le
  apply h.nh.disjoint.finish_layout e (by decide) K (by decide) (by decide)
  intro i j hij k hk
  fin_cases j
  · have he : k = 4 := by simpa [K] using hk
    subst k
    fin_cases i
    · exact False.elim (hij rfl)
    · simpa [e,K,price] using g.raw_G_T.trans tgain
    · simpa [e,K,price] using hDG.trans (pad_price g 2 1 2)
    · simpa [e,K,price,L] using hbad.le
  · simp [K] at hk
  · have he : k = 2 := by simpa [K] using hk
    subst k
    fin_cases i
    · simpa [e,K,price] using (h.old.core_budget 0 1 (Or.inr rfl)).trans sgain
    · simpa [e,K,price] using (h.old.core_budget 1 1 (Or.inr rfl)).trans tgain
    · exact False.elim (hij rfl)
    · simpa [e,K,price,L] using (h.old.core_budget 3 1 (Or.inr rfl)).trans jgain
  · change k ∈ L at hk
    fin_cases i
    · exact (g.L_head 0 k hk).trans sgain
    · exact (g.L_head 1 k hk).trans (by simpa [e,K,price] using tgain)
    · exact (h.old.price_mono 2 0 (Finset.erase_subset _ _)).trans (hDL.trans (pad_price g 2 1 2))
    · exact False.elim (hij rfl)

/-- Generic pad orientation: I chooses L, S gets D+a and J gets G+b.
The two physical labels a,b are exactly the two outside L. -/
private theorem SolePaidGuards.J_currency_L
    (a b : Fin 5) (ha : a ∈ ({4,2} : Finset (Fin 5)))
    (hb : b ∈ ({4,2} : Finset (Fin 5))) (hab : a ≠ b)
    (hSG : w 0 (base 3) ≤ price w base low 0 1 {a})
    (hLD : w 2 (base 1) ≤ price w base low 2 0 {3,0,1})
    (hLG : w 2 (base 3) ≤ price w base low 2 0 {3,0,1}) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  let L : Finset (Fin 5) := {3,0,1}
  let e : Agent → Agent := ![1,2,0,3]
  let K : Agent → Finset (Fin 5) := ![{a},∅,L,{b}]
  have sgain := h.nh.disjoint.S_gain.le.trans hSG
  have tgain := h.nh.disjoint.T_gain.le
  have jgain := g.raw_G_old_J.le.trans (pad_price g 3 3 b)
  have haL : a ∉ L := by rcases (show a = 4 ∨ a = 2 by simpa using ha) with rfl|rfl <;> decide
  have hbL : b ∉ L := by rcases (show b = 4 ∨ b = 2 by simpa using hb) with rfl|rfl <;> decide
  apply h.nh.disjoint.finish_layout e (by decide) K
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first | exact False.elim (hij rfl) | skip
    all_goals simp [K,Finset.disjoint_left,haL,hbL,hab,hab.symm]
  · simp [K,L,Fin.sum_univ_four]
  · intro i j hij k hk
    fin_cases j
    · have he : k = a := by simpa [K] using hk
      subst k
      fin_cases i
      · exact False.elim (hij rfl)
      · simpa [e,K,price] using (h.old.core_budget 1 1 (Or.inr rfl)).trans tgain
      · simpa [e,K,price,L] using hLD
      · simpa [e,K,price] using (h.old.core_budget 3 1 (Or.inr rfl)).trans jgain
    · simp [K] at hk
    · change k ∈ L at hk
      fin_cases i
      · exact (g.L_head 0 k hk).trans sgain
      · exact (g.L_head 1 k hk).trans (by simpa [e,K,price] using tgain)
      · exact False.elim (hij rfl)
      · exact (g.L_head 3 k hk).trans jgain
    · have he : k = b := by simpa [K] using hk
      subst k
      fin_cases i
      · simpa [e,K,price] using hSG
      · simpa [e,K,price] using g.raw_G_T.trans tgain
      · simpa [e,K,price,L] using hLG
      · exact False.elim (hij rfl)

/-- Dual pad orientation: I chooses G+b and J spends its L debt. -/
private theorem SolePaidGuards.J_currency_G
    (a b : Fin 5) (ha : a ∈ ({4,2} : Finset (Fin 5)))
    (hb : b ∈ ({4,2} : Finset (Fin 5))) (hab : a ≠ b)
    (hbad : w 3 (base 3) < price w base low 3 0 {3,0,1})
    (hSG : w 0 (base 3) ≤ price w base low 0 1 {a})
    (hGD : w 2 (base 1) ≤ w 2 (base 3))
    (hGL : price w base low 2 0 {3,0,1} ≤ w 2 (base 3)) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  let L : Finset (Fin 5) := {3,0,1}
  let e : Agent → Agent := ![1,2,3,0]
  let K : Agent → Finset (Fin 5) := ![{a},∅,{b},L]
  have sgain := h.nh.disjoint.S_gain.le.trans hSG
  have tgain := h.nh.disjoint.T_gain.le
  have jgain := g.raw_G_old_J.le.trans hbad.le
  have haL : a ∉ L := by rcases (show a = 4 ∨ a = 2 by simpa using ha) with rfl|rfl <;> decide
  have hbL : b ∉ L := by rcases (show b = 4 ∨ b = 2 by simpa using hb) with rfl|rfl <;> decide
  apply h.nh.disjoint.finish_layout e (by decide) K
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first | exact False.elim (hij rfl) | skip
    all_goals simp [K,Finset.disjoint_left,haL,hbL,hab,hab.symm]
  · simp [K,L,Fin.sum_univ_four]
  · intro i j hij k hk
    fin_cases j
    · have he : k = a := by simpa [K] using hk
      subst k
      fin_cases i
      · exact False.elim (hij rfl)
      · simpa [e,K,price] using (h.old.core_budget 1 1 (Or.inr rfl)).trans tgain
      · simpa [e,K,price] using hGD.trans (pad_price g 2 3 b)
      · simpa [e,K,price,L] using (h.old.core_budget 3 1 (Or.inr rfl)).trans jgain
    · simp [K] at hk
    · have he : k = b := by simpa [K] using hk
      subst k
      fin_cases i
      · simpa [e,K,price] using hSG
      · simpa [e,K,price] using g.raw_G_T.trans tgain
      · exact False.elim (hij rfl)
      · simpa [e,K,price,L] using hbad.le
    · change k ∈ L at hk
      fin_cases i
      · exact (g.L_head 0 k hk).trans sgain
      · exact (g.L_head 1 k hk).trans (by simpa [e,K,price] using tgain)
      · exact (h.old.price_mono 2 0 (Finset.erase_subset _ _)).trans (hGL.trans (pad_price g 2 3 b))
      · exact False.elim (hij rfl)

theorem SolePaidGuards.J_raw_L
    (hbad : w 3 (base 3) < price w base low 3 0 {3,0,1})
    (hSG : w 0 (base 3) < price w base low 0 1 {2})
    (hLD : w 2 (base 1) ≤ price w base low 2 0 {3,0,1})
    (hLG : w 2 (base 3) ≤ price w base low 2 0 {3,0,1}) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y :=
  g.J_currency_L 2 4 (by decide) (by decide) (by decide) hSG.le hLD hLG

theorem SolePaidGuards.J_raw_G
    (hbad : w 3 (base 3) < price w base low 3 0 {3,0,1})
    (hSG : w 0 (base 3) < price w base low 0 1 {2})
    (hGD : w 2 (base 1) ≤ w 2 (base 3))
    (hGL : price w base low 2 0 {3,0,1} ≤ w 2 (base 3)) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y :=
  g.J_currency_G 2 4 (by decide) (by decide) (by decide) hbad hSG.le hGD hGL

theorem SolePaidGuards.J_E_L
    (hbad : w 3 (base 3) < price w base low 3 0 {3,0,1})
    (hGE : w 0 (base 3) ≤ price w base low 0 1 {4})
    (hLD : w 2 (base 1) ≤ price w base low 2 0 {3,0,1})
    (hLG : w 2 (base 3) ≤ price w base low 2 0 {3,0,1}) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y :=
  g.J_currency_L 4 2 (by decide) (by decide) (by decide) hGE hLD hLG

theorem SolePaidGuards.J_E_G
    (hbad : w 3 (base 3) < price w base low 3 0 {3,0,1})
    (hGE : w 0 (base 3) ≤ price w base low 0 1 {4})
    (hGD : w 2 (base 1) ≤ w 2 (base 3))
    (hGL : price w base low 2 0 {3,0,1} ≤ w 2 (base 3)) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y :=
  g.J_currency_G 4 2 (by decide) (by decide) (by decide) hbad hGE hGD hGL

end
end Pro22TwoClans
