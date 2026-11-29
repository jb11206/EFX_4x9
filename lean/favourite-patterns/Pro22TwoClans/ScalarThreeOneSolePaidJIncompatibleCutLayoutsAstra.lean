import Pro22TwoClans.ScalarThreeOneSolePaidJIncompatibleCutReceiptsAstra

/-! Three original-price layout forms for the two actual G-head quotes.
Completeness/disjointness is purely physical; every monetary comparison
is transitivity through its stated receipt. -/
set_option maxHeartbeats 2200000

namespace Pro22TwoClans
open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo

section
variable {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
  {lower : Agent → ℝ} {X : Agent → Finset Good}
variable (h : SolePaidJIncompatibleContext w B base low lower X)
include h

theorem SolePaidJIncompatibleContext.native_L_from_heads
    (p q : Fin 5) (hp : p = 2 ∨ p = 4) (hq : q = 2 ∨ q = 4) (hpq : p ≠ q)
    (sC : ∀ k ∈ solePaidL p, price w base low 0 0 ((solePaidL p).erase k) ≤ value w 0 (X 0))
    (tC : ∀ k ∈ solePaidL p, price w base low 1 0 ((solePaidL p).erase k) ≤ w 1 (base 2))
    (jC : ∀ k ∈ solePaidL p, price w base low 3 0 ((solePaidL p).erase k) ≤ price w base low 3 3 {q})
    (hG : w 2 (base 3) ≤ price w base low 2 0 (solePaidL p))
    (hD : w 2 (base 1) ≤ price w base low 2 0 (solePaidL p)) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  let e : Agent → Agent := ![1,2,0,3]
  let K : Agent → Finset (Fin 5) := ![{1},∅,solePaidL p,{q}]
  have sgain := h.j.sole.nh.disjoint.S_gain.le.trans h.fails.le
  have jgain : value w 3 (X 3) ≤ price w base low 3 3 {q} :=
    h.raw_old_J.le.trans (h.padded_core 3 3 q)
  apply h.j.finish_layout e (by decide) K
  · rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;> first | exact False.elim (hpq rfl) | decide
  · rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;> first | exact False.elim (hpq rfl) | decide
  · intro i j hij k hk
    fin_cases j
    · have heq : k = 1 := by simpa [K] using hk
      subst k
      fin_cases i
      · exact False.elim (hij rfl)
      · simpa [e,K,price] using (h.old.core_budget 1 1 (Or.inr rfl)).trans h.T_F
      · simpa [e,K,price] using hD
      · simpa [e,K,price] using (h.old.core_budget 3 1 (Or.inr rfl)).trans jgain
    · simp [K] at hk
    · change k ∈ solePaidL p at hk
      fin_cases i
      · exact (sC k hk).trans sgain
      · have hp' := tC k hk
        exact hp'.trans (by simp [e,K,price])
      · exact False.elim (hij rfl)
      · exact jC k hk
    · have heq : k = q := by simpa [K] using hk
      subst k
      fin_cases i
      · simpa [e,K,price] using h.fails.le
      · simpa [e,K,price] using h.T_raw_G
      · simpa [e,K,price] using hG
      · exact False.elim (hij rfl)

theorem SolePaidJIncompatibleContext.low_L_from_heads
    (p q : Fin 5) (hp : p = 2 ∨ p = 4) (hq : q = 2 ∨ q = 4) (hpq : p ≠ q)
    (sC : ∀ k ∈ solePaidL p, price w base low 0 0 ((solePaidL p).erase k) ≤ value w 0 (X 0))
    (tC : ∀ k ∈ solePaidL p, price w base low 1 0 ((solePaidL p).erase k) ≤ w 1 (base 2))
    (hG : price w base low 2 0 (solePaidL p) ≤ w 2 (base 3))
    (hD1 : price w base low 2 1 {1} ≤ w 2 (base 3))
    (hDq : price w base low 2 1 {q} ≤ w 2 (base 3)) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  let A : Finset (Fin 5) := {1,q}
  let e : Agent → Agent := ![1,2,3,0]
  let K : Agent → Finset (Fin 5) := ![A,∅,∅,solePaidL p]
  have sgain : value w 0 (X 0) ≤ price w base low 0 1 A :=
    h.j.sole.nh.disjoint.S_gain.le.trans (h.fails.le.trans (h.old.price_mono 0 1 (by simp [A])))
  have hq1 : (1 : Fin 5) ≠ q := by rcases hq with rfl|rfl <;> decide
  apply h.j.finish_layout e (by decide) K
  · rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;> first | exact False.elim (hpq rfl) | decide
  · rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;> first | exact False.elim (hpq rfl) | decide
  · intro i j hij k hk
    fin_cases j
    · change k ∈ A at hk
      change price w base low i 1 (A.erase k) ≤ price w base low i (e i) (K i)
      have heq : k = 1 ∨ k = q := by simpa [A] using hk
      rcases heq with hfirst|hsecond
      · subst k
        rw [show A.erase 1 = {q} by simp [A,Finset.erase_insert,hq1]]
        fin_cases i
        · exact False.elim (hij rfl)
        · have ho : price w base low 1 1 {q} ≤ value w 1 (X 1) := by
            rcases hq with rfl|rfl
            · exact h.j.D_remainder_right 2 (Or.inr rfl) 1 (Or.inl rfl)
            · exact h.j.sole.sole_D 1 (by decide)
          simpa [e,K,price] using ho.trans h.T_F
        · simpa [e,K,price] using hDq
        · have ho : price w base low 3 1 {q} ≤ value w 3 (X 3) := by
            rcases hq with rfl|rfl
            · rw [h.raw_old_J]; exact h.j.D_remainder_J 2 (Or.inr rfl)
            · exact h.j.sole.sole_D 3 (by decide)
          exact ho.trans (h.receipt_L_J p)
      · subst k
        rw [show A.erase q = {1} by
          rw [show A = ({1,q} : Finset (Fin 5)) from rfl,Finset.erase_insert_of_ne hq1,
            Finset.erase_singleton,Finset.insert_empty]]
        fin_cases i
        · exact False.elim (hij rfl)
        · simpa [e,K,price] using (h.j.D_remainder_right 1 (Or.inl rfl) 1 (Or.inl rfl)).trans h.T_F
        · simpa [e,K,price] using hD1
        · exact ((h.j.D_remainder_J 1 (Or.inl rfl)).trans h.raw_old_J.symm.le).trans
            (h.receipt_L_J p)
    · simp [K] at hk
    · simp [K] at hk
    · change k ∈ solePaidL p at hk
      fin_cases i
      · exact (sC k hk).trans sgain
      · exact (tC k hk).trans (by simp [e,K,price])
      · exact (h.old.price_mono 2 0 (Finset.erase_subset _ _)).trans (by
          simpa [e,K,price] using hG)
      · exact False.elim (hij rfl)

theorem SolePaidJIncompatibleContext.D_currency_with_pads
    (d g : Fin 5) (hd : d = 1 ∨ d = 4) (hg : g = 1 ∨ g = 4) (hdg : d ≠ g)
    (hG : w 2 (base 3) ≤ price w base low 2 1 {d})
    (hL : price w base low 2 0 (solePaidL 2) ≤ price w base low 2 1 {d}) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  let e : Agent → Agent := ![3,2,1,0]
  let K : Agent → Finset (Fin 5) := ![{g},∅,{d},solePaidL 2]
  have sgain := h.j.sole.nh.disjoint.S_gain.le.trans (h.padded_core 0 3 g)
  apply h.j.finish_layout e (by decide) K
  · rcases hd with rfl|rfl <;> rcases hg with rfl|rfl <;> first | exact False.elim (hdg rfl) | decide
  · rcases hd with rfl|rfl <;> rcases hg with rfl|rfl <;> first | exact False.elim (hdg rfl) | decide
  · intro i j hij k hk
    fin_cases j
    · have heq : k = g := by simpa [K] using hk
      subst k
      fin_cases i
      · exact False.elim (hij rfl)
      · simpa [e,K,price] using h.T_raw_G
      · simpa [e,K,price] using hG
      · simpa [e,K,price,h.raw_old_J] using h.receipt_L_J 2
    · simp [K] at hk
    · have heq : k = d := by simpa [K] using hk
      subst k
      fin_cases i
      · simpa [e,K,price] using (h.old.core_budget 0 1 (Or.inr rfl)).trans sgain
      · simpa [e,K,price] using (h.old.core_budget 1 1 (Or.inr rfl)).trans h.T_F
      · exact False.elim (hij rfl)
      · simpa [e,K,price] using (h.old.core_budget 3 1 (Or.inr rfl)).trans (h.receipt_L_J 2)
    · change k ∈ solePaidL 2 at hk
      fin_cases i
      · exact (h.head_Lc_old 0 (by decide) k hk).trans sgain
      · exact (h.head_Lc_old 1 (by decide) k hk).trans (by simpa [e,K,price] using h.T_F)
      · exact (h.old.price_mono 2 0 (Finset.erase_subset _ _)).trans hL
      · exact False.elim (hij rfl)

end
end Pro22TwoClans
