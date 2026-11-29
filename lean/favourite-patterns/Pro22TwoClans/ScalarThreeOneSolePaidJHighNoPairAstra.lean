import Pro22TwoClans.ScalarThreeOneSolePaidJHighMarkets

/-! When both old left rows cover the actual D-quartet deletions at G,
only I chooses between the two complete packets. -/

set_option maxHeartbeats 1500000
namespace Pro22TwoClans
open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo

theorem SolePaidJHighContext.complete_of_no_J_pair_veto_astra
    {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
    {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : SolePaidJHighContext w B base low lower X)
    (hS : ∀ k ∈ ({4,1,2} : Finset (Fin 5)),
      price w base low 0 1 (({4,1,2} : Finset (Fin 5)).erase k) ≤ w 0 (base 3))
    (hJ : ∀ k ∈ ({4,1,2} : Finset (Fin 5)),
      price w base low 3 1 (({4,1,2} : Finset (Fin 5)).erase k) ≤ w 3 (base 3)) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  let U : Finset (Fin 5) := {3,0}
  let R : Finset (Fin 5) := {4,1,2}
  have headC (i : Agent) (a : Fin 5) (ha : a ∈ U) :
      price w base low i 0 (U.erase a) ≤ value w i (X i) := by
    have haa : a = 3 ∨ a = 0 := by simpa [U] using ha
    rcases haa with rfl|rfl
    · change price w base low i 0 ({0} : Finset (Fin 5)) ≤ value w i (X i)
      exact h.old.source_subpacket i 0 (Or.inl rfl) {0} (by decide)
    · change price w base low i 0 ({3} : Finset (Fin 5)) ≤ value w i (X i)
      exact h.j.sole.plain_C i
  have headD_T (k : Fin 5) (hk : k ∈ R) :
      price w base low 1 1 (R.erase k) ≤ value w 1 (X 1) := by
    have he : k = 4 ∨ k = 1 ∨ k = 2 := by simpa [R] using hk
    rcases he with rfl|rfl|rfl
    · change price w base low 1 1 {1,2} ≤ value w 1 (X 1)
      exact h.double_right 1 2 (by decide) (by decide) (by decide) 1 (Or.inl rfl)
    · change price w base low 1 1 {4,2} ≤ value w 1 (X 1)
      exact h.double_right 4 2 (by decide) (by decide) (by decide) 1 (Or.inl rfl)
    · change price w base low 1 1 {4,1} ≤ value w 1 (X 1)
      exact h.double_right 4 1 (by decide) (by decide) (by decide) 1 (Or.inl rfl)
  have gainJ : value w 3 (X 3) ≤ price w base low 3 0 U := by
    simpa [U,h.old.old_price,threeOneTails,price] using h.j.offender_J.le
  have oldJ : value w 3 (X 3) = w 3 (base 3) := by
    simp [h.old.old_price,threeOneTails,price]
  have gainS : value w 0 (X 0) ≤ price w base low 0 1 R :=
    h.j.sole.S_veto.le.trans (h.old.price_mono 0 1 (by decide))
  by_cases hh : price w base low 2 1 R ≤ price w base low 2 0 U
  · let e : Agent → Agent := ![1,2,0,3]
    let K : Agent → Finset (Fin 5) := ![R,∅,U,∅]
    apply h.j.finish_layout e (by decide) K (by decide) (by decide)
    intro i j hij a ha
    fin_cases j
    · change price w base low i 1 (R.erase a) ≤ price w base low i (e i) (K i)
      change a ∈ R at ha
      fin_cases i
      · exact False.elim (hij rfl)
      · exact (headD_T a ha).trans (by simpa [e,K,price] using h.j.sole.nh.disjoint.T_gain.le)
      · exact (h.old.price_mono 2 1 (Finset.erase_subset _ _)).trans hh
      · simpa [e,K,price] using hJ a ha
    · simp [K] at ha
    · change price w base low i 0 (U.erase a) ≤ price w base low i (e i) (K i)
      change a ∈ U at ha
      fin_cases i
      · exact (headC 0 a ha).trans gainS
      · exact (headC 1 a ha).trans (by simpa [e,K,price] using h.j.sole.nh.disjoint.T_gain.le)
      · exact False.elim (hij rfl)
      · simpa [e,K,price,h.old.old_price,threeOneTails] using headC 3 a ha
    · simp [K] at ha
  · let e : Agent → Agent := ![3,2,1,0]
    let K : Agent → Finset (Fin 5) := ![∅,∅,R,U]
    have hh' : price w base low 2 0 U ≤ price w base low 2 1 R := le_of_not_ge hh
    apply h.j.finish_layout e (by decide) K (by decide) (by decide)
    intro i j hij a ha
    fin_cases j
    · simp [K] at ha
    · simp [K] at ha
    · change price w base low i 1 (R.erase a) ≤ price w base low i (e i) (K i)
      change a ∈ R at ha
      fin_cases i
      · simpa [e,K,price] using hS a ha
      · exact (headD_T a ha).trans (by simpa [e,K,price] using h.j.sole.nh.disjoint.T_gain.le)
      · exact False.elim (hij rfl)
      · exact (hJ a ha).trans (oldJ.symm.le.trans gainJ)
    · change price w base low i 0 (U.erase a) ≤ price w base low i (e i) (K i)
      change a ∈ U at ha
      fin_cases i
      · exact (headC 0 a ha).trans (by simpa [e,K,price] using h.j.sole.nh.disjoint.S_gain.le)
      · exact (headC 1 a ha).trans (by simpa [e,K,price] using h.j.sole.nh.disjoint.T_gain.le)
      · exact (h.old.price_mono 2 0 (Finset.erase_subset _ _)).trans hh'
      · exact False.elim (hij rfl)

end Pro22TwoClans
