import Pro22TwoClans.ScalarThreeOneSolePaidJHighNoPairAstra

/-! High-G J-pair veto when J pays the whole C+t+a from the vetoed D-pair.
I chooses between the two actual packets, with no custody assumption. -/
set_option maxHeartbeats 1200000

namespace Pro22TwoClans
open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo

theorem SolePaidJHighContext.complete_J_pair_high_astra
    {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
    {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : SolePaidJHighContext w B base low lower X)
    (hBU : price w base low 3 0 {3,0} ≤ price w base low 3 1 {4,1}) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  let U : Finset (Fin 5) := {3,0}
  let V : Finset (Fin 5) := {3,0,2}
  let L : Finset (Fin 5) := {4,1}
  have headC_old (i : Agent) (hi : i ≠ 3) (a : Fin 5) (ha : a ∈ V) :
      price w base low i 0 (V.erase a) ≤ value w i (X i) := by
    have he : a = 3 ∨ a = 0 ∨ a = 2 := by simpa [V] using ha
    rcases he with rfl|rfl|rfl
    · change price w base low i 0 {0,2} ≤ value w i (X i)
      exact h.old.source_subpacket i 0 (Or.inl rfl) {0,2} (by decide)
    · change price w base low i 0 {3,2} ≤ value w i (X i)
      exact h.j.sole.small_C i hi 2 (by decide)
    · change price w base low i 0 {3,0} ≤ value w i (X i)
      exact h.j.sole.small_C i hi 0 (by decide)
  have oldJ : value w 3 (X 3) = w 3 (base 3) := by
    simp [h.old.old_price,threeOneTails,price]
  have gainU : value w 3 (X 3) ≤ price w base low 3 0 U := by
    rw [oldJ]; exact h.j.offender_J.le
  have headC_J (a : Fin 5) (ha : a ∈ V) :
      price w base low 3 0 (V.erase a) ≤ price w base low 3 0 U := by
    have he : a = 3 ∨ a = 0 ∨ a = 2 := by simpa [V] using ha
    rcases he with rfl|rfl|rfl
    · change price w base low 3 0 {0,2} ≤ price w base low 3 0 U
      exact (h.old.source_subpacket 3 0 (Or.inl rfl) {0,2} (by decide)).trans gainU
    · change price w base low 3 0 {3,2} ≤ price w base low 3 0 {3,0}
      have hm := h.j.maximum_J 2 (by decide)
      simp [price]
      linarith
    · rfl
  have headD_S (a : Fin 5) (ha : a ∈ L) :
      price w base low 0 1 (L.erase a) ≤ w 0 (base 3) := by
    have he : a = 4 ∨ a = 1 := by simpa [L] using ha
    rcases he with rfl|rfl
    · exact h.D1
    · exact h.E
  have headD_T (a : Fin 5) (ha : a ∈ L) :
      price w base low 1 1 (L.erase a) ≤ value w 1 (X 1) := by
    have he : a = 4 ∨ a = 1 := by simpa [L] using ha
    rcases he with rfl|rfl
    · exact h.j.D_remainder_right 1 (Or.inl rfl) 1 (Or.inl rfl)
    · exact h.j.sole.sole_D 1 (by decide)
  have headD_J (a : Fin 5) (ha : a ∈ L) :
      price w base low 3 1 (L.erase a) ≤ value w 3 (X 3) := by
    have he : a = 4 ∨ a = 1 := by simpa [L] using ha
    rcases he with rfl|rfl
    · rw [oldJ]
      exact h.j.D_remainder_J 1 (Or.inl rfl)
    · exact h.j.sole.sole_D 3 (by decide)
  have gainV := gainU.trans (h.old.price_mono 3 0 (by decide : U ⊆ V))
  by_cases hchoose : price w base low 2 1 L ≤ price w base low 2 0 V
  · let e : Agent → Agent := ![3,2,0,1]
    let K : Agent → Finset (Fin 5) := ![∅,∅,V,L]
    apply h.j.finish_layout e (by decide) K (by decide) (by decide)
    intro i j hij a ha
    fin_cases j
    · simp [K] at ha
    · simp [K] at ha
    · change a ∈ V at ha
      fin_cases i
      · exact (headC_old 0 (by decide) a ha).trans
          (by simpa [e,K,price] using h.j.sole.nh.disjoint.S_gain.le)
      · exact (headC_old 1 (by decide) a ha).trans
          (by simpa [e,K,price] using h.j.sole.nh.disjoint.T_gain.le)
      · exact False.elim (hij rfl)
      · exact (headC_J a ha).trans hBU
    · change a ∈ L at ha
      fin_cases i
      · simpa [e,K,price] using headD_S a ha
      · exact (headD_T a ha).trans (by simpa [e,K,price] using h.j.sole.nh.disjoint.T_gain.le)
      · exact (h.old.price_mono 2 1 (Finset.erase_subset _ _)).trans hchoose
      · exact False.elim (hij rfl)
  · have hchoose' := le_of_not_ge hchoose
    let e : Agent → Agent := ![3,2,1,0]
    let K : Agent → Finset (Fin 5) := ![∅,∅,L,V]
    apply h.j.finish_layout e (by decide) K (by decide) (by decide)
    intro i j hij a ha
    fin_cases j
    · simp [K] at ha
    · simp [K] at ha
    · change a ∈ L at ha
      fin_cases i
      · simpa [e,K,price] using headD_S a ha
      · exact (headD_T a ha).trans (by simpa [e,K,price] using h.j.sole.nh.disjoint.T_gain.le)
      · exact False.elim (hij rfl)
      · exact (headD_J a ha).trans gainV
    · change a ∈ V at ha
      fin_cases i
      · exact (headC_old 0 (by decide) a ha).trans
          (by simpa [e,K,price] using h.j.sole.nh.disjoint.S_gain.le)
      · exact (headC_old 1 (by decide) a ha).trans
          (by simpa [e,K,price] using h.j.sole.nh.disjoint.T_gain.le)
      · exact (h.old.price_mono 2 0 (Finset.erase_subset _ _)).trans hchoose'
      · exact False.elim (hij rfl)

end Pro22TwoClans
