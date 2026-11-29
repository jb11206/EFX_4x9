import Pro22TwoClans.ScalarThreeOneSolePaidGuardBaseAstra

/-! In the both-small-guards corner, S's actual large C veto determines
the omitted original. The names are physical, including zero-price items. -/
set_option maxHeartbeats 1700000

namespace Pro22TwoClans
open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo

section
variable {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
  {lower : Agent → ℝ} {X : Agent → Finset Good}
variable {h : SolePaidContext w B base low lower X} (g : SolePaidGuards h)
include g

theorem SolePaidGuards.large_failure_S
    (hbad : price w base low 0 1 {4} < price w base low 0 0 {3,0,1}) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  let L : Finset (Fin 5) := {3,0,1}
  let R : Finset (Fin 5) := {4,2}
  have hcheap : w 0 (low 2) < w 0 (low 4) := by
    have hs := h.S_veto
    have hvt := h.nh.free_gt_pad_at_D_veto 0 h.S_veto
    simp [h.receipt,threeOneTails,price] at hs hbad
    linarith
  have hdS := h.D_if_S_cheaper 2 (by decide) hcheap 0 (Or.inl rfl)
  have hdJ := h.D_if_S_cheaper 2 (by decide) hcheap 3 (Or.inr rfl)
  have hLgain := h.S_veto.trans hbad
  have headC (i : Agent) (k : Fin 5) (hk : k ∈ L) :
      price w base low i 0 (L.erase k) ≤ value w i (X i) := by
    have he : k = 3 ∨ k = 0 ∨ k = 1 := by simpa [L] using hk
    rcases he with rfl|rfl|rfl
    · change price w base low i 0 {0,1} ≤ value w i (X i)
      exact h.old.source_subpacket i 0 (Or.inl rfl) {0,1} (by decide)
    · rw [h.receipt]
      exact g.small 1 (by decide) i
    · rw [h.receipt]
      exact g.small 0 (by decide) i
  have hsmall : w 1 (low 2) < w 1 (low 3) := by
    by_contra! hnot
    let K : Agent → Finset (Fin 5) := ![L,{2},∅,∅]
    have gains (i : Agent) : value w i (X i) ≤ price w base low i (id i) (K i) := by
      fin_cases i
      · exact hLgain.le
      · simp [K,h.receipt,threeOneTails,price]
        exact hnot
      · simp [K,h.receipt,threeOneTails]
      · simp [K,h.receipt,threeOneTails]
    refine h.old.no_layout id Function.bijective_id K (by decide) (by decide) ?_ gains ⟨0,hLgain⟩
    apply layout_efx h.old.inventory w h.old.nonnegative h.old.premium id K
    intro i j hij k hk
    fin_cases j
    · exact (headC i k hk).trans (gains i)
    · have he : k = 2 := by simpa [K] using hk
      subst k
      have hc := h.old.core_budget i 1 (Or.inr rfl)
      simpa [K,price] using hc.trans (gains i)
    · simp [K] at hk
    · simp [K] at hk
  have hdT : price w base low 1 1 {2} ≤ value w 1 (X 1) := by
    simp [h.receipt,threeOneTails,price,hsmall.le]
  have hRgain : value w 0 (X 0) ≤ price w base low 0 1 R :=
    h.S_veto.le.trans (h.old.price_mono 0 1 (by decide))
  have headD_T (k : Fin 5) (hk : k ∈ R) :
      price w base low 1 1 (R.erase k) ≤ value w 1 (X 1) := by
    have he : k = 4 ∨ k = 2 := by simpa [R] using hk
    rcases he with rfl|rfl
    · exact hdT
    · exact h.sole_D 1 (by decide)
  have headD_J (k : Fin 5) (hk : k ∈ R) :
      price w base low 3 1 (R.erase k) ≤ value w 3 (X 3) := by
    have he : k = 4 ∨ k = 2 := by simpa [R] using hk
    rcases he with rfl|rfl
    · exact hdJ
    · exact h.sole_D 3 (by decide)
  have headD_S (k : Fin 5) (hk : k ∈ R) :
      price w base low 0 1 (R.erase k) ≤ price w base low 0 0 L := by
    have he : k = 4 ∨ k = 2 := by simpa [R] using hk
    rcases he with rfl|rfl
    · exact hdS.trans hLgain.le
    · exact hbad.le
  have gT : value w 1 (X 1) ≤ w 1 (base 2) := h.nh.disjoint.T_gain.le
  have oldJ : value w 3 (X 3) = w 3 (base 3) := by simp [h.receipt,threeOneTails,price]
  by_cases hchoose : price w base low 2 1 R ≤ price w base low 2 0 L
  · let e : Agent → Agent := ![1,2,0,3]
    let K : Agent → Finset (Fin 5) := ![R,∅,L,∅]
    apply h.nh.disjoint.finish_layout e (by decide) K (by decide) (by decide)
    intro i j hij k hk
    fin_cases j
    · change k ∈ R at hk
      fin_cases i
      · exact False.elim (hij rfl)
      · exact (headD_T k hk).trans (by simpa [e,K,price] using gT)
      · exact (h.old.price_mono 2 1 (Finset.erase_subset _ _)).trans hchoose
      · simpa [e,K,price,oldJ] using headD_J k hk
    · simp [K] at hk
    · change k ∈ L at hk
      fin_cases i
      · exact (headC 0 k hk).trans hRgain
      · exact (headC 1 k hk).trans (by simpa [e,K,price] using gT)
      · exact False.elim (hij rfl)
      · simpa [e,K,price,oldJ] using headC 3 k hk
    · simp [K] at hk
  · let e : Agent → Agent := ![0,2,1,3]
    let K : Agent → Finset (Fin 5) := ![L,∅,R,∅]
    have hb := le_of_not_ge hchoose
    apply h.nh.disjoint.finish_layout e (by decide) K (by decide) (by decide)
    intro i j hij k hk
    fin_cases j
    · change k ∈ L at hk
      fin_cases i
      · exact False.elim (hij rfl)
      · exact (headC 1 k hk).trans (by simpa [e,K,price] using gT)
      · exact (h.old.price_mono 2 0 (Finset.erase_subset _ _)).trans hb
      · simpa [e,K,price,oldJ] using headC 3 k hk
    · simp [K] at hk
    · change k ∈ R at hk
      fin_cases i
      · exact headD_S k hk
      · exact (headD_T k hk).trans (by simpa [e,K,price] using gT)
      · exact False.elim (hij rfl)
      · simpa [e,K,price,oldJ] using headD_J k hk
    · simp [K] at hk

end
end Pro22TwoClans
