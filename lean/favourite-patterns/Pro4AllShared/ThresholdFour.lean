import Pro4AllShared.ThresholdFourCuts

/-!
# Complete same-sponsor minimum-four threshold case

This module closes the greatest-four-bank and anchored-cut route from the
pinned same-row supplement. No threshold case is supplied as a parameter.
UNCHECKED SOURCE; replay requires the exact pinned Lean/Mathlib environment.
-/

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

theorem same4_anchored_complete
    {v : Valuation} {e h : Good} {o A : Agent} {f : Agent → ℝ}
    (ctx : AsymmetricContext v e h o f)
    (hcross : ∀ i j U V, PaidBanks v f (thresholdResidue e h) i j U V →
      U.card = 2 → V.card = 2 → i = j)
    {P Q S T : Finset Good}
    (hb : PaidBanks v f (thresholdResidue e h) A A P Q)
    (hP : P.card = 2) (hQ : Q.card = 2)
    (hdom : ∀ x ∈ P ∪ Q, ∀ z ∈ thresholdResidue e h \ (P ∪ Q), v A z ≤ v A x)
    (stock : ScalarStock (thresholdResidue e h) S T)
    (hPS : P ⊆ S) (hQT : Q ⊆ T)
    (hSR : S ⊆ P ∪ (thresholdResidue e h \ (P ∪ Q)))
    (hTR : T ⊆ Q ∪ (thresholdResidue e h \ (P ∪ Q)))
    (scalar : ScalarIsEFX v A S T) (hshort : S.card ≤ T.card) :
    HasCompleteEFX v := by
  have hSc := Finset.card_le_card hPS
  have hTc := Finset.card_le_card hQT
  have htotal := threshold_stock_card stock
  rw [thresholdResidue_card ctx.distinct] at htotal
  by_cases hS2 : S.card = 2
  · have hSP : P = S := Finset.eq_of_subset_of_card_le hPS (by omega)
    subst S
    have hT5 : T.card = 5 := by omega
    have hR3 := same4_spare_card ctx.distinct hb.1 hb.2.1 hb.2.2.1 hP hQ
    have hQR : Disjoint Q (thresholdResidue e h \ (P ∪ Q)) := by
      apply Finset.disjoint_left.mpr
      intro z hq hr
      exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_union.mpr (Or.inr hq))
    have hTeq : T = Q ∪ (thresholdResidue e h \ (P ∪ Q)) := by
      apply Finset.eq_of_subset_of_card_le hTR
      rw [Finset.card_union_of_disjoint hQR, hQ, hR3, hT5]
    exact same4_two_five_complete ctx hcross hb hP hQ hdom stock hTeq scalar hT5
  · have hS3 : S.card = 3 := by omega
    have hT4 : T.card = 4 := by omega
    exact same4_three_four_complete ctx hcross hb hP hQ stock hPS hSR hTR
      scalar hS3 hT4

/-- Complete same-sponsor-only minimum-four sector. The minimizing
sponsor is native on two pairs. The proof optimizes their four physical
marks, inserts the actual spares into an anchored literal scalar cut,
and exhausts both possible unordered cardinality shapes. -/
theorem same_sponsor_four_complete : SameSponsorThresholdCase 4 := by
  intro v e h o f ctx hmin hsame
  classical
  have hcross : ∀ i j U V, PaidBanks v f (thresholdResidue e h) i j U V →
      U.card = 2 → V.card = 2 → i = j := by
    intro i j U V hb hU hV
    exact hsame i j U V hb (by omega)
  obtain ⟨A, b, P₀, Q₀, hb₀, hw₀⟩ := hmin.1
  have hAb : A = b := hsame A b P₀ Q₀ hb₀ hw₀
  subst b
  have hloP := strictPaid_card_at_least_two (threshold_floor_nonnegative ctx A)
    (fun g hg => ctx.atom_bound A g ((mem_thresholdResidue e h g).mp hg).1)
    hb₀.1 hb₀.2.2.2.1
  have hloQ := strictPaid_card_at_least_two (threshold_floor_nonnegative ctx A)
    (fun g hg => ctx.atom_bound A g ((mem_thresholdResidue e h g).mp hg).1)
    hb₀.2.1 hb₀.2.2.2.2
  have hmarked : MarkedFour v f (thresholdResidue e h) A :=
    ⟨P₀, Q₀, hb₀, by omega, by omega⟩
  obtain ⟨P, Q, hb, hP, hQ, hdom⟩ := exists_top_four_banks hmarked
  obtain ⟨S, T, stock, hPS, hQT, hSR, hTR, scalar⟩ :=
    top_four_native_scalar ctx hb hP hQ hdom
  by_cases hshort : S.card ≤ T.card
  · exact same4_anchored_complete ctx hcross hb hP hQ hdom stock
      hPS hQT hSR hTR scalar hshort
  · have hdom' : ∀ x ∈ Q ∪ P,
        ∀ z ∈ thresholdResidue e h \ (Q ∪ P), v A z ≤ v A x := by
      simpa [Finset.union_comm] using hdom
    have hTR' : T ⊆ Q ∪ (thresholdResidue e h \ (Q ∪ P)) := by
      simpa [Finset.union_comm] using hTR
    have hSR' : S ⊆ P ∪ (thresholdResidue e h \ (Q ∪ P)) := by
      simpa [Finset.union_comm] using hSR
    exact same4_anchored_complete ctx hcross (paidBanks_swap hb) hQ hP hdom'
      stock.symm hQT hPS hTR' hSR' scalar.symm (by omega)

end Pro4AllShared

