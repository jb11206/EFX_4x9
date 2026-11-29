import Pro4AllShared.ThresholdScalar

/-!
# Same-sponsor threshold minima of widths six and seven

UNCHECKED SOURCE. The proof is the high-width scalar paragraph of the pinned
asymmetric master. Both strict native floors survive the scalar cut.
An external charged physical head and the opposite whole side form a
width-six system, including when the omitted physical good has price zero.
-/

namespace Pro4AllShared

open EFXFourThird EFXThirdMethod.Foundation

theorem same_sponsor_high_threshold_complete
    {d : ℕ} (hd : d = 6 ∨ d = 7) :
    SameSponsorThresholdCase d := by
  classical
  intro v e h o f ctx minimum same
  obtain ⟨a, b, P, Q, banks, width⟩ := minimum.1
  have hab : a = b := same a b P Q banks width
  subst b
  obtain ⟨S, T, stock, paidS, paidT, scalar⟩ :=
    threshold_native_scalar ctx.nonnegative banks
  have first_caps
      {U V : Finset Good}
      (parts : ScalarStock (thresholdResidue e h) U V)
      (paidV : StrictPaid v f a V) :
      ∀ i, i ≠ a → HeadBound v i U (f i) := by
    intro i hia t ht
    by_contra! veto
    have hhead : U.erase t ⊆ thresholdResidue e h :=
      fun g hg => parts.left_subset (Finset.mem_of_mem_erase hg)
    have hdis : Disjoint (U.erase t) V := by
      apply Finset.disjoint_left.mpr
      intro g hg hgV
      exact Finset.disjoint_left.mp parts.disjoint
        (Finset.mem_of_mem_erase hg) hgV
    have hbank : PaidBanks v f (thresholdResidue e h) i a (U.erase t) V :=
      ⟨hhead, parts.right_subset, hdis, veto, paidV⟩
    have htotal : U.card + V.card = 7 := by
      simpa [thresholdResidue_card ctx.distinct] using threshold_stock_card parts
    have hpositive : 0 < U.card := Finset.card_pos.mpr ⟨t, ht⟩
    have hwidth : (U.erase t).card + V.card = 6 := by
      rw [Finset.card_erase_of_mem ht]
      omega
    rcases hd with hd | hd
    · have heq := same i a (U.erase t) V hbank (by omega)
      exact hia heq
    · have hmin := minimum.2 i a (U.erase t) V hbank
      omega
  have caps : ∀ i, i ≠ a →
      HeadBound v i S (f i) ∧ HeadBound v i T (f i) := by
    intro i hia
    exact ⟨first_caps stock paidT i hia, first_caps stock.symm paidS i hia⟩
  obtain ⟨b, hba⟩ := exists_ne a
  exact threshold_scalar_chooser_complete ctx hba.symm stock scalar
    (fun i hia _ => caps i hia)

theorem same_sponsor_six_threshold_complete : SameSponsorThresholdCase 6 :=
  same_sponsor_high_threshold_complete (Or.inl rfl)

theorem same_sponsor_seven_threshold_complete : SameSponsorThresholdCase 7 :=
  same_sponsor_high_threshold_complete (Or.inr rfl)

end Pro4AllShared

