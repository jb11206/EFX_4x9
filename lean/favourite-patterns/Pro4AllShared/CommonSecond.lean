import Pro4AllShared.Entrances

/-!
# One common physical second favourite

UNCHECKED SOURCE. Distinct-sponsor minimum width four/five bank systems give
the concrete local entrances. All other bank systems use precisely the
asymmetric threshold master, with the same local floor at every row.
-/

namespace Pro4AllShared

open EFXFourThird EFXThirdMethod.Foundation

theorem common_second_minimum_small_entry
    {v : Valuation} {e h : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e)
    (hh : ∀ i, SecondFavorite v e i h)
    {d : ℕ} (hsmall : d = 4 ∨ d = 5)
    (hmin : MinimumPaidWidth v (localFloor v e) (thresholdResidue e h) d)
    {a b : Agent} {P Q : Finset Good}
    (hb : PaidBanks v (localFloor v e) (thresholdResidue e h) a b P Q)
    (hwidth : P.card + Q.card = d) (hab : a ≠ b) :
    LocalEntry v e (localFloor v e) := by
  classical
  have ctx := common_second_asymmetric_context hn he hh (0 : Agent)
  have hp2 := strictPaid_card_at_least_two (localFloor_nonnegative hn e a)
    (fun g hg => atom_le_localFloor v e a g
      ((mem_thresholdResidue e h g).mp hg).1) hb.1 hb.2.2.2.1
  have hq2 := strictPaid_card_at_least_two (localFloor_nonnegative hn e b)
    (fun g hg => atom_le_localFloor v e b g
      ((mem_thresholdResidue e h g).mp hg).1) hb.2.1 hb.2.2.2.2
  obtain ⟨hPH, hQH⟩ := minimumPaidWidth_heads hmin hb hwidth
  have make {a b : Agent} {P Q : Finset Good}
      (hb : PaidBanks v (localFloor v e) (thresholdResidue e h) a b P Q)
      (hab : a ≠ b) (hcP : P.card = 2 ∨ P.card = 3) (hcQ : Q.card = 2)
      (hhP : ∀ i, HeadBound v i P (localFloor v e i)) :
      LocalEntry v e (localFloor v e) := by
    obtain ⟨c, r, hac, har, hbc, hbr, hcr, _, _⟩ :=
      exists_threshold_reserve_roles a b (0 : Agent) hab
    exact local_entry_of_two_paid_packets hn he hab hac hbc
      hb.1 hb.2.1 hb.2.2.1 hcP hcQ
      (show localFloor v e a < value v a P from hb.2.2.2.1).le
      (show localFloor v e b < value v b Q from hb.2.2.2.2).le
      (hh c) (fun i _ => hhP i)
  by_cases hq : Q.card = 2
  · have hp : P.card = 2 ∨ P.card = 3 := by
      rcases hsmall with hsmall | hsmall <;> omega
    exact make hb hab hp hq hPH
  · have hp : P.card = 2 := by
      rcases hsmall with hsmall | hsmall <;> omega
    have hq3 : Q.card = 3 := by
      rcases hsmall with hsmall | hsmall <;> omega
    exact make (paidBanks_swap hb) hab.symm (Or.inr hq3) hp hQH

/-- With no local entry, a common second label excludes exactly the two
distinct-sponsor small-minimum sectors omitted by the threshold master. -/
theorem common_second_no_entry_complete
    (master : AsymmetricThresholdMaster)
    {v : Valuation} {e h : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e)
    (hh : ∀ i, SecondFavorite v e i h)
    (hNo : ¬ LocalEntry v e (localFloor v e)) :
    HasCompleteEFX v := by
  apply master v e h 0 (localFloor v e)
    (common_second_asymmetric_context hn he hh 0)
  intro d hd hmin a b P Q hb hwidth
  by_contra hab
  exact hNo (common_second_minimum_small_entry hn he hh hd hmin hb hwidth hab)

/-- Entire common-second sector, including the case with no initial local
allocation. Both remaining route dependencies are explicit parameters. -/
theorem common_second_complete
    (completeLocal : LocalCompletion) (master : AsymmetricThresholdMaster)
    {v : Valuation} {e h : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e)
    (hh : ∀ i, SecondFavorite v e i h) :
    HasCompleteEFX v := by
  by_cases hEntry : LocalEntry v e (localFloor v e)
  · exact completeLocal hn he (isLocalFloor_localFloor v e) hEntry
  · exact common_second_no_entry_complete master hn he hh hEntry

end Pro4AllShared
