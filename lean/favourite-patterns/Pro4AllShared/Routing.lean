import Pro4AllShared.SecondPatterns
import Pro4AllShared.CommonSecond
import Pro4AllShared.SecondTwoTwoEntrances
import Pro4AllShared.InvoiceAcquisition

/-!
# All four share a favourite: exhaustive conditional endpoint

UNCHECKED SOURCE. This file retains the generic conditional composition
interfaces for the entire outer second-favourite router. The stronger
Complete.lean endpoint instantiates the threshold master and local route;
its exact remaining parameter is SafeZeroOneCompletion.

The endpoint does not assume that an initial local allocation exists.
It does not invoke the first-favourite 3+1 theorem, another 4x9 proof,
another 3x8 theorem, or a solver certificate.
-/

namespace Pro4AllShared

open EFXFourThird EFXThirdMethod.Foundation

/-- Every second-favourite sector and the no-initial-entry fallback.
The exact local and threshold dependencies remain explicit. -/
theorem all_shared_complete_conditional
    (completeLocal : LocalCompletion)
    (master : AsymmetricThresholdMaster)
    {v : Valuation} (hn : Nonnegative v) {e : Good}
    (he : ∀ i, Favorite v i e) :
    HasCompleteEFX v := by
  classical
  let p : Agent → Good := second v e
  have hp : ∀ i, SecondFavorite v e i (p i) :=
    fun i => (second_spec v e i).1
  rcases second_label_cases p with hmatch | hcommon | htwo | hthree
  · obtain ⟨r, hdistinct⟩ := hmatch
    have hentry := local_entry_of_three_distinct_seconds hn he p hp r hdistinct
    exact completeLocal hn he (isLocalFloor_localFloor v e) hentry
  · obtain ⟨h, hh⟩ := hcommon
    have hsecond : ∀ i, SecondFavorite v e i h := by
      intro i
      simpa only [hh i] using hp i
    exact common_second_complete completeLocal master hn he hsecond
  · obtain ⟨σ, h, g, hhg, hprofile⟩ := htwo
    apply unpermute_rows_complete_efx σ
    let w : Valuation := fun i a => v (σ i) a
    have hnw : Nonnegative w := fun i a => hn (σ i) a
    have hew : ∀ i, Favorite w i e := fun i => he (σ i)
    have hws : ∀ i, SecondFavorite w e i ((![h,h,g,g] : Agent → Good) i) := by
      intro i
      have H := hp (σ i)
      change SecondFavorite w e i (p (σ i)) at H
      rw [congrFun hprofile i] at H
      exact H
    exact two_two_second_complete completeLocal hnw hew hhg hws
  · obtain ⟨σ, h, g, hhg, hprofile⟩ := hthree
    apply unpermute_rows_complete_efx σ
    let w : Valuation := fun i a => v (σ i) a
    have hnw : Nonnegative w := fun i a => hn (σ i) a
    have hew : ∀ i, Favorite w i e := fun i => he (σ i)
    have hws : ∀ i, SecondFavorite w e i ((![h,h,h,g] : Agent → Good) i) := by
      intro i
      have H := hp (σ i)
      change SecondFavorite w e i (p (σ i)) at H
      rw [congrFun hprofile i] at H
      exact H
    have hm : ∀ i, i ≠ (3 : Agent) → SecondFavorite w e i h := by
      intro i hi
      fin_cases i
      · simpa using hws 0
      · simpa using hws 1
      · simpa using hws 2
      · exact False.elim (hi rfl)
    have ho : SecondFavorite w e (3 : Agent) g := by simpa using hws 3
    by_cases hentry : LocalEntry w e (localFloor w e)
    · exact completeLocal hnw hew (isLocalFloor_localFloor w e) hentry
    · exact three_one_complete_of_invoices master hnw hew hhg hm ho
        (three_one_invoices_of_no_entry hnw hew hhg hm ho hentry)

/-- Earlier fine-grained conditional composition interface, retained for
compatibility. Complete.lean supplies these arguments from the assembled
source proofs and the exact SafeZeroOneCompletion parameter. -/
theorem all_shared_complete_from_remaining_cases
    (augment : SevenAugmentation)
    (hardEight : HardEightCompletion)
    (noBanks : NoBanksThresholdCase)
    (sameFour : SameSponsorThresholdCase 4)
    (sameFive : SameSponsorThresholdCase 5)
    (sameSix : SameSponsorThresholdCase 6)
    (sameSeven : SameSponsorThresholdCase 7)
    {v : Valuation} (hn : Nonnegative v) {e : Good}
    (he : ∀ i, Favorite v i e) :
    HasCompleteEFX v :=
  all_shared_complete_conditional
    (local_completion_of_augmentation_and_hard_eight augment hardEight)
    (threshold_master_of_remaining_cases noBanks sameFour sameFive sameSix sameSeven)
    hn he

/-- A reusable generic contract for the 3+1 worker, conditional on the two
explicit route arguments. Its common favourite is weak, not necessarily
the first physical maximizer. -/
theorem allSharedTarget_of_route_obligations
    (completeLocal : LocalCompletion)
    (master : AsymmetricThresholdMaster) :
    AllSharedTarget := by
  intro v hn e he
  exact all_shared_complete_conditional completeLocal master hn he

/-- Bridge to the checkpoint's canonical all-shared first-favourite stratum.
The underlying result continues to include all weak ties and all deletions. -/
theorem all_shared_complete_card_conditional
    (completeLocal : LocalCompletion)
    (master : AsymmetricThresholdMaster)
    {v : Valuation} (hn : Nonnegative v)
    (p : Agent → Good) (hp : ∀ i, Canonical v i (p i))
    (hc : imageCard p = 1) :
    HasCompleteEFX v := by
  obtain ⟨e, he⟩ := normalize_all_shared p hc
  apply all_shared_complete_conditional completeLocal master hn
  intro i
  simpa only [he i] using (hp i).1


/-- Compatibility endpoint for an unfinished in-route component that calls
the independent third-method 3x8 theorem. Its statement is exactly the
checkpoint's ThreeEndpoint, passed explicitly rather than postulated.

The two proof-builder parameters are still required: this declaration does
not turn the 3x8 theorem into a substitute for the missing local or threshold
proofs. The result is conditional on all three explicit inputs. -/
theorem all_shared_complete_conditional_with_three
    (three : ThreeEndpoint)
    (completeLocal : ThreeEndpoint → LocalCompletion)
    (master : ThreeEndpoint → AsymmetricThresholdMaster)
    {v : Valuation} (hn : Nonnegative v) {e : Good}
    (he : ∀ i, Favorite v i e) :
    HasCompleteEFX v :=
  all_shared_complete_conditional (completeLocal three) (master three) hn he

/-- The checkpoint abbreviation is definitionally the same-method 3x8 goal. -/
theorem threeEndpoint_is_exact_same_method_goal :
    ThreeEndpoint = EFXThirdMethod.Foundation.UnrestrictedThreeAgentsEightGoods := rfl

end Pro4AllShared
