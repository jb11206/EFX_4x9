import Pro4AllShared.Routing
import Pro4AllShared.ThresholdComplete
import Pro4AllShared.SevenAugmentation

/-!
# Intermediate exhaustive interface after threshold and seven augmentation

CONDITIONAL on the exact remaining HardEightCompletion proposition.
No threshold or seven-augmentation theorem is a parameter any longer.
Complete.lean provides the stronger assembled endpoint, instantiating this
HardEightCompletion argument from the exact SafeZeroOneCompletion record.
The entire second-favourite router and no-entry fallback are included.
-/

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

theorem all_shared_complete_of_hard_eight
    (hardEight : HardEightCompletion)
    {v : Valuation} (hn : Nonnegative v) {e : Good}
    (he : ∀ i, Favorite v i e) : HasCompleteEFX v :=
  all_shared_complete_conditional
    (local_completion_of_augmentation_and_hard_eight seven_augmentation hardEight)
    asymmetric_threshold_master hn he

theorem allSharedTarget_of_hard_eight
    (hardEight : HardEightCompletion) : AllSharedTarget := by
  intro v hn e he
  exact all_shared_complete_of_hard_eight hardEight hn he

end Pro4AllShared

