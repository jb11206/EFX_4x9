import Pro4AllShared.ThresholdFour
import Pro4AllShared.ThresholdFive
import Pro4AllShared.ThresholdNoBanks
import Pro4AllShared.ThresholdHigh

/-! Complete source-level asymmetric threshold master from the pinned route.
All same-sponsor widths and no-bank descent are discharged internally.
This source still requires replay with the exact pinned Lean/Mathlib setup. -/

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

theorem asymmetric_threshold_master : AsymmetricThresholdMaster :=
  threshold_master_of_remaining_cases no_banks_threshold_complete
    same_sponsor_four_complete same_sponsor_five_complete
    same_sponsor_six_threshold_complete same_sponsor_seven_threshold_complete

end Pro4AllShared

