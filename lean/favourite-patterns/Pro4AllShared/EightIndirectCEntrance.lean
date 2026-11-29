import Pro4AllShared.EightIndirectCEntranceCore
import Pro4AllShared.EightIndirectCStrong

namespace Pro4AllShared.IndirectC
open EFXFourThird EFXThirdMethod.Foundation

theorem start_complete
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (hm : EightMaximum v 0 f old 2 0 8)
    (pr : StartPrices v) : HasCompleteEFX v := by
  exact start_complete_from_strong strong_complete hn he hf hm pr

end Pro4AllShared.IndirectC
