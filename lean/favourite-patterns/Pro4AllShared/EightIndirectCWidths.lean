import Pro4AllShared.EightIndirectCWidthsStable
import Pro4AllShared.EightIndirectCWidthsT4
import Pro4AllShared.EightIndirectCWidthsT5
import Pro4AllShared.EightIndirectCWidthsT7
import Pro4AllShared.EightIndirectCWidthsT3
import Pro4AllShared.IndirectCStaticBounds
import Pro4AllShared.EightSafeGeometry
import Pro4AllShared.EightIndirectCLast

set_option maxHeartbeats 0
set_option maxRecDepth 4096

namespace Pro4AllShared.IndirectC
open EFXFourThird EFXThirdMethod.Foundation

theorem strong_complete_of_B_width
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (pr : StrongPrices v)
    (hbwidth : HeadBound v 1 F (v 1 6 + v 1 2))
 : HasCompleteEFX v := by
  classical
  by_cases hCwidth : HeadBound v 2 F (v 2 1 + v 2 8)
  · exact strong_complete_of_B_width_stable hn he hf pr hbwidth hCwidth
  obtain ⟨t,ht,htmin,hpaid⟩ := greatest_deletion_of_fee hCwidth
  simp only [F, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact strong_complete_of_B_width_t4 hn he hf pr hbwidth htmin hpaid
  · exact strong_complete_of_B_width_t5 hn he hf pr hbwidth htmin hpaid
  · exact strong_complete_of_B_width_t7 hn he hf pr hbwidth htmin hpaid
  · exact strong_complete_of_B_width_t3 hn he hf pr hbwidth htmin hpaid

end Pro4AllShared.IndirectC
