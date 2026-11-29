import Pro4AllShared.EightIndirectCLastEa
import Pro4AllShared.EightIndirectCLastStable
import Pro4AllShared.EightIndirectCLastT7
import Pro4AllShared.EightIndirectCLastT2
import Pro4AllShared.EightIndirectCLastT5
import Pro4AllShared.EightIndirectCLastT3
import Pro4AllShared.EightIndirectCLastX
import Pro4AllShared.EightIndirectCLastNotX
import Pro4AllShared.IndirectCStaticBounds
import Pro4AllShared.EightSafeGeometry
import Pro4AllShared.EightIndirectCBase

set_option maxHeartbeats 0
set_option maxRecDepth 4096

namespace Pro4AllShared.IndirectC
open EFXFourThird EFXThirdMethod.Foundation

theorem last_C_width_complete
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (pr : StrongPrices v)
    (hbwidth : HeadBound v 1 F (v 1 6 + v 1 2))
    (hC : v 2 1 + v 2 8 < v 2 5 + v 2 7 + v 2 3)
    (hmin : v 2 4 ≤ v 2 5 ∧ v 2 4 ≤ v 2 7 ∧ v 2 4 ≤ v 2 3)
    (hB : v 1 6 + v 1 2 < v 1 1 + v 1 4)
 : HasCompleteEFX v := by
  classical
  by_cases hEa : v 2 6 + v 2 8 ≤ v 2 5 + v 2 7 + v 2 3
  · exact last_C_width_ea hn he hf pr hbwidth hC hmin hB hEa
  have hS := lt_of_not_ge hEa
  by_cases hbr : v 2 7 + v 2 2 ≤ v 2 6 + v 2 8
  · by_cases hstable : HeadBound v 2 ({7,2,5,3} : Finset Good) (v 2 6 + v 2 8)
    · exact last_C_width_stable hn he hf pr hbwidth hC hmin hB hS hbr hstable
    obtain ⟨t,ht,htmin,hpaid⟩ := greatest_deletion_of_fee hstable
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact last_C_width_t7 hn he hf pr hbwidth hC hmin hB hS hbr htmin hpaid
    · exact last_C_width_t2 hn he hf pr hbwidth hC hmin hB hS hbr htmin hpaid
    · exact last_C_width_t5 hn he hf pr hbwidth hC hmin hB hS hbr htmin hpaid
    · exact last_C_width_t3 hn he hf pr hbwidth hC hmin hB hS hbr htmin hpaid
  have hp := lt_of_not_ge hbr
  by_cases hX : v 2 8 + v 2 5 + v 2 3 ≤ v 2 7 + v 2 2
  · exact last_C_width_x hn he hf pr hbwidth hC hmin hB hS hp hX
  · exact last_C_width_notx hn he hf pr hbwidth hC hmin hB hS hp hX

end Pro4AllShared.IndirectC
