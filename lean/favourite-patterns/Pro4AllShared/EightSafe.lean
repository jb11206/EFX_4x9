import Pro4AllShared.EightSafeForward
import Pro4AllShared.EightSafeReverse

/-! Source-level interfaces for both globally safe two-positive crossings.
The old physical labels are transported unchanged by the caller. -/

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

theorem safe_forward_of_sources
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f)
    (hm : EightMaximum v 0 f safeOld 2 0 8)
    (hT : SeedSource v safeOld 0) (hP : SeedSource v safeOld 1)
    (hmix : SafeMixed v)
    (hAC : StrictWholeEnvy v safeOld 0 2)
    (hBD : StrictWholeEnvy v safeOld 1 3)
    (hCP : v 2 0 < v 2 4 + v 2 8)
    (hDT : value v 3 {6,7} < value v 3 {2,3,8}) : HasCompleteEFX v := by
  have base := safe_source_prices hT hP hmix
  apply safe_forward_crossed_complete hn he hf hm
  exact { toSafeSourcePrices := base
          a_to_c := by simpa [StrictWholeEnvy, safeOld, value] using hAC
          b_to_d := by simpa [StrictWholeEnvy, safeOld] using hBD
          c_pair_debt := hCP
          d_triple_debt := hDT }

theorem safe_reverse_of_sources
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f)
    (hm : EightMaximum v 0 f safeOld 2 0 8)
    (hT : SeedSource v safeOld 0) (hP : SeedSource v safeOld 1)
    (hmix : SafeMixed v)
    (hBC : StrictWholeEnvy v safeOld 1 2)
    (hAD : StrictWholeEnvy v safeOld 0 3)
    (hCT : v 2 0 < value v 2 {2,3,8})
    (hDP : value v 3 {6,7} < v 3 4 + v 3 8) : HasCompleteEFX v := by
  have base := safe_source_prices hT hP hmix
  apply safe_reverse_crossed_complete hn he hf hm
  exact { toSafeSourcePrices := base
          b_to_c := by simpa [StrictWholeEnvy, safeOld, value] using hBC
          a_to_d := by simpa [StrictWholeEnvy, safeOld] using hAD
          c_triple_debt := hCT
          d_pair_debt := hDP }

end Pro4AllShared

