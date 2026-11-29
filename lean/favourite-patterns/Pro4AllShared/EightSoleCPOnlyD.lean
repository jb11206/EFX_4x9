import Pro4AllShared.EightSoleCFirstSplice
import Pro4AllShared.EightSoleCBothCones

/-!
# P-only-D native-bank orientation

The actual Q crop at A starts the opposite first splice. Its only surviving
D fee makes the original p+r native, after which both old pair cones buy
the two initial triple families and the general physical append completes.
                 
-/

set_option maxHeartbeats 0
set_option linter.unusedTactic false

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

theorem sole_c_p_only_d_complete
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f)
    (hm : EightMaximum v 0 f safeOld 2 0 8)
    (first : SoleCFirstPrices v 6 4)
    (hP : value v 2 {4,5} ≤ v 2 0)
    (hQ : value v 2 {6,7} ≤ v 2 0)
    (hPc : ∀ p ∈ ({4,5} : Finset Good), v 2 p + v 2 8 ≤ v 2 0)
    (hQc : ∀ q ∈ ({6,7} : Finset Good), v 2 q + v 2 8 ≤ v 2 0)
    (hDP : value v 3 {4,5} ≤ value v 3 {6,7})
    (hDT : value v 3 {1,2,3} ≤ value v 3 {6,7})
    (hPdebt : value v 3 {6,7} < v 3 4 + v 3 8)
    (hOwnPad : v 3 8 ≤ v 3 7) : HasCompleteEFX v := by
  classical
  by_contra hNo
  obtain ⟨_,_,hfee⟩ := sole_c_first_splice_other hn he hf hm first hNo
  have hDfee : value v 3 ({6,7} : Finset Good) < v 3 4 + v 3 2 := by
    (try norm_num [value] at hfee) <;> (try norm_num [value] at hPdebt) <;> norm_num [value]
    linarith
  exact hNo (sole_c_both_cones_splice_complete hn he hf hm first.b_deficient
    first.c_unsafe first.c_triple hP hQ hPc hQc hDP hDT hDfee first.d_order)

end Pro4AllShared

