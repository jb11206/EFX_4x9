import Pro4AllShared.EightSoleCGeneralSafe

/-!
# Both pair cones at sole unsafe C

The actual cone prices pay the two initial triple families directly. The
general pinned append then covers either status at D, including the
historical both-arrows W0 subcases and zero-valued appends.
                 
-/

set_option maxHeartbeats 0
set_option linter.unusedTactic false

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

theorem sole_c_both_cones_heads
    {v : Valuation} (hn : Nonnegative v)
    (hT : value v 2 {1,2,3} ≤ v 2 0)
    (hP : value v 2 {4,5} ≤ v 2 0)
    (hQ : value v 2 {6,7} ≤ v 2 0)
    (hUnsafe : v 2 0 < v 2 1 + v 2 8)
    (hPc : ∀ p ∈ ({4,5} : Finset Good), v 2 p + v 2 8 ≤ v 2 0)
    (hQc : ∀ q ∈ ({6,7} : Finset Good), v 2 q + v 2 8 ≤ v 2 0) :
    HeadBound v 2 ({4,5,3} : Finset Good) (v 2 1 + v 2 8) ∧
      HeadBound v 2 ({6,7,2} : Finset Good) (v 2 1 + v 2 8) := by
  have cp4 := hPc 4 (by decide)
  have cp5 := hPc 5 (by decide)
  have cq6 := hQc 6 (by decide)
  have cq7 := hQc 7 (by decide)
  have n21 := hn 2 1
  have n22 := hn 2 2
  have n23 := hn 2 3
  norm_num [value] at hT hP hQ
  constructor <;> intro g hg <;> fin_cases g <;>
    (try norm_num [value] at hg) <;> norm_num [value] <;> linarith

theorem sole_c_both_cones_splice_complete
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f)
    (hm : EightMaximum v 0 f safeOld 2 0 8)
    (hBdef : value v 1 {4,5} < v 1 0)
    (hUnsafe : v 2 0 < v 2 1 + v 2 8)
    (hT : value v 2 {1,2,3} ≤ v 2 0)
    (hP : value v 2 {4,5} ≤ v 2 0)
    (hQ : value v 2 {6,7} ≤ v 2 0)
    (hPc : ∀ p ∈ ({4,5} : Finset Good), v 2 p + v 2 8 ≤ v 2 0)
    (hQc : ∀ q ∈ ({6,7} : Finset Good), v 2 q + v 2 8 ≤ v 2 0)
    (hDP : value v 3 {4,5} ≤ value v 3 {6,7})
    (hDT : value v 3 {1,2,3} ≤ value v 3 {6,7})
    (hDfee : value v 3 {6,7} < v 3 4 + v 3 2)
    (hDorder : v 3 3 ≤ v 3 2) : HasCompleteEFX v := by
  obtain ⟨cPs,cQr⟩ := sole_c_both_cones_heads hn hT hP hQ hUnsafe hPc hQc
  exact sole_c_general_safe_splice_complete hn he hf hm hBdef hUnsafe
    hDP hDT hDfee hDorder cPs cQr

end Pro4AllShared

