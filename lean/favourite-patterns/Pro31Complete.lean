import Pro31Reduction
import Pro31ToBalanced

/-!
# Entire three-against-one favorite pattern -- CONDITIONAL, UNCHECKED

This file closes the source composition for all nonnegative additive real
valuations in the checkpoint's fixed-order 3+1 pattern. The strict-positive
case follows the pinned one-sided all-shared lift, mounted returns, exact
width reductions, and final balanced custody recuts. The perturbation
router restores every original physical deletion, including zero prices.

The exact all-shared theorem is the sole explicit proof parameter. No other unfinished-case parameter remains in the
final endpoint. This source has NOT been elaborated or kernel-checked:
the execution environment became unavailable before Lean could run.
-/

namespace Pro31ThreeAgainstOne
open EFXThirdMethod.Foundation EFXFourThird

/-- The bare-custody statement is discharged by the actual normalization,
width descent and balanced return, with no all-shared assumption needed. -/
theorem bare_custody_complete : BareCustodyStatement := by
  intro v x y hxy hpos hp X hc he hxd
  exact bare_modified_complete hxy hpos (strictPeaks31_weak hp) hc he hxd

/-- The complete positive strict 3+1 route, conditional on the exact
same-route common weak-favorite theorem. -/
theorem positive_strict_three_against_one_conditional
    (all_shared : AllSharedEndpoint) :
    PositiveStrict31Endpoint := by
  intro v x y hxy hpos hp
  rcases common_favorite_reduction_conditional all_shared hpos hp with
    hdone | ⟨X,hc,he,hxd⟩
  · exact hdone
  · exact bare_modified_complete hxy hpos (strictPeaks31_weak hp) hc he hxd

/-- Original nonnegative prices with normalized weak 3+1 favorites.
All ties and all zero-valued physical deletions are included. -/
theorem normalized_three_against_one_complete_conditional
    (all_shared : AllSharedEndpoint)
    (v : Valuation) (x y : Good) (hxy : x ≠ y)
    (hn : Nonnegative v) (hp : Peaks31 v x y) : HasCompleteEFX v :=
  reduce_normalized_to_positive_strict
    (positive_strict_three_against_one_conditional all_shared)
    v x y hxy hn hp

/-- Full fixed-physical-order 3+1 endpoint.
A fiber of cardinality exactly three automatically leaves the fourth row
at a distinct selected favorite. Every good has exactly one owner. -/
theorem three_against_one_complete_conditional
    (all_shared : AllSharedEndpoint)
    (v : Valuation) (p : Agent → Good)
    (hn : Nonnegative v) (hp : ∀ i, Canonical v i (p i))
    (ht : hasTripleFiber p) : HasCompleteEFX v :=
  complete_canonical_triple_fiber
    (positive_strict_three_against_one_conditional all_shared)
    v p hn hp ht

/-- Direct interface for the checkpoint's image-cardinality/fiber branch. -/
theorem pattern_triple_and_one_complete_conditional
    (all_shared : AllSharedEndpoint)
    (v : Valuation) (p : Agent → Good)
    (hn : Nonnegative v) (hp : ∀ i, Canonical v i (p i))
    (hpattern : imageCard p = 2 ∧ hasTripleFiber p) : HasCompleteEFX v :=
  three_against_one_complete_conditional all_shared v p hn hp hpattern.2

theorem three_against_one_conditional_target :
    ThreeAgainstOneConditionalTarget := by
  intro all_shared v p hn hp ht
  exact three_against_one_complete_conditional all_shared v p hn hp ht

end Pro31ThreeAgainstOne
