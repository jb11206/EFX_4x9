import Pro4AllShared.EightGraphSafeThreeTPath
import Pro4AllShared.EightThreePairZeroFinish

/-!
# Source-circuit assembly with exactly the two-vertex obligation open

The two orientations of the three-source circuit are proved. The
two-vertex safe zero/one circuit below is the **explicit remaining
premise**, not an axiom or a checked proof of all-shared completion.
-/

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

abbrev SafeTwoTarget : Prop :=
  ∀ {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B K : Agent} {x p m : Good},
    Nonnegative v →
    (∀ i, Favorite v i e) →
    IsLocalFloor v e f →
    EightMaximum v e f X r t x →
    SeedSource v X t →
    B ≠ r → B ≠ t → SeedSource v X B →
    (∀ i a, a ∈ X t → v i a + v i x ≤ value v i (X i)) →
    m ∈ X t →
    value v B (X B) < value v B (insert x ((X t).erase m)) →
    MarkDebt v X x B K p →
    Relation.TransGen (StrictWholeEnvy v X) t K →
    HasCompleteEFX v

theorem safeZeroOne_completion_of_remaining_two
    (hTwo : SafeTwoTarget) : SafeZeroOneCompletion where
  two := hTwo
  threeTPath := safe_zero_one_three_t_path
  threePairPath := threePairPath_complete

#print axioms safeZeroOne_completion_of_remaining_two

end Pro4AllShared
