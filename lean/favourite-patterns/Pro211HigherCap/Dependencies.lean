import Pro211HigherCap.Basic

/-!
# Physical marked-pair predicate for the higher-cap router

All former HigherCapRemaining obligations now have dedicated proof
modules. This file contains only the physical funded/guarding predicate;
it introduces no endpoint assumption or axiom.
                                                  
-/

namespace Pro211HigherCap
open EFXFourThird EFXThirdMethod.Foundation

/-- Distinct physical individually D-funded and C-guarding marks.
Both price comparisons are weak and allow equality and zero prices. -/
def DistinctFundedGuard (v : Valuation) (y z p q a : Good)
    (S : Finset Good) : Prop :=
  ∃ d e : Good, d ∈ S.erase a ∧ e ∈ S.erase a ∧ d ≠ e ∧
    v 3 a ≤ higherDelta v z p q + v 3 d ∧
    v 2 a - higherGamma v y z ≤ v 2 e

end Pro211HigherCap
