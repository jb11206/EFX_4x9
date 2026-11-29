import EFXFourThird.ProofAssemblyGlue
import Pro4AllShared.AllSharedVerified

namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem common_favourite_verified : Pro31ThreeAgainstOne.AllSharedEndpoint := by
  intro v hn e he
  exact Pro4AllShared.all_shared_verified v hn e he

theorem three_against_one_verified
    (v : Valuation) (p : Agent → Good)
    (hn : Nonnegative v) (hp : ∀ i, Canonical v i (p i))
    (ht : hasTripleFiber p) : HasCompleteEFX v :=
  Pro31ThreeAgainstOne.three_against_one_complete_conditional
    common_favourite_verified v p hn hp ht

end EFXFourThird
#print axioms EFXFourThird.common_favourite_verified
#print axioms EFXFourThird.three_against_one_verified
