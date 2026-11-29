import EFXFourThird.Distinct

/-! The common exact five-way case assembler, conditional until all four
nontrivial original-route proof fields have checked implementations. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

structure RemainingPatternProofs : Prop where
  threeFavorites : ∀ (v : Valuation) (p : Agent → Good),
    Nonnegative v → (∀ i, Canonical v i (p i)) →
    imageCard p = 3 → HasCompleteEFX v
  twoPairs : ∀ (v : Valuation) (p : Agent → Good),
    Nonnegative v → (∀ i, Canonical v i (p i)) →
    imageCard p = 2 → ¬hasTripleFiber p → HasCompleteEFX v
  threeAgainstOne : ∀ (v : Valuation) (p : Agent → Good),
    Nonnegative v → (∀ i, Canonical v i (p i)) →
    hasTripleFiber p → HasCompleteEFX v
  allShared : ∀ (v : Valuation) (p : Agent → Good),
    Nonnegative v → (∀ i, Canonical v i (p i)) →
    imageCard p = 1 → HasCompleteEFX v

theorem complete_from_checked_patterns (proofs : RemainingPatternProofs)
    (v : Valuation) (hn : Nonnegative v) : HasCompleteEFX v := by
  obtain ⟨p, hp⟩ := exists_canonical_profile v
  cases classify p with
  | distinct hc => exact complete_distinct_card v hn p hp hc
  | pairAndTwo hc => exact proofs.threeFavorites v p hn hp hc
  | twoPairs hc ht => exact proofs.twoPairs v p hn hp hc ht
  | tripleAndOne _ ht => exact proofs.threeAgainstOne v p hn hp ht
  | allShared hc => exact proofs.allShared v p hn hp hc

end EFXFourThird
#print axioms EFXFourThird.complete_from_checked_patterns
