import EFXFourThird.ProofAssembly
import Pro31Complete

/-! Interface composition for the exact favourite-pattern proof. The
all-shared theorem also supplies the existing three-against-one reduction.
This file deliberately declares no unrestricted final proof until all
explicit remaining route-specific inputs have been checked. -/
namespace EFXFourThird
open EFXThirdMethod.Foundation

abbrev DetachedThreeReplay : Prop := ∀ (v : Valuation) (p : Agent → Good),
  Nonnegative v → (∀ i, Canonical v i (p i)) → imageCard p = 3 → HasCompleteEFX v

abbrev TwoClansReplay : Prop := ∀ (v : Valuation) (p : Agent → Good),
  Nonnegative v → (∀ i, Canonical v i (p i)) →
  imageCard p = 2 → ¬ hasTripleFiber p → HasCompleteEFX v

theorem common_favourite_of_card_one (v : Valuation) (p : Agent → Good)
    (hp : ∀ i, Canonical v i (p i)) (hc : imageCard p = 1) :
    ∃ e : Good, ∀ i, Favorite v i e := by
  obtain ⟨e,hE⟩ := Finset.card_eq_one.mp hc
  refine ⟨e,?_⟩
  intro i
  have hMem : p i ∈ ((Finset.univ : Finset Agent).image p) :=
    Finset.mem_image_of_mem p (Finset.mem_univ i)
  have hi : p i = e := Finset.mem_singleton.mp (hE ▸ hMem)
  exact hi ▸ (hp i).1

theorem complete_from_three_route_replays
    (common : Pro31ThreeAgainstOne.AllSharedEndpoint)
    (three : DetachedThreeReplay) (two : TwoClansReplay)
    (v : Valuation) (hn : Nonnegative v) : HasCompleteEFX v := by
  apply complete_from_checked_patterns _ v hn
  refine ⟨three,two,Pro31ThreeAgainstOne.three_against_one_complete_conditional common,?_⟩
  intro w p hw hp hc
  obtain ⟨e,he⟩ := common_favourite_of_card_one w p hp hc
  exact common hw he

end EFXFourThird

#print axioms EFXFourThird.complete_from_three_route_replays
