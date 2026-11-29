import EFXFourThird.FourPatternsVerified
import Pro22TwoClans.TwoClansFullIntegrationAstra

/-! The complete original-price favourite-pattern proof. The exact
two-clan proof supplies the only remaining input to the five-pattern
assembler; no case-completion hypothesis remains in either export. -/
namespace EFXFourThird
open EFXThirdMethod.Foundation
open scoped BigOperators

theorem efx_four_agents_nine_goods
    (v : Valuation) (hn : Nonnegative v) : HasCompleteEFX v :=
  complete_from_two_clans_replay Pro22TwoClans.complete_two_clans_astra v hn

theorem efx_four_agents_nine_goods_expanded
    (v : Fin 4 → Fin 9 → ℝ) (hn : ∀ i g, 0 ≤ v i g) :
    ∃ X : Fin 4 → Finset (Fin 9),
      (∀ g, ∃! i, g ∈ X i) ∧
      (∀ i j g, g ∈ X j →
        (∑ a ∈ (X j).erase g, v i a) ≤ ∑ a ∈ X i, v i a) :=
  efx_four_agents_nine_goods v hn

end EFXFourThird
