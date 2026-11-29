import EFXFourThirdVerified

/-!
Check the unconditional endpoint against its expanded statement rather than
trusting the names of its predicates. The proof must handle unequal and
equal prices and must test deletion of a physical zero-valued good.
-/
namespace EFXFourThirdReleaseAudit

open Finset
open scoped BigOperators

abbrev Expected : Prop :=
  ∀ v : Fin 4 → Fin 9 → ℝ, (∀ i g, 0 ≤ v i g) →
    ∃ X : Fin 4 → Finset (Fin 9),
      (∀ g, ∃! i, g ∈ X i) ∧
      (∀ i j g, g ∈ X j →
        (∑ a ∈ (X j).erase g, v i a) ≤ ∑ a ∈ X i, v i a)

theorem checked_main_exact_type : Expected :=
  @EFXFourThird.efx_four_agents_nine_goods

theorem checked_expanded_exact_type : Expected :=
  @EFXFourThird.efx_four_agents_nine_goods_expanded

#print axioms EFXFourThird.efx_four_agents_nine_goods
#print axioms EFXFourThird.efx_four_agents_nine_goods_expanded
#print axioms checked_main_exact_type
#print axioms checked_expanded_exact_type

end EFXFourThirdReleaseAudit
