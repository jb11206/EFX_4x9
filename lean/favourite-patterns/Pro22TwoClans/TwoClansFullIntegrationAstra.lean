import Pro22TwoClans.ScalarComplete
import Pro22TwoClans.TwoClansWithCheckedStarAstra

/-! Exact F39 scalar constructor plugged into the checked same-route upper
two-clan router. No completion callback remains on the final theorem. -/

namespace Pro22TwoClans
open EFXThirdMethod.Foundation EFXFourThird

theorem dominant_scalar_case_astra : DominantScalarCase := by
  intro v x y a b ctx hinter hd
  have hp : ∀ i, twoClanAnchors x y i = x ∨ twoClanAnchors x y i = y := by
    intro i
    fin_cases i <;> simp [twoClanAnchors]
  have hxset :
      ((Finset.univ : Finset Agent).filter (fun i => twoClanAnchors x y i = x)) =
        ({0,1} : Finset Agent) := by
    ext i
    fin_cases i <;> simp [twoClanAnchors,ctx.distinct,ctx.distinct.symm]
  have hyset :
      ((Finset.univ : Finset Agent).filter (fun i => twoClanAnchors x y i = y)) =
        ({2,3} : Finset Agent) := by
    ext i
    fin_cases i <;> simp [twoClanAnchors,ctx.distinct,ctx.distinct.symm]
  have hxc :
      ((Finset.univ : Finset Agent).filter (fun i => twoClanAnchors x y i = x)).card = 2 := by
    rw [hxset]
    decide
  have hyc :
      ((Finset.univ : Finset Agent).filter (fun i => twoClanAnchors x y i = y)).card = 2 := by
    rw [hyset]
    decide
  exact complete_scalar_clan_pattern v ctx.nonnegative (twoClanAnchors x y) x y a b
    ctx.distinct hd.distinct hd.left_pure hd.right_pure hp hxc hyc ctx.strict hinter

theorem complete_two_clans_astra
    (v : Valuation) (p : Agent → Good)
    (hn : Nonnegative v)
    (hp : ∀ i, Canonical v i (p i))
    (hcard : imageCard p = 2)
    (hnotTriple : ¬ hasTripleFiber p) :
    HasCompleteEFX v :=
  complete_two_clans_with_checked_star_astra dominant_scalar_case_astra v p hn hp hcard hnotTriple

end Pro22TwoClans

#check @Pro22TwoClans.dominant_scalar_case_astra
#check @Pro22TwoClans.complete_two_clans_astra
#print axioms Pro22TwoClans.dominant_scalar_case_astra
#print axioms Pro22TwoClans.complete_two_clans_astra
