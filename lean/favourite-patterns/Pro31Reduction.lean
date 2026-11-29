import Pro31Custody
import Pro31Mounted
import Pro31Perturbation

/-!
# Exact conditional reduction to bare custody

The all-shared statement is the exact explicit temporary parameter.
Mounted custody is discharged by Pro31Mounted. Pro31Complete composes
this reduction with the subsequent bare normalization, exact width descent,
and balanced receipt derivation.

STATUS: UNCHECKED. No local Lean invocation was possible.
-/

namespace Pro31ThreeAgainstOne
open EFXThirdMethod.Foundation EFXFourThird

/-- Under a hypothetical failure, every usable modified witness can be
returned unless the minority owns precisely the singleton shared favorite. -/
theorem bare_of_failed_modified_return
    {v : Valuation} {x y : Good}
    (hpos : ∀ i g, 0 < v i g) (hp : StrictPeaks31 v x y)
    (hno : ¬ HasCompleteEFX v)
    {X : Agent → Finset Good}
    (hc : Complete X) (he : LiteralEFX (inflate v x y) X) :
    X 3 = {x} := by
  classical
  have hx : x ∈ X 3 := by
    by_contra hh
    exact hno (restore_of_not_owned (peaks31_minority (strictPeaks31_weak hp))
      hc he hh)
  have hsmall : (X 3).card < 2 := by
    by_contra! hh
    exact hno (mounted_return hpos hp hc he hx hh)
  have hcard : (X 3).card = 1 := by
    have hz := Finset.card_pos.mpr (show (X 3).Nonempty from ⟨x,hx⟩)
    omega
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp hcard
  have hxz : x = z := by simpa [hz] using hx
  simpa [← hxz] using hz

/-- The exact one-sided all-shared reduction. The common favorite in the
modified profile is weak; the original fixed physical tie order is intact. -/
theorem common_favorite_reduction_conditional
    (all_shared : AllSharedEndpoint)
    {v : Valuation} {x y : Good}
    (hpos : ∀ i g, 0 < v i g) (hp : StrictPeaks31 v x y) :
    HasCompleteEFX v ∨
      ∃ X : Agent → Finset Good, Complete X ∧
        LiteralEFX (inflate v x y) X ∧ X 3 = {x} := by
  classical
  by_cases hdone : HasCompleteEFX v
  · exact Or.inl hdone
  have hn : Nonnegative v := fun i g => (hpos i g).le
  obtain ⟨X,hc,he⟩ := modified_complete_conditional all_shared hn
    (strictPeaks31_weak hp)
  exact Or.inr ⟨X,hc,he,bare_of_failed_modified_return hpos hp hdone hc he⟩

/-- In a counterexample the modified profile has bare minority x, a
majority y-pair, and no empty packet. These are actual physical statements. -/
theorem bare_pair_reduction_conditional
    (all_shared : AllSharedEndpoint)
    {v : Valuation} {x y : Good} (hxy : x ≠ y)
    (hpos : ∀ i g, 0 < v i g) (hp : StrictPeaks31 v x y)
    (hno : ¬ HasCompleteEFX v) :
    ∃ (X : Agent → Finset Good) (a : Agent),
      Complete X ∧ LiteralEFX (inflate v x y) X ∧ X 3 = {x} ∧
      a ≠ 3 ∧ y ∈ X a ∧ (X a).card = 2 ∧
      ∀ i, (X i).Nonempty := by
  rcases common_favorite_reduction_conditional all_shared hpos hp with hd | hw
  · exact False.elim (hno hd)
  obtain ⟨X,hc,he,hx⟩ := hw
  obtain ⟨a,hy,_⟩ := hc y
  have ha : a ≠ 3 := by
    intro hh
    subst a
    rw [hx,Finset.mem_singleton] at hy
    exact hxy hy.symm
  have hsize := bare_minority_y_width_eq_two hxy hpos
    (strictPeaks31_weak hp) hc he hx hy hno
  exact ⟨X,a,hc,he,hx,ha,hy,hsize,
    fun i => positive_efx_nonempty31 (inflate_positive hpos) hc he i⟩

/-- Exact bare-custody statement, discharged by bare_custody_complete in
Pro31Complete. This declaration itself is a proposition, not an axiom. -/
def BareCustodyStatement : Prop :=
  ∀ (v : Valuation) (x y : Good), x ≠ y →
    (∀ i g, 0 < v i g) → StrictPeaks31 v x y →
    ∀ X : Agent → Finset Good, Complete X →
      LiteralEFX (inflate v x y) X → X 3 = {x} → HasCompleteEFX v

/-- The requested conditional signature. Pro31Complete supplies its proof.
The all_shared argument is the only endpoint dependency. -/
def ThreeAgainstOneConditionalTarget : Prop :=
  ∀ (all_shared : AllSharedEndpoint)
    (v : Valuation) (p : Agent → Good),
    Nonnegative v → (∀ i, Canonical v i (p i)) →
      hasTripleFiber p → HasCompleteEFX v

end Pro31ThreeAgainstOne
