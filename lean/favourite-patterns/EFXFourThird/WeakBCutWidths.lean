import EFXFourThird.WeakBCutBalanced

/-! The exact lower weak-B width router: the original 2/4 and 3/3
vetoes close, and the protected physical support is kept in a y-quartet. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem weak_B_protected_small_y_widths
    {v : Valuation} {x y z p : Good} (ctx : OrientedThreeAnchors v x y z)
    (pL : p ∈ threeTails x y z)
    (dCap : NativePurePairCap v 3 z (threeTails x y z))
    (dp : ∀ H : Finset Good, H ⊆ (threeTails x y z).erase p →
      H.card = 3 → value v 3 H ≤ v 3 z + v 3 p)
    {M P K : Finset Good} (cut : WeakBProtectedCut v x y z p M P K)
    (lowK : ∀ r ∈ K, v 3 r ≤ v 3 p) :
    HasCompleteEFX v ∨ LowerCapYQuartet v x y z p P K := by
  rcases cut.width with sr | sr | sr
  · left
    obtain ⟨u,hu,he⟩ := shifted_hall_pure_quartet_omission ctx pL P cut.pTail sr.1
    obtain ⟨a,ka⟩ := Finset.card_eq_one.mp sr.2
    have aK : a ∈ K := by simp [ka]
    have aM := cut.kTail aK
    have eq : u = a := by
      by_contra hd
      have ap : a ∈ P := by rw [← he]; exact Finset.mem_erase.mpr ⟨Ne.symm hd,aM⟩
      exact Finset.disjoint_left.mp cut.stock.disjoint ap (Finset.mem_insert_of_mem aK)
    subst a
    have eq2 : value v 1 (insert y K) = v 1 y + v 1 u := by
      rw [ka,value_physical_pair v 1 (threeTails_avoids (Finset.mem_of_mem_erase hu)).2.1.symm]
    refine shifted_hall_lower_actual_2x4_cut ctx pL hu ?_ ?_ dp
    · rw [he]; exact cut.pureFloor
    · intro g hg
      rw [he] at hg ⊢
      exact (cut.scalar.1 g hg).trans (le_of_eq eq2)
  · left
    exact weak_B_balanced_scalar_complete ctx pL dCap dp P K sr.1 sr.2 lowK cut.pTail
      cut.kTail cut.stock cut.scalar cut.pureFloor
  · exact Or.inr ⟨cut.pTail,cut.kTail,sr.1,sr.2,cut.stock,cut.scalar.2,cut.pureFloor⟩

end EFXFourThird
