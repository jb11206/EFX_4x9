import EFXFourThird.LowerCapPureFourCardinality

/-! Complete original strong-B low-five continuation of the lower
detached cap, paying a physical G when possible and using the literal
minimum-cardinality route otherwise. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem lower_cap_strong_B_low_five_complete
    {v : Valuation} {x y z q m n : Good} (ctx : OrientedThreeAnchors v x y z)
    (dCap : NativePurePairCap v 3 z (threeTails x y z))
    (qL : q ∈ threeTails x y z)
    (qMax : ∀ a ∈ threeTails x y z, v 3 a ≤ v 3 q)
    (hm : m ∈ (threeTails x y z).erase q)
    (hn : n ∈ ((threeTails x y z).erase q).erase m)
    (mMax : ∀ a ∈ (threeTails x y z).erase q, v 3 a ≤ v 3 m)
    (nMax : ∀ a ∈ ((threeTails x y z).erase q).erase m, v 3 a ≤ v 3 n)
    (b3 : ∀ H : Finset Good, H ⊆ threeTails x y z → H.card = 3 → value v 1 H ≤ v 1 y)
    (noHall : ∀ a p, ¬ ShiftedHallPaid v x y z a p)
    (below : ∀ (i : Agent) (H : Finset Good), H ⊆ threeTails x y z →
      (q ∉ H ∨ m ∉ H ∨ n ∉ H) → value v i H < v i z) :
    HasCompleteEFX v := by
  let G := ({q,m,n} : Finset Good)
  by_cases shared : v 0 x ≤ value v 0 G ∨ v 1 x ≤ value v 1 G
  · exact lower_cap_mandatory_shared_paid_G ctx qL hm hn below shared
  by_cases cp : v 2 y ≤ value v 2 G
  · exact lower_cap_mandatory_C_paid_G ctx qL qMax hm hn mMax nMax b3 noHall below cp
  have ag : value v 0 G ≤ v 0 x := le_of_lt (lt_of_not_ge (not_or.mp shared).1)
  have cg : value v 2 G ≤ v 2 y := le_of_lt (lt_of_not_ge cp)
  by_cases dp : v 3 z < value v 3 G
  · exact lower_cap_mandatory_D_paid_G ctx qL qMax hm hn mMax nMax b3 noHall below ag cg dp
  have dg : value v 3 G ≤ v 3 z := le_of_not_gt dp
  have gs := mandatory_G_stocks ctx qL hm hn
  apply lower_cap_pure_four_cardinality_complete ctx gs
    (mandatory_top_three_D_dominates_low qMax mMax nMax) dCap dg
  intro i T ts tc
  fin_cases i
  · exact mandatory_all_three_caps_from_G gs.gCard below 0 (v 0 x) (ctx.favorites 0 z) ag T ts tc
  · exact b3 T ts tc
  · exact mandatory_all_three_caps_from_G gs.gCard below 2 (v 2 y) (ctx.favorites 2 z) cg T ts tc
  · exact mandatory_all_three_caps_from_G gs.gCard below 3 (v 3 z) le_rfl dg T ts tc

/-- All lower-cap profiles outside the actual weak-B strict pure-three
crossing are now closed on the original route. -/
theorem lower_cap_complete_or_actual_weak_B
    {v : Valuation} {x y z : Good} (ctx : OrientedThreeAnchors v x y z)
    (dCap : NativePurePairCap v 3 z (threeTails x y z)) :
    HasCompleteEFX v ∨
      ∃ q, LowerCapUnfinished v x y z q ∧
        ∃ H : Finset Good, H ⊆ threeTails x y z ∧ H.card = 3 ∧ v 1 y < value v 1 H := by
  rcases lower_cap_high_low_five_precise_frontier ctx dCap with h | ⟨q,front,sides⟩
  · exact Or.inl h
  rcases sides with weak | ⟨b3,m,n,hm,hn,mMax,nMax,below⟩
  · exact Or.inr ⟨q,front,weak⟩
  exact Or.inl (lower_cap_strong_B_low_five_complete ctx dCap front.qPure front.greatest hm hn
    mMax nMax b3 front.noHall below)

end EFXFourThird
