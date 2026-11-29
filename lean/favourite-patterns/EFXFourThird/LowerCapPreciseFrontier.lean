import EFXFourThird.LowerCapStrongBLegalRouter

/-! Current exact exposed frontier of the original lower-detached-cap
proof. All actual Hall, low-B scalar and high-B five-block routes are
discharged before the two named final low-five wings. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

structure LowerCapUnfinished (v : Valuation) (x y z q : Good) : Prop where
  qPure : q ∈ threeTails x y z
  greatest : ∀ t ∈ threeTails x y z, v 3 t ≤ v 3 q
  low : LowerCapLowFive v x y z q
  noHall : ∀ a p, ¬ ShiftedHallPaid v x y z a p

theorem lower_cap_high_low_five_precise_frontier
    {v : Valuation} {x y z : Good} (ctx : OrientedThreeAnchors v x y z)
    (dCap : NativePurePairCap v 3 z (threeTails x y z)) :
    HasCompleteEFX v ∨ ∃ q : Good, LowerCapUnfinished v x y z q ∧
      ((∃ H : Finset Good, H ⊆ threeTails x y z ∧ H.card = 3 ∧ v 1 y < value v 1 H) ∨
      ((∀ H : Finset Good, H ⊆ threeTails x y z → H.card = 3 → value v 1 H ≤ v 1 y) ∧
        ∃ m n : Good,
          m ∈ (threeTails x y z).erase q ∧ n ∈ ((threeTails x y z).erase q).erase m ∧
          (∀ a ∈ (threeTails x y z).erase q, v 3 a ≤ v 3 m) ∧
          (∀ a ∈ ((threeTails x y z).erase q).erase m, v 3 a ≤ v 3 n) ∧
          ∀ (i : Agent) (H : Finset Good), H ⊆ threeTails x y z →
            (q ∉ H ∨ m ∉ H ∨ n ∉ H) → value v i H < v i z)) := by
  by_cases hh : ∃ a p : Good, ShiftedHallPaid v x y z a p
  · obtain ⟨a,p,good⟩ := hh
    exact Or.inl (shifted_hall_complete ctx good)
  have nh : ∀ a p, ¬ ShiftedHallPaid v x y z a p := fun a p h => hh ⟨a,p,h⟩
  rcases lower_cap_complete_or_low_five ctx dCap with h | ⟨q,qL,qMax,low⟩
  · exact Or.inl h
  by_cases b3 : ∀ H : Finset Good, H ⊆ threeTails x y z → H.card = 3 → value v 1 H ≤ v 1 y
  · rcases lower_cap_strong_B_reduce_to_three_mandatory ctx dCap qL low b3 nh with h | h
    · exact Or.inl h
    · exact Or.inr ⟨q,⟨qL,qMax,low,nh⟩,Or.inr ⟨b3,h⟩⟩
  push Not at b3
  exact Or.inr ⟨q,⟨qL,qMax,low,nh⟩,Or.inl b3⟩

end EFXFourThird
