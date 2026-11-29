import Pro211HigherCap.OnePadInternal
import Pro211HigherCap.OnePadUpper

/-!
# Complete higher-cap native one-pad endpoint

This theorem is the pinned C scalar-market interval exhaustion: lower
spike, three closed scalar cuts, internal gap, and upper native-D bands.
There is no unproved C-branch endpoint parameter. Source is UNCHECKED
until replayed with Lean 4.36.0 and the pinned Mathlib revision.
-/

namespace Pro211HigherCap
open EFXFourThird EFXThirdMethod.Foundation

theorem one_pad_numeric_complete
    {v : Valuation} (h : NativeNumeric v) (one : NativeOnePad v)
    (rank : COutsideRank v) : HasCompleteEFX v := by
  have rank' := rank
  rcases rank with ⟨r56,r67,r78⟩
  have n8 := h.nonnegative 2 8
  by_cases lower : v 2 1 - v 2 2 ≤ v 2 5 - v 2 6 - v 2 7
  · exact one_pad_lower_spike h one rank' (by linarith)
  by_cases ad : v 2 1 - v 2 2 ≤ v 2 5 + v 2 8 - v 2 6
  · exact one_pad_scalar_ad h one rank' (by linarith) (by linarith)
  by_cases ac : v 2 1 - v 2 2 ≤ v 2 5 + v 2 7 - v 2 6
  · exact one_pad_scalar_ac h one rank' (by linarith) (by linarith)
  by_cases internal : v 2 1 - v 2 2 < v 2 5 - v 2 7 - v 2 8
  · exact one_pad_internal_complete h one rank' (lt_of_not_ge ac) internal
  by_cases ab : v 2 1 - v 2 2 ≤ v 2 5 + v 2 6 - v 2 7
  · exact one_pad_scalar_ab h one rank' (by linarith) (by linarith)
  · exact one_pad_upper_complete h one rank' (lt_of_not_ge ab)

/-- The exact former one_pad obligation, now with a complete proof body.
The failed-Hall witness is retained only for compatibility with the
exhaustive higher-cap router. -/
theorem higher_cap_one_pad_complete
    {v : Valuation} {x y z p q : Good}
    (h : HigherCapNative v x y z p q)
    (_noHall : NoShiftedHall v x y z)
    (one : ∀ s ∈ higherOutside x y z p q, v 3 s ≤ higherDelta v z p q) :
    HasCompleteEFX v := by
  obtain ⟨e,e0,e1,e2,e3,e4,outside,hn,r87,r76,r65⟩ :=
    exists_native_numeric h 2
  apply unpermute_goods_complete_efx e
  apply one_pad_numeric_complete hn
  · intro t ht
    have fact := one (e t) ((outside t).mpr ht)
    unfold higherDelta at fact
    rw [value_physical_pair v 3 h.topD.distinct] at fact
    change v 3 (e t) ≤ v 3 (e 3) + v 3 (e 4) - v 3 (e 2)
    simpa only [e2,e3,e4] using fact
  · exact ⟨r65,r76,r87⟩

end Pro211HigherCap
