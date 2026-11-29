import Pro211HigherCap.NativeTwoFiveReindex
import Pro211HigherCap.NativeTwoFiveOmit3

namespace Pro211HigherCap
open EFXFourThird EFXThirdMethod.Foundation
set_option maxHeartbeats 0

theorem native_two_five_minimum_4
    {v : Valuation} (h : NativeNumeric v)
    (cOrd : ∀ t : Good, 5 ≤ t.val → v 2 2 + v 2 t ≤ v 2 1)
    (gMax : ∀ t : Good, 5 ≤ t.val → v 3 t ≤ v 3 5)
    (dGuard : ∀ t ∈ ({3,4,6,7,8} : Finset Good),
      value v 3 (({3,4,6,7,8} : Finset Good).erase t) ≤ v 3 2 + v 3 5)
    (minChoice : ∀ r ∈ ({3,4,6,7,8} : Finset Good), v 2 4 ≤ v 2 r)
    (cPaid : v 2 1 < value v 2 (({3,4,6,7,8} : Finset Good).erase 4)) :
    HasCompleteEFX v := by
  let σ : Equiv.Perm Good := Equiv.swap 3 4
  have ho : ∀ t : Good, 5 ≤ t.val → 5 ≤ (σ t).val := by
    intro t ht
    fin_cases t <;> (try norm_num at ht) <;> decide
  exact (native_two_five_reindex (a := 3) (b := 4) σ
    (by decide) (by decide) (by decide) (by decide)
    (Or.inr ⟨by decide, by decide⟩) ho (by decide) (by decide)
    native_two_five_minimum_3) h cOrd gMax dGuard minChoice cPaid

end Pro211HigherCap
