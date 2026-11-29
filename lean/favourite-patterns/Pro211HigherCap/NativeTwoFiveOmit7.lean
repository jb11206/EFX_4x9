import Pro211HigherCap.NativeTwoFiveReindex
import Pro211HigherCap.NativeTwoFiveOmit6

namespace Pro211HigherCap
open EFXFourThird EFXThirdMethod.Foundation
set_option maxHeartbeats 0

theorem native_two_five_minimum_7
    {v : Valuation} (h : NativeNumeric v)
    (cOrd : ∀ t : Good, 5 ≤ t.val → v 2 2 + v 2 t ≤ v 2 1)
    (gMax : ∀ t : Good, 5 ≤ t.val → v 3 t ≤ v 3 5)
    (dGuard : ∀ t ∈ ({3,4,6,7,8} : Finset Good),
      value v 3 (({3,4,6,7,8} : Finset Good).erase t) ≤ v 3 2 + v 3 5)
    (minChoice : ∀ r ∈ ({3,4,6,7,8} : Finset Good), v 2 7 ≤ v 2 r)
    (cPaid : v 2 1 < value v 2 (({3,4,6,7,8} : Finset Good).erase 7)) :
    HasCompleteEFX v := by
  let σ : Equiv.Perm Good := Equiv.swap 6 7
  have ho : ∀ t : Good, 5 ≤ t.val → 5 ≤ (σ t).val := by
    intro t ht
    fin_cases t <;> (try norm_num at ht) <;> decide
  exact (native_two_five_reindex (a := 6) (b := 7) σ
    (by decide) (by decide) (by decide) (by decide)
    (Or.inl ⟨by decide, by decide⟩) ho (by decide) (by decide)
    native_two_five_minimum_6) h cOrd gMax dGuard minChoice cPaid

end Pro211HigherCap
