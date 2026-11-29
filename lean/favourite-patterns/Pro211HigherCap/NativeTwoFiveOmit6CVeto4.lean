import Pro211HigherCap.NativeTwoFiveOmit6CVetoTransport
import Pro211HigherCap.NativeTwoFiveOmit6CVeto3

namespace Pro211HigherCap
open EFXFourThird EFXThirdMethod.Foundation
set_option maxHeartbeats 0
set_option linter.unusedTactic false

theorem native_two_five_minimum_6_cveto_4
    {v : Valuation} (h : NativeNumeric v)
    (cOrd : ∀ t : Good, 5 ≤ t.val → v 2 2 + v 2 t ≤ v 2 1)
    (gMax : ∀ t : Good, 5 ≤ t.val → v 3 t ≤ v 3 5)
    (dGuard : ∀ t ∈ ({3,4,6,7,8} : Finset Good),
      value v 3 (({3,4,6,7,8} : Finset Good).erase t) ≤ v 3 2 + v 3 5)
    (minChoice : ∀ r ∈ ({3,4,6,7,8} : Finset Good), v 2 6 ≤ v 2 r)
    (cPaid : v 2 1 < value v 2 (({3,4,6,7,8} : Finset Good).erase 6))
    (aF : ∀ b ∈ ({3,4,7,8} : Finset Good), value v 0 (({3,4,7,8} : Finset Good).erase b) ≤ v 0 0)
    (bBase : v 1 1 + v 1 6 < v 1 2 + v 1 5)
    (bAll : ∀ b ∈ ({3,4,7,8} : Finset Good), value v 1 (({3,4,7,8} : Finset Good).erase b) < v 1 2 + v 1 5)
    (expense : v 2 1 + v 2 6 < value v 2 (({3,4,7,8} : Finset Good).erase 4)) :
    HasCompleteEFX v := by
  let σ : Equiv.Perm Good := Equiv.swap 3 4
  have ho : ∀ t : Good, 5 ≤ t.val → 5 ≤ (σ t).val := by
    intro t ht
    fin_cases t <;> (try norm_num at ht) <;> decide
  exact (native_two_five_omit_six_veto_transport (a := 3) (b := 4) σ
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inr ⟨by decide, by decide⟩) ho (by decide) (by decide) (by decide)
    native_two_five_minimum_6_cveto_3) h cOrd gMax dGuard minChoice cPaid aF bBase bAll expense

end Pro211HigherCap
