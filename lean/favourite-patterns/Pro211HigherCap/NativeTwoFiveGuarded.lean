import Pro211HigherCap.NativeTwoFiveGuardedGood
import Pro211HigherCap.NativeTwoFiveGuardedA3
import Pro211HigherCap.NativeTwoFiveGuardedA6
import Pro211HigherCap.NativeTwoFiveGuardedReindex

namespace Pro211HigherCap
open EFXFourThird EFXThirdMethod.Foundation
set_option maxHeartbeats 0

theorem native_two_five_guarded_complete
    {v : Valuation} (h : NativeNumeric v)
    (cOrd : ∀ t : Good, 5 ≤ t.val → v 2 2 + v 2 t ≤ v 2 1)
    (dGuard : ∀ t ∈ ({3,4,6,7,8} : Finset Good),
      value v 3 (({3,4,6,7,8} : Finset Good).erase t) ≤ v 3 2 + v 3 5)
    (cGuard : ∀ t ∈ ({3,4,6,7,8} : Finset Good),
      value v 2 (({3,4,6,7,8} : Finset Good).erase t) ≤ v 2 1) :
    HasCompleteEFX v := by
  classical
  by_cases aGuard : ∀ t ∈ ({3,4,6,7,8} : Finset Good),
      value v 0 (({3,4,6,7,8} : Finset Good).erase t) ≤ v 0 0
  · exact native_two_five_guarded_good h cOrd dGuard cGuard aGuard
  push Not at aGuard
  obtain ⟨t,ht,aPaid⟩ := aGuard
  fin_cases t
  · norm_num at ht
  · norm_num at ht
  · norm_num at ht
  · exact native_two_five_guarded_a3 h cOrd dGuard cGuard aPaid
  · let σ : Equiv.Perm Good := Equiv.swap 3 4
    have ho : ∀ t : Good, 5 ≤ t.val → 5 ≤ (σ t).val := by
      intro t ht
      fin_cases t <;> (try norm_num at ht) <;> decide
    exact (native_two_five_guarded_charge_reindex (a := 3) (b := 4) σ
      (by decide) (by decide) (by decide) (by decide)
      (Or.inr ⟨by decide, by decide⟩) ho (by decide) (by decide)
      native_two_five_guarded_a3) h cOrd dGuard cGuard aPaid
  · norm_num at ht
  · exact native_two_five_guarded_a6 h cOrd dGuard cGuard aPaid
  · let σ : Equiv.Perm Good := Equiv.swap 6 7
    have ho : ∀ t : Good, 5 ≤ t.val → 5 ≤ (σ t).val := by
      intro t ht
      fin_cases t <;> (try norm_num at ht) <;> decide
    exact (native_two_five_guarded_charge_reindex (a := 6) (b := 7) σ
      (by decide) (by decide) (by decide) (by decide)
      (Or.inl ⟨by decide, by decide⟩) ho (by decide) (by decide)
      native_two_five_guarded_a6) h cOrd dGuard cGuard aPaid
  · let σ : Equiv.Perm Good := Equiv.swap 6 8
    have ho : ∀ t : Good, 5 ≤ t.val → 5 ≤ (σ t).val := by
      intro t ht
      fin_cases t <;> (try norm_num at ht) <;> decide
    exact (native_two_five_guarded_charge_reindex (a := 6) (b := 8) σ
      (by decide) (by decide) (by decide) (by decide)
      (Or.inl ⟨by decide, by decide⟩) ho (by decide) (by decide)
      native_two_five_guarded_a6) h cOrd dGuard cGuard aPaid

end Pro211HigherCap
