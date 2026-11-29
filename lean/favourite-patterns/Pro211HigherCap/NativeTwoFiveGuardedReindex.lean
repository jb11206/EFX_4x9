import Pro211HigherCap.NativeTwoFiveReindex

namespace Pro211HigherCap
open EFXFourThird EFXThirdMethod.Foundation

abbrev NativeTwoFiveGuardedAChargeTarget (a : Good) : Prop :=
  ∀ {v : Valuation}, NativeNumeric v →
    (∀ t : Good, 5 ≤ t.val → v 2 2 + v 2 t ≤ v 2 1) →
    (∀ t ∈ ({3,4,6,7,8} : Finset Good),
      value v 3 (({3,4,6,7,8} : Finset Good).erase t) ≤ v 3 2 + v 3 5) →
    (∀ t ∈ ({3,4,6,7,8} : Finset Good),
      value v 2 (({3,4,6,7,8} : Finset Good).erase t) ≤ v 2 1) →
    (v 0 0 < value v 0 (({3,4,6,7,8} : Finset Good).erase a)) →
    HasCompleteEFX v

theorem native_two_five_guarded_charge_reindex
    {a b : Good} (σ : Equiv.Perm Good)
    (fix0 : σ 0 = 0) (fix1 : σ 1 = 1) (fix2 : σ 2 = 2) (fix5 : σ 5 = 5)
    (pairs : (σ 3 = 3 ∧ σ 4 = 4) ∨ (σ 3 = 4 ∧ σ 4 = 3))
    (hOutside : ∀ t : Good, 5 ≤ t.val → 5 ≤ (σ t).val)
    (hF : ({3,4,6,7,8} : Finset Good).image σ = {3,4,6,7,8})
    (hσ : σ a = b)
    (old : NativeTwoFiveGuardedAChargeTarget a) : NativeTwoFiveGuardedAChargeTarget b := by
  intro v h cOrd dGuard cGuard aPaid
  let w : Valuation := fun i g => v i (σ g)
  let F : Finset Good := {3,4,6,7,8}
  have fmem (t : Good) (ht : t ∈ F) : σ t ∈ F := by
    have h' : σ t ∈ F.image σ := Finset.mem_image.mpr ⟨t,ht,rfl⟩
    rw [show F.image σ = F from hF] at h'
    exact h'
  have wNum : NativeNumeric w := native_two_five_permute h σ fix0 fix1 fix2 pairs hOutside
  have wOrd (t : Good) (ht : 5 ≤ t.val) : w 2 2 + w 2 t ≤ w 2 1 := by
    change v 2 (σ 2) + v 2 (σ t) ≤ v 2 (σ 1)
    rw [fix2,fix1]
    exact cOrd (σ t) (hOutside t ht)
  have wHead (i : Agent) (t : Good) : value w i (F.erase t) =
      value v i (F.erase (σ t)) := by
    rw [show w = (fun j g => v j (σ g)) from rfl,
      native_two_five_value_erase_transport v i σ F t, show F.image σ = F from hF]
  have wGuard (t : Good) (ht : t ∈ F) :
      value w 3 (F.erase t) ≤ w 3 2 + w 3 5 := by
    rw [wHead]
    change value v 3 (F.erase (σ t)) ≤ v 3 (σ 2) + v 3 (σ 5)
    rw [fix2,fix5]
    exact dGuard (σ t) (fmem t ht)
  have wCG (t : Good) (ht : t ∈ F) : value w 2 (F.erase t) ≤ w 2 1 := by
    rw [wHead]
    change value v 2 (F.erase (σ t)) ≤ v 2 (σ 1)
    rw [fix1]
    exact cGuard (σ t) (fmem t ht)
  have wPaid : w 0 0 < value w 0 (F.erase a) := by
    rw [wHead]
    change v 0 (σ 0) < value v 0 (F.erase (σ a))
    rw [fix0,hσ]
    exact aPaid
  exact unpermute_goods_complete_efx σ (old wNum wOrd wGuard wCG wPaid)

end Pro211HigherCap
