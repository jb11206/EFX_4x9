import Pro211HigherCap.NativeTwoFiveReindex

namespace Pro211HigherCap
open EFXFourThird EFXThirdMethod.Foundation

/-- The original min-six continuation has two physical C-veto orbits:
the two native pair atoms, or the two remaining outside atoms. -/
abbrev NativeTwoFiveOmitSixVetoTarget (a : Good) : Prop :=
  ∀ {v : Valuation}, NativeNumeric v →
    (∀ t : Good, 5 ≤ t.val → v 2 2 + v 2 t ≤ v 2 1) →
    (∀ t : Good, 5 ≤ t.val → v 3 t ≤ v 3 5) →
    (∀ t ∈ ({3,4,6,7,8} : Finset Good),
      value v 3 (({3,4,6,7,8} : Finset Good).erase t) ≤ v 3 2 + v 3 5) →
    (∀ r ∈ ({3,4,6,7,8} : Finset Good), v 2 6 ≤ v 2 r) →
    (v 2 1 < value v 2 (({3,4,6,7,8} : Finset Good).erase 6)) →
    (∀ t ∈ ({3,4,7,8} : Finset Good),
      value v 0 (({3,4,7,8} : Finset Good).erase t) ≤ v 0 0) →
    (v 1 1 + v 1 6 < v 1 2 + v 1 5) →
    (∀ t ∈ ({3,4,7,8} : Finset Good),
      value v 1 (({3,4,7,8} : Finset Good).erase t) < v 1 2 + v 1 5) →
    (v 2 1 + v 2 6 < value v 2 (({3,4,7,8} : Finset Good).erase a)) →
    HasCompleteEFX v

theorem native_two_five_omit_six_veto_transport
    {a b : Good} (σ : Equiv.Perm Good)
    (fix0 : σ 0 = 0) (fix1 : σ 1 = 1) (fix2 : σ 2 = 2)
    (fix5 : σ 5 = 5) (fix6 : σ 6 = 6)
    (pairs : (σ 3 = 3 ∧ σ 4 = 4) ∨ (σ 3 = 4 ∧ σ 4 = 3))
    (hOutside : ∀ t : Good, 5 ≤ t.val → 5 ≤ (σ t).val)
    (hW : ({3,4,6,7,8} : Finset Good).image σ = {3,4,6,7,8})
    (hF : ({3,4,7,8} : Finset Good).image σ = {3,4,7,8})
    (hσ : σ a = b)
    (old : NativeTwoFiveOmitSixVetoTarget a) :
    NativeTwoFiveOmitSixVetoTarget b := by
  intro v h cOrd gMax dGuard minChoice cPaid aF bBase bAll expense
  let w : Valuation := fun i g => v i (σ g)
  let W : Finset Good := {3,4,6,7,8}
  let F : Finset Good := {3,4,7,8}
  have memT (S : Finset Good) (hS : S.image σ = S) (t : Good) (ht : t ∈ S) :
      σ t ∈ S := by
    rw [← hS]
    exact Finset.mem_image.mpr ⟨t,ht,rfl⟩
  have headT (i : Agent) (S : Finset Good) (hS : S.image σ = S) (t : Good) :
      value w i (S.erase t) = value v i (S.erase (σ t)) := by
    rw [show w = (fun j g => v j (σ g)) from rfl,
      native_two_five_value_erase_transport v i σ S t, hS]
  have wNum : NativeNumeric w := native_two_five_permute h σ fix0 fix1 fix2 pairs hOutside
  have wOrd (t : Good) (ht : 5 ≤ t.val) : w 2 2 + w 2 t ≤ w 2 1 := by
    change v 2 (σ 2) + v 2 (σ t) ≤ v 2 (σ 1)
    rw [fix2,fix1]
    exact cOrd (σ t) (hOutside t ht)
  have wMax (t : Good) (ht : 5 ≤ t.val) : w 3 t ≤ w 3 5 := by
    change v 3 (σ t) ≤ v 3 (σ 5)
    rw [fix5]
    exact gMax (σ t) (hOutside t ht)
  have wGuard (t : Good) (ht : t ∈ W) :
      value w 3 (W.erase t) ≤ w 3 2 + w 3 5 := by
    rw [headT 3 W hW]
    change value v 3 (W.erase (σ t)) ≤ v 3 (σ 2) + v 3 (σ 5)
    rw [fix2,fix5]
    exact dGuard (σ t) (memT W hW t ht)
  have wMin (t : Good) (ht : t ∈ W) : w 2 6 ≤ w 2 t := by
    change v 2 (σ 6) ≤ v 2 (σ t)
    rw [fix6]
    exact minChoice (σ t) (memT W hW t ht)
  have wPaid : w 2 1 < value w 2 (W.erase 6) := by
    rw [headT 2 W hW]
    change v 2 (σ 1) < value v 2 (W.erase (σ 6))
    rwa [fix1,fix6]
  have wA (t : Good) (ht : t ∈ F) : value w 0 (F.erase t) ≤ w 0 0 := by
    rw [headT 0 F hF]
    change value v 0 (F.erase (σ t)) ≤ v 0 (σ 0)
    rw [fix0]
    exact aF (σ t) (memT F hF t ht)
  have wBase : w 1 1 + w 1 6 < w 1 2 + w 1 5 := by
    change v 1 (σ 1) + v 1 (σ 6) < v 1 (σ 2) + v 1 (σ 5)
    rwa [fix1,fix6,fix2,fix5]
  have wAll (t : Good) (ht : t ∈ F) : value w 1 (F.erase t) < w 1 2 + w 1 5 := by
    rw [headT 1 F hF]
    change value v 1 (F.erase (σ t)) < v 1 (σ 2) + v 1 (σ 5)
    rw [fix2,fix5]
    exact bAll (σ t) (memT F hF t ht)
  have wEx : w 2 1 + w 2 6 < value w 2 (F.erase a) := by
    rw [headT 2 F hF]
    change v 2 (σ 1) + v 2 (σ 6) < value v 2 (F.erase (σ a))
    rwa [fix1,fix6,hσ]
  exact unpermute_goods_complete_efx σ (old wNum wOrd wMax wGuard wMin
    wPaid wA wBase wAll wEx)

end Pro211HigherCap
