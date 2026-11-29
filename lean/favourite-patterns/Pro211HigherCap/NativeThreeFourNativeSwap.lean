import Pro211HigherCap.NativeThreeFourTransport
import Pro211HigherCap.NativeTwoFiveReindex

namespace Pro211HigherCap
open EFXFourThird EFXThirdMethod.Foundation

theorem native_minimum_four_by_swapping_three {v : Valuation}
    (h : NativeNumeric v)
    (cOrd : ∀ t : Good, 5 ≤ t.val → v 2 2 + v 2 t ≤ v 2 1)
    (gMax : ∀ t : Good, 5 ≤ t.val → v 3 t ≤ v 3 5)
    (scalar : ScalarIsEFX v 3 ({2,5,6} : Finset Good) ({3,4,7,8} : Finset Good))
    (aGuard : ∀ t ∈ ({3,4,7,8} : Finset Good),
      value v 0 (({3,4,7,8} : Finset Good).erase t) ≤ v 0 0)
    (minimum : ∀ t ∈ ({3,4,7,8} : Finset Good), v 2 4 ≤ v 2 t)
    (paid : v 2 1 < value v 2 (({3,4,7,8} : Finset Good).erase 4))
    (three : ∀ {w : Valuation}, NativeNumeric w →
      (∀ t : Good, 5 ≤ t.val → w 2 2 + w 2 t ≤ w 2 1) →
      (∀ t : Good, 5 ≤ t.val → w 3 t ≤ w 3 5) →
      ScalarIsEFX w 3 ({2,5,6} : Finset Good) ({3,4,7,8} : Finset Good) →
      (∀ t ∈ ({3,4,7,8} : Finset Good),
        value w 0 (({3,4,7,8} : Finset Good).erase t) ≤ w 0 0) →
      (∀ t ∈ ({3,4,7,8} : Finset Good), w 2 3 ≤ w 2 t) →
      w 2 1 < value w 2 (({3,4,7,8} : Finset Good).erase 3) →
      HasCompleteEFX w) :
    HasCompleteEFX v := by
  let e : Equiv.Perm Good := Equiv.swap 3 4
  have outside : ∀ t : Good, 5 ≤ t.val → 5 ≤ (e t).val := by
    intro t ht; fin_cases t <;> first | decide | contradiction
  have h0 : e 0 = 0 := by decide
  have h1 : e 1 = 1 := by decide
  have h2 : e 2 = 2 := by decide
  have h4 : e 4 = 3 := by decide
  have h5 : e 5 = 5 := by decide
  have h3 : e 3 = 4 := by decide
  have pimg : ({2,5,6} : Finset Good).image e = {2,5,6} := by decide
  have qimg : ({3,4,7,8} : Finset Good).image e = {3,4,7,8} := by decide
  apply unpermute_goods_complete_efx e
  apply three (native_two_five_permute h e h0 h1 h2 (Or.inr ⟨h3,h4⟩) outside)
  · intro t ht
    change v 2 (e 2) + v 2 (e t) ≤ v 2 (e 1)
    rw [h1,h2]
    exact cOrd (e t) (outside t ht)
  · intro t ht
    change v 3 (e t) ≤ v 3 (e 5)
    rw [h5]
    exact gMax (e t) (outside t ht)
  · apply scalar_is_efx_image_transport e
    simpa only [pimg,qimg] using scalar
  · intro t ht
    have mem : e t ∈ ({3,4,7,8} : Finset Good) := qimg ▸ Finset.mem_image_of_mem e ht
    change value (fun (j : Agent) (g : Good) => v j (e g)) 0
      (({3,4,7,8} : Finset Good).erase t) ≤ v 0 (e 0)
    rw [← native_value_image v 0 e, native_image_erase, qimg, h0]
    exact aGuard (e t) mem
  · intro t ht
    have mem : e t ∈ ({3,4,7,8} : Finset Good) := qimg ▸ Finset.mem_image_of_mem e ht
    change v 2 (e 3) ≤ v 2 (e t)
    rw [h3]
    exact minimum (e t) mem
  · change v 2 (e 1) < value (fun (j : Agent) (g : Good) => v j (e g)) 2
      (({3,4,7,8} : Finset Good).erase 3)
    rw [← native_value_image v 2 e, native_image_erase, qimg, h1, h3]
    exact paid

end Pro211HigherCap
