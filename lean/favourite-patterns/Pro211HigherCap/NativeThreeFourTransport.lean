import Pro211HigherCap.OnePadUpperTools

/-! Transport physical price comparisons without choosing an order at a tie. -/
namespace Pro211HigherCap
open EFXFourThird EFXThirdMethod.Foundation

theorem native_image_erase (e : Equiv.Perm Good) (U : Finset Good) (a : Good) :
    (U.erase a).image e = (U.image e).erase (e a) := by
  classical
  ext b
  constructor
  · intro hb
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_erase.mpr
      ⟨fun eq => (Finset.mem_erase.mp hc).1 (e.injective eq),
        Finset.mem_image_of_mem _ (Finset.mem_of_mem_erase hc)⟩
  · intro hb
    obtain ⟨hne,hb⟩ := Finset.mem_erase.mp hb
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr
      ⟨fun eq => hne (congrArg e eq),hc⟩)

theorem scalar_is_efx_image_transport {v : Valuation} {i : Agent} {S T : Finset Good}
    (e : Equiv.Perm Good) (h : ScalarIsEFX v i (S.image e) (T.image e)) :
    ScalarIsEFX (fun (j : Agent) (g : Good) => v j (e g)) i S T := by
  constructor
  · intro a ha
    rw [← native_value_image v i e, ← native_value_image v i e,
      native_image_erase e S a]
    exact h.1 (e a) (Finset.mem_image_of_mem e ha)
  · intro b hb
    rw [← native_value_image v i e, ← native_value_image v i e,
      native_image_erase e T b]
    exact h.2 (e b) (Finset.mem_image_of_mem e hb)

theorem native_minimum_eight_by_swapping_seven {v : Valuation}
    (h : NativeNumeric v)
    (cOrd : ∀ t : Good, 5 ≤ t.val → v 2 2 + v 2 t ≤ v 2 1)
    (gMax : ∀ t : Good, 5 ≤ t.val → v 3 t ≤ v 3 5)
    (scalar : ScalarIsEFX v 3 ({2,5,6} : Finset Good) ({3,4,7,8} : Finset Good))
    (aGuard : ∀ t ∈ ({3,4,7,8} : Finset Good),
      value v 0 (({3,4,7,8} : Finset Good).erase t) ≤ v 0 0)
    (minimum : ∀ t ∈ ({3,4,7,8} : Finset Good), v 2 8 ≤ v 2 t)
    (paid : v 2 1 < value v 2 (({3,4,7,8} : Finset Good).erase 8))
    (seven : ∀ {w : Valuation}, NativeNumeric w →
      (∀ t : Good, 5 ≤ t.val → w 2 2 + w 2 t ≤ w 2 1) →
      (∀ t : Good, 5 ≤ t.val → w 3 t ≤ w 3 5) →
      ScalarIsEFX w 3 ({2,5,6} : Finset Good) ({3,4,7,8} : Finset Good) →
      (∀ t ∈ ({3,4,7,8} : Finset Good),
        value w 0 (({3,4,7,8} : Finset Good).erase t) ≤ w 0 0) →
      (∀ t ∈ ({3,4,7,8} : Finset Good), w 2 7 ≤ w 2 t) →
      w 2 1 < value w 2 (({3,4,7,8} : Finset Good).erase 7) →
      HasCompleteEFX w) :
    HasCompleteEFX v := by
  let e : Equiv.Perm Good := Equiv.swap 7 8
  have fixed : ∀ t : Good, t.val < 5 → e t = t := by
    intro t ht; fin_cases t <;> first | decide | contradiction
  have h5 : e 5 = 5 := by decide
  have h7 : e 7 = 8 := by decide
  have h0 := fixed 0 (by decide)
  have h1 := fixed 1 (by decide)
  have pimg : ({2,5,6} : Finset Good).image e = {2,5,6} := by decide
  have qimg : ({3,4,7,8} : Finset Good).image e = {3,4,7,8} := by decide
  apply unpermute_goods_complete_efx e
  apply seven (h.permute e fixed) (native_ordinary_permute cOrd e fixed)
  · intro t ht
    change v 3 (e t) ≤ v 3 (e 5)
    rw [h5]
    exact gMax (e t) (native_index_ge e fixed (by decide) t ht)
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
    change v 2 (e 7) ≤ v 2 (e t)
    rw [h7]
    exact minimum (e t) mem
  · change v 2 (e 1) < value (fun (j : Agent) (g : Good) => v j (e g)) 2
      (({3,4,7,8} : Finset Good).erase 7)
    rw [← native_value_image v 2 e, native_image_erase, qimg, h1, h7]
    exact paid

end Pro211HigherCap
