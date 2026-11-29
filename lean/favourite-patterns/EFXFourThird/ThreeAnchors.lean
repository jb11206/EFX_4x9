import EFXFourThird.RoleNormal

/-! Front-end physical normalization and no-seed price restrictions from
three-anchors-all-2plus1plus1-complete.md at the pinned route commit. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

abbrev threeAnchors (x y z : Good) : Agent → Good := ![x,x,y,z]

def threeTails (x y z : Good) : Finset Good :=
  (Finset.univ : Finset Good) \ {x,y,z}

theorem threeTails_card
    (x y z : Good) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (threeTails x y z).card = 6 := by
  unfold threeTails
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp [Finset.card_insert_of_notMem, hxy, hxz, hyz]

private theorem image_threeAnchors (x y z : Good) :
    ((Finset.univ : Finset Agent).image (threeAnchors x y z)) = {x,y,z} := by
  ext a
  constructor
  · intro h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    fin_cases i <;> simp [threeAnchors]
  · intro ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp [threeAnchors]⟩
    · exact Finset.mem_image.mpr ⟨2, Finset.mem_univ _, by simp [threeAnchors]⟩
    · exact Finset.mem_image.mpr ⟨3, Finset.mem_univ _, by simp [threeAnchors]⟩

private theorem remove_one_shared_injective
    {x y z : Good} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {i : Agent} (hi : i = 0 ∨ i = 1) :
    ∀ j k, j ≠ i → k ≠ i →
      threeAnchors x y z j = threeAnchors x y z k → j = k := by
  intro j k hj hk he
  rcases hi with rfl | rfl <;>
    fin_cases j <;> fin_cases k <;> simp_all [threeAnchors,hxy.symm,hxz.symm,hyz.symm]

/-- If no legitimate paid-pair seed exists, a pure physical pair at either
shared observer is strictly cheaper than the shared favorite. -/
theorem three_anchors_shared_pure_pair_caps
    {v : Valuation} (hn : Nonnegative v)
    (x y z : Good) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hno : ¬ ∃ P g, PairSeed v (threeAnchors x y z) P g) :
    ∀ (i : Agent), i = 0 ∨ i = 1 → ∀ T : Finset Good,
      T ⊆ threeTails x y z → T.card = 2 → value v i T < v i x := by
  intro i hi T hsub hcard
  by_contra! hpay
  apply hno
  have hiX : threeAnchors x y z i = x := by rcases hi with rfl | rfl <;> simp [threeAnchors]
  apply seed_of_one_paid_pure_pair hn i T hcard (by simpa [hiX] using hpay) _ _
    (remove_one_shared_injective hxy hxz hyz hi)
  · intro j hj
    have hb : threeAnchors x y z j ∈ ({x,y,z} : Finset Good) := by
      rw [← image_threeAnchors]
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
    exact (Finset.mem_sdiff.mp (hsub hj)).2 hb
  · unfold imageCard
    rw [image_threeAnchors]
    simp [Finset.card_insert_of_notMem,hxy,hxz,hyz]

/-- Complete routing up to the remaining no-seed analytical argument.
No checked claim is made about the callback itself. -/
theorem three_favorite_router_from_no_seed
    (v : Valuation) (p : Agent → Good) (hn : Nonnegative v)
    (hp : ∀ i, Favorite v i (p i)) (hc : imageCard p = 3)
    (remaining : ∀ w : Valuation, Nonnegative w → ∀ x y z : Good,
      x ≠ y → x ≠ z → y ≠ z → (∀ i, Favorite w i (threeAnchors x y z i)) →
      (∀ i : Agent, i = 0 ∨ i = 1 → ∀ T : Finset Good,
        T ⊆ threeTails x y z → T.card = 2 → value w i T < w i x) →
      HasCompleteEFX w) : HasCompleteEFX v := by
  classical
  obtain ⟨e,x,y,z,hxy,hxz,hyz,hpeq⟩ := normalize_three_favorites p hc
  let w : Valuation := fun i g => v (e i) g
  have hnn : Nonnegative w := fun i g => hn (e i) g
  have hff (i : Agent) : Favorite w i (threeAnchors x y z i) := by
    change Favorite w i ((![x,x,y,z] : Agent → Good) i)
    rw [← congrFun hpeq i]
    exact hp (e i)
  apply unpermute_rows_complete_efx e
  change HasCompleteEFX w
  by_cases hs : ∃ P g, PairSeed w (threeAnchors x y z) P g
  · obtain ⟨_,_,hseed⟩ := hs
    exact complete_four_paid_pairs hnn hff hseed
  · exact remaining w hnn x y z hxy hxz hyz hff
      (three_anchors_shared_pure_pair_caps hnn x y z hxy hxz hyz hs)

end EFXFourThird
