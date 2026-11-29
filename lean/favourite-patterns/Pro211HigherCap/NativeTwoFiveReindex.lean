import Pro211HigherCap.NativeNumeric

/-! Physical symmetry for the native 2/5 stock. The two reserves and the
three original favored goods are never moved. The native pair may be
exchanged, and the three interchangeable outside labels may be exchanged.
Every actual physical deletion, including a zero-price deletion, is
transported by the existing bijection lemma. -/

namespace Pro211HigherCap
open EFXFourThird EFXThirdMethod.Foundation

theorem native_two_five_value_erase_transport
    (v : Valuation) (i : Agent) (σ : Equiv.Perm Good)
    (F : Finset Good) (t : Good) :
    value (fun j g => v j (σ g)) i (F.erase t) =
      value v i ((F.image σ).erase (σ t)) := by
  classical
  have hImage : (F.erase t).image σ = (F.image σ).erase (σ t) := by
    ext g
    constructor
    · intro hg
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hg
      exact Finset.mem_erase.mpr
        ⟨fun h => (Finset.mem_erase.mp hj).1 (σ.injective h),
         Finset.mem_image.mpr ⟨j,Finset.mem_of_mem_erase hj,rfl⟩⟩
    · intro hg
      obtain ⟨hne,hg⟩ := Finset.mem_erase.mp hg
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hg
      exact Finset.mem_image.mpr
        ⟨j,Finset.mem_erase.mpr ⟨fun h => hne (congrArg σ h),hj⟩,rfl⟩
  rw [← hImage]
  unfold value
  rw [Finset.sum_image]
  intro a ha b hb hab
  exact σ.injective hab

theorem native_two_five_permute
    {v : Valuation} (h : NativeNumeric v) (σ : Equiv.Perm Good)
    (fix0 : σ 0 = 0) (fix1 : σ 1 = 1) (fix2 : σ 2 = 2)
    (pairs : (σ 3 = 3 ∧ σ 4 = 4) ∨ (σ 3 = 4 ∧ σ 4 = 3))
    (hOutside : ∀ t : Good, 5 ≤ t.val → 5 ≤ (σ t).val) :
    NativeNumeric (fun i g => v i (σ g)) := by
  have hpure (t : Good) (ht : 3 ≤ t.val) : 3 ≤ (σ t).val := by
    by_contra! hbad
    have fixed : ∀ g : Good, g.val < 3 → σ g = g := by
      intro g hg
      fin_cases g
      · exact fix0
      · exact fix1
      · exact fix2
      all_goals norm_num at hg
    have hh : σ (σ t) = σ t := fixed (σ t) hbad
    have hh' : σ t = t := σ.injective hh
    rw [hh'] at hbad
    omega
  have hdSum : v 3 (σ 3) + v 3 (σ 4) = v 3 3 + v 3 4 := by
    rcases pairs with ⟨h3,h4⟩ | ⟨h3,h4⟩
    · rw [h3,h4]
    · rw [h3,h4,add_comm]
  constructor
  · exact fun i t => h.nonnegative i (σ t)
  · intro i t
    have keep : σ (threeAnchors 0 1 2 i) = threeAnchors 0 1 2 i := by
      fin_cases i <;> simp [threeAnchors,fix0,fix1,fix2]
    simpa only [keep] using h.favorites i (σ t)
  · simpa only [fix1,fix2] using h.a_order
  · simpa only [fix1,fix2] using h.b_order
  · intro t ht
    simpa only [fix1] using h.b_pure (σ t) (hpure t ht)
  · intro i hi a b ha hb hab
    simpa only [fix0] using h.shared_pure i hi (σ a) (σ b) (hpure a ha) (hpure b hb)
      (fun he => hab (σ.injective he))
  · intro a b ha hb hab
    simpa only [fix1] using h.c_pure (σ a) (σ b) (hpure a ha) (hpure b hb)
      (fun he => hab (σ.injective he))
  · intro a b ha hb hab
    change v 3 (σ a) + v 3 (σ b) ≤ v 3 (σ 3) + v 3 (σ 4)
    rw [hdSum]
    exact h.d_top (σ a) (σ b) (hpure a ha) (hpure b hb)
      (fun he => hab (σ.injective he))
  · intro t ht
    have hed := h.d_native (σ t) (hOutside t ht)
    rcases pairs with ⟨h3,h4⟩ | ⟨h3,h4⟩
    · simpa only [h3,h4] using hed
    · simpa only [h3,h4] using And.intro hed.2 hed.1
  · change v 3 (σ 2) < v 3 (σ 3) + v 3 (σ 4)
    simpa only [fix2,hdSum] using h.d_paid
  · intro i hi t ht
    simpa only [fix0,fix2] using h.shared_outside i hi (σ t) (hOutside t ht)

abbrev NativeTwoFiveMinimumTarget (a : Good) : Prop :=
  ∀ {v : Valuation}, NativeNumeric v →
    (∀ t : Good, 5 ≤ t.val → v 2 2 + v 2 t ≤ v 2 1) →
    (∀ t : Good, 5 ≤ t.val → v 3 t ≤ v 3 5) →
    (∀ t ∈ ({3,4,6,7,8} : Finset Good),
      value v 3 (({3,4,6,7,8} : Finset Good).erase t) ≤ v 3 2 + v 3 5) →
    (∀ r ∈ ({3,4,6,7,8} : Finset Good), v 2 a ≤ v 2 r) →
    (v 2 1 < value v 2 (({3,4,6,7,8} : Finset Good).erase a)) →
    HasCompleteEFX v

theorem native_two_five_reindex
    {a b : Good} (σ : Equiv.Perm Good)
    (fix0 : σ 0 = 0) (fix1 : σ 1 = 1) (fix2 : σ 2 = 2) (fix5 : σ 5 = 5)
    (pairs : (σ 3 = 3 ∧ σ 4 = 4) ∨ (σ 3 = 4 ∧ σ 4 = 3))
    (hOutside : ∀ t : Good, 5 ≤ t.val → 5 ≤ (σ t).val)
    (hF : ({3,4,6,7,8} : Finset Good).image σ = {3,4,6,7,8})
    (hσ : σ a = b)
    (old : NativeTwoFiveMinimumTarget a) : NativeTwoFiveMinimumTarget b := by
  intro v h cOrd gMax dGuard minChoice cPaid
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
  have wMax (t : Good) (ht : 5 ≤ t.val) : w 3 t ≤ w 3 5 := by
    change v 3 (σ t) ≤ v 3 (σ 5)
    rw [fix5]
    exact gMax (σ t) (hOutside t ht)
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
  have wMin (t : Good) (ht : t ∈ F) : w 2 a ≤ w 2 t := by
    change v 2 (σ a) ≤ v 2 (σ t)
    rw [hσ]
    exact minChoice (σ t) (fmem t ht)
  have wPaid : w 2 1 < value w 2 (F.erase a) := by
    rw [wHead]
    change v 2 (σ 1) < value v 2 (F.erase (σ a))
    rw [fix1,hσ]
    exact cPaid
  exact unpermute_goods_complete_efx σ (old wNum wOrd wMax wGuard wMin wPaid)

end Pro211HigherCap
