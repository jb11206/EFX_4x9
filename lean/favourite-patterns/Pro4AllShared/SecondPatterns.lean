import Pro4AllShared.Basic

/-!
# Exhaustive physical second-label cases

UNCHECKED SOURCE. The labels are classified by the checkpoint's existing
five-pattern router; no other EFX existence theorem is used.
-/

namespace Pro4AllShared

open EFXFourThird EFXThirdMethod.Foundation

/-- Dropping one row leaves three distinct chosen physical second labels. -/
def ThreeSecondMatching (p : Agent → Good) : Prop :=
  ∃ r : Agent, ∀ i j, i ≠ r → j ≠ r → p i = p j → i = j

theorem three_second_matching_of_image_card
    {p : Agent → Good} (hc : 3 ≤ imageCard p) : ThreeSecondMatching p := by
  classical
  have hhi : imageCard p ≤ 4 := by
    unfold imageCard
    simpa using Finset.card_image_le
      (s := (Finset.univ : Finset Agent)) (f := p)
  have hcases : imageCard p = 4 ∨ imageCard p = 3 := by omega
  rcases hcases with h4 | h3
  · have hcard : ((Finset.univ : Finset Agent).image p).card =
        (Finset.univ : Finset Agent).card := by
      simpa [imageCard] using h4
    have hinj := Finset.card_image_iff.mp hcard
    exact ⟨0, fun i j _ _ hij =>
      hinj (Finset.mem_univ i) (Finset.mem_univ j) hij⟩
  · obtain ⟨σ, x, y, z, hxy, hxz, hyz, hprofile⟩ :=
      normalize_three_favorites p h3
    have uniq : ∀ a b : Agent, a ≠ 0 → b ≠ 0 →
        (![x,x,y,z] : Agent → Good) a = (![x,x,y,z] : Agent → Good) b →
        a = b := by
      intro a b ha hb hab
      fin_cases a <;> fin_cases b <;>
        simp_all [hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm]
    refine ⟨σ 0, ?_⟩
    intro i j hi hj hij
    have hi0 : σ.symm i ≠ 0 := by
      intro h
      have hh := congrArg σ h
      simp only [Equiv.apply_symm_apply] at hh
      exact hi hh
    have hj0 : σ.symm j ≠ 0 := by
      intro h
      have hh := congrArg σ h
      simp only [Equiv.apply_symm_apply] at hh
      exact hj hh
    have hpi := congrFun hprofile (σ.symm i)
    have hpj := congrFun hprofile (σ.symm j)
    simp only [Equiv.apply_symm_apply] at hpi hpj
    have hab : (![x,x,y,z] : Agent → Good) (σ.symm i) =
        (![x,x,y,z] : Agent → Good) (σ.symm j) :=
      hpi.symm.trans (hij.trans hpj)
    exact σ.symm.injective (uniq _ _ hi0 hj0 hab)

/-- The four second-favourite sectors of the pinned all-shared manuscript.
The first sector includes both three and four distinct second labels. -/
theorem second_label_cases (p : Agent → Good) :
    ThreeSecondMatching p ∨
    (∃ h : Good, ∀ i, p i = h) ∨
    (∃ (σ : Equiv.Perm Agent) (h g : Good), h ≠ g ∧
      (fun i => p (σ i)) = ![h,h,g,g]) ∨
    (∃ (σ : Equiv.Perm Agent) (h g : Good), h ≠ g ∧
      (fun i => p (σ i)) = ![h,h,h,g]) := by
  cases classify p with
  | distinct hc =>
      exact Or.inl (three_second_matching_of_image_card (by omega))
  | pairAndTwo hc =>
      exact Or.inl (three_second_matching_of_image_card (by omega))
  | twoPairs hc ht =>
      exact Or.inr (Or.inr (Or.inl (normalize_two_pairs p hc ht)))
  | tripleAndOne _ ht =>
      exact Or.inr (Or.inr (Or.inr (normalize_triple_fiber p ht)))
  | allShared hc =>
      exact Or.inr (Or.inl (normalize_all_shared p hc))

end Pro4AllShared
