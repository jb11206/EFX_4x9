import Pro211HigherCap.Basic
import Pro211HigherCap.Dependencies
import Pro211HigherCap.StableSwap

/-!
# Common maximum, funded mark, and no distinct hinge

This closes the common-funded-no-hinge branch of the pinned higher-cap
route. Choose the first D-maximum in the three-label physical remainder.
It is individually funded whenever any remainder label is funded. The
absence of a distinct funded/guarding pair then forces both other physical
labels to be C-cheap.

This single choice covers both manuscript subcases: no C guard exists,
or the only possible guard and funded label coincide. It uses the fixed
physical Fin order through exists_firstMax. No lower-cap work is included.
                                                          
-/

namespace Pro211HigherCap

open EFXFourThird EFXThirdMethod.Foundation

/-- The common-maxima funded branch with no distinct two-scalar hinge.
The no-Hall and C-maximality inputs retain the exact router interface;
the stable swap itself only needs the displayed D and cheap-pad budgets. -/
theorem common_funded_no_hinge_complete
    {v : Valuation} {x y z p q a : Good}
    (h : HigherCapNative v x y z p q)
    (_noHall : NoShiftedHall v x y z)
    (ha : a ∈ higherOutside x y z p q)
    (_aMaxC : ∀ t ∈ higherOutside x y z p q, v 2 t ≤ v 2 a)
    (aMaxD : ∀ t ∈ higherOutside x y z p q, v 3 t ≤ v 3 a)
    (weak : higherDelta v z p q < v 3 a)
    (small : higherGamma v y z < v 2 a)
    (funded : ∃ d ∈ (higherOutside x y z p q).erase a,
      v 3 a ≤ higherDelta v z p q + v 3 d)
    (noHinge : ¬ DistinctFundedGuard v y z p q a (higherOutside x y z p q)) :
    HasCompleteEFX v := by
  classical
  let S := higherOutside x y z p q
  let R := S.erase a
  have sc : S.card = 4 := h.outside_card
  have rc : R.card = 3 := by
    dsimp [R]
    rw [Finset.card_erase_of_mem ha,sc]
  have rn : R.Nonempty := Finset.card_pos.mp (by rw [rc]; decide)
  obtain ⟨g,greatest⟩ := exists_firstMax v 3 R rn
  have hgR : g ∈ S.erase a := greatest.mem
  have hgS : g ∈ S := Finset.mem_of_mem_erase hgR
  have hag : a ≠ g := (Finset.mem_erase.mp hgR).1.symm
  have fundedG : v 3 a ≤ higherDelta v z p q + v 3 g := by
    obtain ⟨d,hd,paid⟩ := funded
    have dg := greatest.greatest d hd
    linarith
  let K : Finset Good := {a,g}
  let N := S \ K
  have kSub : K ⊆ S :=
    Finset.insert_subset_iff.mpr ⟨ha,Finset.singleton_subset_iff.mpr hgS⟩
  have kc : K.card = 2 := by
    simp [K,Finset.card_insert_of_notMem,hag]
  have nc : N.card = 2 := by
    dsimp [N]
    rw [Finset.card_sdiff_of_subset kSub,sc,kc]
  obtain ⟨u,w,huw,hN⟩ := Finset.card_eq_two.mp nc
  have stock : ScalarStock S ({a,g} : Finset Good) ({u,w} : Finset Good) := by
    refine ⟨?_,?_⟩
    · apply Finset.disjoint_left.mpr
      intro t ht hu
      have htN : t ∈ N := by rw [hN]; exact hu
      exact (Finset.mem_sdiff.mp htN).2 ht
    · rw [← hN]
      ext t
      constructor
      · intro ht
        rcases Finset.mem_union.mp ht with ht | ht
        · exact kSub ht
        · exact (Finset.mem_sdiff.mp ht).1
      · intro ht
        by_cases hk : t ∈ K
        · exact Finset.mem_union.mpr (Or.inl hk)
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨ht,hk⟩))
  have cheap (t : Good) (ht : t ∈ N) :
      v 2 t < v 2 a - higherGamma v y z := by
    obtain ⟨htS,htK⟩ := Finset.mem_sdiff.mp ht
    have hta : t ≠ a := by
      intro same
      exact htK (by simp [K,same])
    have htg : t ≠ g := by
      intro same
      exact htK (by simp [K,same])
    have htR : t ∈ S.erase a := Finset.mem_erase.mpr ⟨hta,htS⟩
    by_contra! guard
    exact noHinge ⟨g,t,hgR,htR,htg.symm,fundedG,guard⟩
  have huN : u ∈ N := by rw [hN]; simp
  have hwN : w ∈ N := by rw [hN]; simp
  exact stable_common_two_cheap_complete h stock hag huw small aMaxD weak.le
    fundedG (cheap u huN).le (cheap w hwN).le

end Pro211HigherCap
