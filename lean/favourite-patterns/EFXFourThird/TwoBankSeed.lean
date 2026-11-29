import EFXFourThird.ThreeAnchors

/-! Two paid banks and two physical padded anchors, the common entrance of
the pinned shifted-pad and opposite-clan proof branches. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem seed_of_two_paid_banks
    {v : Valuation} {p : Agent → Good}
    (hn : Nonnegative v) {a b c d : Agent}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (T U : Finset Good) (hT : T.card = 2) (hU : U.card = 2)
    (hTU : Disjoint T U)
    (ha : v a (p a) ≤ value v a T) (hb : v b (p b) ≤ value v b U)
    (hpc : p c ∉ T ∪ U) (hpd : p d ∉ T ∪ U) (hpdiff : p c ≠ p d) :
    ∃ P g, PairSeed v p P g := by
  classical
  let S := (T ∪ U) ∪ ({p c,p d} : Finset Good)
  let R := (Finset.univ : Finset Good) \ S
  have hS : S.card ≤ 6 := by
    have ht := Finset.card_union_le T U
    have ht' := Finset.card_union_le (T ∪ U) ({p c,p d} : Finset Good)
    have hs := Finset.card_le_two (a := p c) (b := p d)
    change S.card ≤ _ at ht'
    omega
  have hR : 1 < R.card := by
    unfold R
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨e, he, f, hf, hef⟩ := Finset.one_lt_card.mp hR
  have heS := (Finset.mem_sdiff.mp he).2
  have hfS := (Finset.mem_sdiff.mp hf).2
  have heOld : e ∉ T ∪ U := fun h => heS (Finset.mem_union_left _ h)
  have hfOld : f ∉ T ∪ U := fun h => hfS (Finset.mem_union_left _ h)
  have heC : p c ≠ e := by intro hh; exact heS (by simp [S, ← hh])
  have heD : p d ≠ e := by intro hh; exact heS (by simp [S, ← hh])
  have hfC : p c ≠ f := by intro hh; exact hfS (by simp [S, ← hh])
  have hfD : p d ≠ f := by intro hh; exact hfS (by simp [S, ← hh])
  let C : Finset Good := {p c,e}
  let D : Finset Good := {p d,f}
  have hC : C.card = 2 := by simp [C, Finset.card_insert_of_notMem, heC]
  have hD : D.card = 2 := by simp [D, Finset.card_insert_of_notMem, hfD]
  have disC : Disjoint (T ∪ U) C := by
    apply Finset.disjoint_left.mpr
    intro g hg hg'
    change g ∈ ({p c,e} : Finset Good) at hg'
    rcases Finset.mem_insert.mp hg' with hh | hh
    · exact hpc (hh ▸ hg)
    · exact heOld ((Finset.mem_singleton.mp hh) ▸ hg)
  have disD : Disjoint (T ∪ U) D := by
    apply Finset.disjoint_left.mpr
    intro g hg hg'
    change g ∈ ({p d,f} : Finset Good) at hg'
    rcases Finset.mem_insert.mp hg' with hh | hh
    · exact hpd (hh ▸ hg)
    · exact hfOld ((Finset.mem_singleton.mp hh) ▸ hg)
  have disCD : Disjoint C D := by
    apply Finset.disjoint_left.mpr
    intro g hg hg'
    simp [C, D] at hg hg'
    rcases hg with hh | hh <;> rcases hg' with hh' | hh'
    · exact hpdiff (hh.symm.trans hh')
    · exact hfC (hh.symm.trans hh')
    · exact heD (hh'.symm.trans hh)
    · exact hef (hh.symm.trans hh')
  have dTC : Disjoint T C := disC.mono_left (Finset.subset_union_left)
  have dUC : Disjoint U C := disC.mono_left (Finset.subset_union_right)
  have dTD : Disjoint T D := disD.mono_left (Finset.subset_union_left)
  have dUD : Disjoint U D := disD.mono_left (Finset.subset_union_right)
  let P : Agent → Finset Good := fun i => if i = a then T else if i = b then U
    else if i = c then C else D
  have PA : P a = T := by simp [P]
  have PB : P b = U := by simp [P, hab.symm]
  have PC : P c = C := by simp [P, hac.symm, hbc.symm]
  have PD : P d = D := by simp [P, had.symm, hbd.symm, hcd.symm]
  have cov := four_rows_cover a b c d hab hac had hbc hbd hcd
  refine ⟨P, ?_⟩
  apply PairSeed.of_disjoint_pairs (P := P)
  · intro i
    rcases cov i with hh | hh | hh | hh <;> subst i <;>
      simp [PA, PB, PC, PD, hT, hU, hC, hD]
  · intro i j hij
    rcases cov i with hh | hh | hh | hh <;> subst i <;>
      rcases cov j with heq | heq | heq | heq <;> subst j
    all_goals
      first
        | contradiction
        | simpa only [PA, PB, PC, PD] using hTU
        | simpa only [PA, PB, PC, PD] using hTU.symm
        | simpa only [PA, PB, PC, PD] using dTC
        | simpa only [PA, PB, PC, PD] using dTC.symm
        | simpa only [PA, PB, PC, PD] using dTD
        | simpa only [PA, PB, PC, PD] using dTD.symm
        | simpa only [PA, PB, PC, PD] using dUC
        | simpa only [PA, PB, PC, PD] using dUC.symm
        | simpa only [PA, PB, PC, PD] using dUD
        | simpa only [PA, PB, PC, PD] using dUD.symm
        | simpa only [PA, PB, PC, PD] using disCD
        | simpa only [PA, PB, PC, PD] using disCD.symm
  · intro i
    rcases cov i with hh | hh | hh | hh <;> subst i
    · rwa [PA]
    · rwa [PB]
    · rw [PC]
      change v c (p c) ≤ value v c ({p c,e} : Finset Good)
      rw [value_insert _ _ _ _ (by simpa only [Finset.mem_singleton] using heC)]
      simp only [value, Finset.sum_singleton]
      exact le_add_of_nonneg_right (hn c e)
    · rw [PD]
      change v d (p d) ≤ value v d ({p d,f} : Finset Good)
      rw [value_insert _ _ _ _ (by simpa only [Finset.mem_singleton] using hfD)]
      simp only [value, Finset.sum_singleton]
      exact le_add_of_nonneg_right (hn d f)

end EFXFourThird
