import Pro4AllShared.EightSafeGeometry

/-!
# Two funded pair guards and the four physical goods left over

When C and D hold disjoint native pairs paying every leftover pure pair,
a native three-set at either of the other rows closes. Even without either
such three-set, both those rows' bare common favorite pays every three-set.
These are guard/spend implications, not a claim that a sufficient pair choice
exists in every unresolved safe-two geometry.
-/

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

theorem safe_two_dominant_pairs_three
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {C D U : Finset Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e) (hf : IsLocalFloor v e f)
    (hUC : Disjoint U C) (hUD : Disjoint U D) (hCD : Disjoint C D)
    (hUe : Disjoint U {e}) (hCe : Disjoint C {e}) (hDe : Disjoint D {e})
    (hCc : C.card = 2) (hDc : D.card = 2)
    (hCp : v 2 e ≤ value v 2 C) (hDp : v 3 e ≤ value v 3 D)
    (hCpay : ∀ S ⊆ U, S.card = 2 → value v 2 S ≤ value v 2 C)
    (hDpay : ∀ S ⊆ U, S.card = 2 → value v 3 S ≤ value v 3 D)
    (hNo : ¬ HasCompleteEFX v) :
    ∀ i : Agent, (i = 0 ∨ i = 1) → ∀ S ⊆ U, S.card = 3 → value v i S < v i e := by
  classical
  have pair0 (S : Finset Good) (hS : S ⊆ U) (hc : S.card = 2) :
      value v 0 S ≤ v 0 e := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint
      (Y := (![S,{e},C,D] : Agent → Finset Good)) (r := 1) hn he hf
    · exact safe_four_vector_disjoint (Finset.disjoint_of_subset_left hS hUe)
        (Finset.disjoint_of_subset_left hS hUC) (Finset.disjoint_of_subset_left hS hUD)
        hCe.symm hDe.symm hCD
    · rfl
    · intro i hi
      fin_cases i <;> norm_num at hi <;> simp [hc, hCc, hDc]
    · intro i
      fin_cases i
      · exact hbad.le
      · simp [value]
      · exact hCp
      · exact hDp
  have pair1 (S : Finset Good) (hS : S ⊆ U) (hc : S.card = 2) :
      value v 1 S ≤ v 1 e := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint
      (Y := (![{e},S,C,D] : Agent → Finset Good)) (r := 0) hn he hf
    · exact safe_four_vector_disjoint (Finset.disjoint_of_subset_left hS hUe).symm
        hCe.symm hDe.symm (Finset.disjoint_of_subset_left hS hUC)
        (Finset.disjoint_of_subset_left hS hUD) hCD
    · rfl
    · intro i hi
      fin_cases i <;> norm_num at hi <;> simp [hc, hCc, hDc]
    · intro i
      fin_cases i
      · simp [value]
      · exact hbad.le
      · exact hCp
      · exact hDp
  intro i hi S hS hcard
  have hm (g : Good) : S.erase g ⊆ U :=
    (Finset.erase_subset g S).trans hS
  have hc (g : Good) (hg : g ∈ S) : (S.erase g).card = 2 := by
    rw [Finset.card_erase_of_mem hg, hcard]
  rcases hi with rfl | rfl
  · by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads
      (Y := (![S,{e},C,D] : Agent → Finset Good)) (r := 1) (t := 0) hn he hf
    · exact safe_four_vector_disjoint (Finset.disjoint_of_subset_left hS hUe)
        (Finset.disjoint_of_subset_left hS hUC) (Finset.disjoint_of_subset_left hS hUD)
        hCe.symm hDe.symm hCD
    · rfl
    · decide
    · intro i hi
      fin_cases i <;> norm_num at hi <;> simp [hcard, hCc, hDc]
    · intro i
      fin_cases i
      · exact hbad
      · simp [value]
      · exact hCp
      · exact hDp
    · intro i hi g hg
      fin_cases i
      · exact False.elim (hi rfl)
      · simpa [value] using pair1 (S.erase g) (hm g) (hc g hg)
      · exact hCpay (S.erase g) (hm g) (hc g hg)
      · exact hDpay (S.erase g) (hm g) (hc g hg)
  · by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads
      (Y := (![{e},S,C,D] : Agent → Finset Good)) (r := 0) (t := 1) hn he hf
    · exact safe_four_vector_disjoint (Finset.disjoint_of_subset_left hS hUe).symm
        hCe.symm hDe.symm (Finset.disjoint_of_subset_left hS hUC)
        (Finset.disjoint_of_subset_left hS hUD) hCD
    · rfl
    · decide
    · intro i hi
      fin_cases i <;> norm_num at hi <;> simp [hcard, hCc, hDc]
    · intro i
      fin_cases i
      · simp [value]
      · exact hbad
      · exact hCp
      · exact hDp
    · intro i hi g hg
      fin_cases i
      · simpa [value] using pair0 (S.erase g) (hm g) (hc g hg)
      · exact False.elim (hi rfl)
      · exact hCpay (S.erase g) (hm g) (hc g hg)
      · exact hDpay (S.erase g) (hm g) (hc g hg)

/-- If A alone is deficient in the old maximum, its entire old receipt
is already a bound for every leftover triple, even below e. This uses the
clip objective, not monotone whole receipts at B, C, and D. -/
theorem EightMaximum.safe_two_dominant_pairs_old_deficient
    {v : Valuation} {f : Agent → ℝ} {C D U : Finset Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (hm : EightMaximum v 0 f safeOld 2 0 8)
    (hUC : Disjoint U C) (hUD : Disjoint U D) (hCD : Disjoint C D)
    (hUe : Disjoint U {0}) (hCe : Disjoint C {0}) (hDe : Disjoint D {0})
    (hCc : C.card = 2) (hDc : D.card = 2)
    (hCp : v 2 0 ≤ value v 2 C) (hDp : v 3 0 ≤ value v 3 D)
    (hCpay : ∀ S ⊆ U, S.card = 2 → value v 2 S ≤ value v 2 C)
    (hDpay : ∀ S ⊆ U, S.card = 2 → value v 3 S ≤ value v 3 D)
    (hAold : value v 0 (safeOld 0) < v 0 0)
    (hBold : v 1 0 ≤ value v 1 (safeOld 1))
    (hDold : v 3 0 ≤ value v 3 (safeOld 3))
    (hNo : ¬ HasCompleteEFX v) :
    ∀ S ⊆ U, S.card = 3 → value v 0 S ≤ value v 0 (safeOld 0) := by
  classical
  intro S hS hSc
  have hDef : value v 0 S < v 0 0 :=
    safe_two_dominant_pairs_three hn he hf hUC hUD hCD hUe hCe hDe hCc hDc
      hCp hDp hCpay hDpay hNo 0 (Or.inl rfl) S hS hSc
  by_contra! hbad
  have pair1 (P : Finset Good) (hP : P ⊆ U) (hc : P.card = 2) :
      value v 1 P ≤ v 1 0 := by
    by_contra! hbad'
    apply hNo
    apply safe_all_e_seven_of_disjoint
      (Y := (![{0},P,C,D] : Agent → Finset Good)) (r := 0) hn he hf
    · exact safe_four_vector_disjoint (Finset.disjoint_of_subset_left hP hUe).symm
        hCe.symm hDe.symm (Finset.disjoint_of_subset_left hP hUC)
        (Finset.disjoint_of_subset_left hP hUD) hCD
    · rfl
    · intro i hi
      fin_cases i <;> norm_num at hi <;> simp [hc, hCc, hDc]
    · intro i
      fin_cases i
      · simp [value]
      · exact hbad'.le
      · exact hCp
      · exact hDp
  let Y : Agent → Finset Good := ![S,{0},C,D]
  obtain ⟨y,hy⟩ := safe_eight_of_receipt_heads
    (Y := Y) (r := 1) (t := 0) hn hf
    (safe_four_vector_disjoint (Finset.disjoint_of_subset_left hS hUe)
      (Finset.disjoint_of_subset_left hS hUC) (Finset.disjoint_of_subset_left hS hUD)
      hCe.symm hDe.symm hCD) rfl (by decide)
    (by intro i hi; fin_cases i <;> norm_num at hi <;> simp [Y, hSc, hCc, hDc])
    (by
      intro i
      fin_cases i
      · exact (hm.state.floor 0).trans hbad.le
      · simpa [Y, value] using localFloor_below_common he hf 1
      · exact (localFloor_below_common he hf 2).trans hCp
      · exact (localFloor_below_common he hf 3).trans hDp)
    (by
      intro i hi g hg
      have hg' : g ∈ S := hg
      have hsub := (Finset.erase_subset g S).trans hS
      have hc : (S.erase g).card = 2 := by rw [Finset.card_erase_of_mem hg', hSc]
      fin_cases i
      · exact False.elim (hi rfl)
      · simpa [Y, value] using pair1 (S.erase g) hsub hc
      · exact hCpay (S.erase g) hsub hc
      · exact hDpay (S.erase g) hsub hc)
  have hSame : fundedRows v 0 Y = fundedRows v 0 safeOld := by
    ext i
    fin_cases i
    · simp [fundedRows, Y, hDef.not_ge, hAold.not_ge]
    · classical
      simp only [fundedRows, Finset.mem_filter, Finset.mem_univ, true_and]
      change (v 1 0 ≤ value v 1 ({0} : Finset Good)) ↔ (v 1 0 ≤ value v 1 (safeOld 1))
      rw [show value v 1 ({0} : Finset Good) = v 1 0 by simp [value]]
      exact ⟨fun _ => hBold, fun _ => le_rfl⟩
    · classical
      simp only [fundedRows, Finset.mem_filter, Finset.mem_univ, true_and]
      change (v 2 0 ≤ value v 2 C) ↔ (v 2 0 ≤ value v 2 ({0} : Finset Good))
      rw [show value v 2 ({0} : Finset Good) = v 2 0 by simp [value]]
      exact ⟨fun _ => le_rfl, fun _ => hCp⟩
    · simp [fundedRows, Y, hDp, hDold]
  have hclip := hm.clipped Y 1 0 y hy (by simp only [fundedCount, hSame])
  have hC0 : value v 2 (safeOld 2) = v 2 0 := by simp [safeOld, value]
  simp [clippedTotal, Fin.sum_univ_succ] at hclip
  change min (value v 0 S) (v 0 0) + _ ≤ _ at hclip
  have hY1 : value v 1 (Y 1) = v 1 0 := by simp [Y, value]
  have hY2 : value v 2 (Y 2) = value v 2 C := rfl
  have hY3 : value v 3 (Y 3) = value v 3 D := rfl
  rw [hY1, hY2, hY3, hC0] at hclip
  simp only [min_eq_left hDef.le, min_eq_left hAold.le, min_self,
    min_eq_right hCp, min_eq_right hDp, min_eq_right hBold, min_eq_right hDold] at hclip
  linarith

#print axioms safe_two_dominant_pairs_three
#print axioms EightMaximum.safe_two_dominant_pairs_old_deficient

end Pro4AllShared
