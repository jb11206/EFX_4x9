import EFXFourThird.ScalarStock

/-!
Seven-good scalar width reduction from the pinned two-clan pure-cap route.

The scalar-cut theorem is the checkpoint's exact same-route Foundation.
All statements refer to physical `Finset` erasures, including zero atoms.
New source is unchecked pending Lean 4.36.0 with Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

/-- Equality at an actual deletion of the six-good side of a scalar
singleton cut permits moving that physical omitted atom to the singleton.
The resulting cut has widths two and five. -/
theorem scalar_singleton_equality_promotes
    (v : Valuation) (hn : Nonnegative v) (i : Agent)
    (L : Finset Good) (h : Good) (R : Finset Good)
    (hcut : ScalarCut v i L {h} R) (hR : R.card = 6)
    (t : Good) (ht : t ∈ R)
    (he : value v i (R.erase t) = v i h) :
    ∃ P W : Finset Good, ScalarCut v i L P W ∧ P.card = 2 ∧ W.card = 5 := by
  classical
  have hno : h ∉ R :=
    Finset.disjoint_left.mp hcut.1 (Finset.mem_singleton_self h)
  have hth : t ≠ h := by
    intro hh
    exact hno (hh ▸ ht)
  let P : Finset Good := insert t {h}
  let W := R.erase t
  have hW : W.card = 5 := by
    change (R.erase t).card = 5
    rw [Finset.card_erase_of_mem ht, hR]
  have hWne : W.Nonempty := Finset.card_pos.mp (by rw [hW]; decide)
  obtain ⟨u, hu⟩ := hWne
  have huR : u ∈ R := Finset.mem_of_mem_erase hu
  have htu : t ≠ u := (Finset.mem_erase.mp hu).1.symm
  have htRu : t ∈ R.erase u := Finset.mem_erase.mpr ⟨htu, ht⟩
  have htprice : v i t ≤ v i h := by
    have hs : v i t ≤ value v i (R.erase u) :=
      Finset.single_le_sum (fun a _ => hn i a) htRu
    have hh : value v i (R.erase u) ≤ v i h := by
      simpa [value] using hcut.2.2.2 u huR
    exact hs.trans hh
  have hstock : ScalarStock L {h} R := ⟨hcut.1, hcut.2.1⟩
  have hnew : ScalarStock L P W := hstock.transfer ht
  have hPW : value v i W ≤ value v i P := by
    change value v i (R.erase t) ≤ value v i (insert t {h})
    rw [he, value_insert v i t {h} (by simpa using hth)]
    simp only [value, Finset.sum_singleton]
    linarith [hn i t]
  refine ⟨P, W, ⟨hnew.disjoint, hnew.union_eq, ?_, ?_⟩, ?_, hW⟩
  · intro a ha
    change a ∈ insert t ({h} : Finset Good) at ha
    rcases Finset.mem_insert.mp ha with hh | hh
    · subst a
      simpa [P, W, value, hth, hth.symm] using he.ge
    · have hh' : a = h := Finset.mem_singleton.mp hh
      subst a
      have hb : v i t ≤ value v i (R.erase t) := htprice.trans he.ge
      simpa [P, W, value, hth, hth.symm] using hb
  · intro a ha
    exact (value_erase_le v hn i W a ha).trans hPW
  · simp [P, Finset.card_insert_of_notMem, hth]

private theorem scalar_seven_short_side
    (v : Valuation) (hn : Nonnegative v) (i : Agent)
    (L : Finset Good) (hL : L.card = 7)
    (A B : Finset Good) (hcut : ScalarCut v i L A B)
    (hA : A.Nonempty) (hB : B.Nonempty) (hshort : A.card ≤ B.card) :
    (∃ P W : Finset Good, ScalarCut v i L P W ∧
      ((P.card = 2 ∧ W.card = 5) ∨ (P.card = 3 ∧ W.card = 4))) ∨
    ∃ h ∈ L, ∀ t ∈ L.erase h, value v i ((L.erase h).erase t) < v i h := by
  classical
  have hsum : A.card + B.card = 7 := by
    rw [← Finset.card_union_of_disjoint hcut.1, hcut.2.1, hL]
  have haPos : 0 < A.card := Finset.card_pos.mpr hA
  have hbPos : 0 < B.card := Finset.card_pos.mpr hB
  by_cases haOne : A.card = 1
  · obtain ⟨h, hh⟩ := Finset.card_eq_one.mp haOne
    subst A
    have hbSix : B.card = 6 := by
      simp only [Finset.card_singleton] at hsum
      omega
    have hno : h ∉ B :=
      Finset.disjoint_left.mp hcut.1 (Finset.mem_singleton_self h)
    have hmem : h ∈ L := by
      rw [← hcut.2.1]
      exact Finset.mem_union_left B (Finset.mem_singleton_self h)
    have hrem : B = L.erase h := by
      rw [← hcut.2.1]
      ext g
      by_cases hg : g = h
      · subst g
        simp [hno]
      · simp [hg]
    by_cases he : ∃ t ∈ B, value v i (B.erase t) = v i h
    · obtain ⟨t, ht, heq⟩ := he
      obtain ⟨P, W, hPW, hP, hW⟩ :=
        scalar_singleton_equality_promotes v hn i L h B hcut hbSix t ht heq
      exact Or.inl ⟨P, W, hPW, Or.inl ⟨hP, hW⟩⟩
    · right
      refine ⟨h, hmem, ?_⟩
      intro t ht
      rw [← hrem] at ht ⊢
      have hle : value v i (B.erase t) ≤ v i h := by
        simpa [value] using hcut.2.2.2 t ht
      by_contra! hnot
      exact he ⟨t, ht, le_antisymm hle hnot⟩
  · left
    refine ⟨A, B, hcut, ?_⟩
    omega

/-- Every nonnegative row on seven physical goods has a scalar cut of
widths 2/5 or 3/4, or a strict singleton whose price exceeds every actual
five-good deletion head of its six-good complement.  In the equality
case the preceding theorem performs the physical recut. -/
theorem scalar_seven_or_strict_singleton
    (v : Valuation) (hn : Nonnegative v) (i : Agent)
    (L : Finset Good) (hL : L.card = 7) :
    (∃ P W : Finset Good, ScalarCut v i L P W ∧
      ((P.card = 2 ∧ W.card = 5) ∨ (P.card = 3 ∧ W.card = 4))) ∨
    ∃ h ∈ L, ∀ t ∈ L.erase h, value v i ((L.erase h).erase t) < v i h := by
  obtain ⟨A, B, hcut, hA, hB⟩ :=
    exists_nonempty_scalar_cut v hn i L (by rw [hL]; decide)
  rcases le_total A.card B.card with hab | hba
  · exact scalar_seven_short_side v hn i L hL A B hcut hA hB hab
  · exact scalar_seven_short_side v hn i L hL B A
      (scalarCut_swap v i L A B hcut) hB hA hba

end Pro22TwoClans

