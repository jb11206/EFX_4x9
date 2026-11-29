import EFXFourThird.Core

/-!
  The distinct-favorites row of the pinned complete-4x9.md.
  The first three agents pick a greatest remaining tail in turn. The last
  agent receives the remaining two. The shared literal anchor-lift is
  the exact same-route Foundation theorem, not a 3 × 8 existence theorem.
-/

namespace EFXFourThird

open EFXThirdMethod.Foundation

set_option maxHeartbeats 1200000

private theorem tailHeadCap (v : Valuation) (hn : Nonnegative v)
    (i : Agent) (a : Good) (R : Finset Good) (hR : R.card = 2)
    (hcap : ∀ t ∈ R, v i t ≤ v i a) (g : Good) (hg : g ∈ R) :
    value v i (R.erase g) ≤ v i a := by
  have hc : (R.erase g).card = 1 := by
    rw [Finset.card_erase_of_mem hg, hR]
  calc
    value v i (R.erase g) ≤ ∑ _t ∈ R.erase g, v i a := by
      exact Finset.sum_le_sum (fun t ht => hcap t (Finset.mem_of_mem_erase ht))
    _ = v i a := by simp [hc]

private theorem singletonHead (v : Valuation) (hn : Nonnegative v)
    (T : Agent → Finset Good) (i : Agent) (a g : Good)
    (hg : g ∈ ({a} : Finset Good)) :
    value v i (({a} : Finset Good).erase g) ≤ value v i (T i) := by
  have hga : g = a := Finset.mem_singleton.mp hg
  subst g
  simpa using (value_nonnegative v hn i (T i))

private theorem fiveTailPicking (v : Valuation) (hn : Nonnegative v)
    (R : Finset Good) (hR : R.card = 5) :
    ∃ T : Agent → Finset Good, (∀ i, T i ⊆ R) ∧
      (∀ g ∈ R, ∃! i, g ∈ T i) ∧ LiteralEFX v T := by
  classical
  have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨t0, ht0, hm0⟩ := Finset.exists_max_image R (v 0) hRne
  let R1 := R.erase t0
  have hc1 : R1.card = 4 := by
    rw [Finset.card_erase_of_mem ht0, hR]
  have hR1ne : R1.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨t1, ht1, hm1⟩ := Finset.exists_max_image R1 (v 1) hR1ne
  let R2 := R1.erase t1
  have hc2 : R2.card = 3 := by
    rw [Finset.card_erase_of_mem ht1, hc1]
  have hR2ne : R2.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨t2, ht2, hm2⟩ := Finset.exists_max_image R2 (v 2) hR2ne
  let R3 := R2.erase t2
  have hc3 : R3.card = 2 := by
    rw [Finset.card_erase_of_mem ht2, hc2]
  let T : Agent → Finset Good := ![{t0}, {t1}, {t2}, R3]
  have h10 : t1 ≠ t0 := (Finset.mem_erase.mp ht1).1
  have h21 : t2 ≠ t1 := (Finset.mem_erase.mp ht2).1
  have ht2R1 : t2 ∈ R1 := Finset.mem_of_mem_erase ht2
  have h20 : t2 ≠ t0 := (Finset.mem_erase.mp ht2R1).1
  have hR3R2 : R3 ⊆ R2 := Finset.erase_subset _ _
  have hR2R1 : R2 ⊆ R1 := Finset.erase_subset _ _
  have hR1R : R1 ⊆ R := Finset.erase_subset _ _
  have hn03 : t0 ∉ R3 := by
    intro h
    have hh : t0 ∈ R1 := hR2R1 (hR3R2 h)
    simpa [R1] using hh
  have hn13 : t1 ∉ R3 := by
    intro h
    have hh : t1 ∈ R2 := hR3R2 h
    simpa [R2] using hh
  have hn23 : t2 ∉ R3 := by simp [R3]
  refine ⟨T, ?_, ?_, ?_⟩
  · intro i g hg
    fin_cases i
    · have h : g = t0 := by simpa [T] using hg
      simpa [h] using ht0
    · have h : g = t1 := by simpa [T] using hg
      simpa [h] using (hR1R ht1)
    · have h : g = t2 := by simpa [T] using hg
      simpa [h] using (hR1R ht2R1)
    · exact hR1R (hR2R1 (hR3R2 (by simpa [T] using hg)))
  · intro g hg
    by_cases h0 : g = t0
    · subst g
      refine ⟨0, by simp [T], ?_⟩
      intro i hi
      fin_cases i <;> simp_all [T, Ne.symm h10, Ne.symm h20]
    by_cases h1 : g = t1
    · subst g
      refine ⟨1, by simp [T], ?_⟩
      intro i hi
      fin_cases i <;> simp_all [T, Ne.symm h21]
    by_cases h2 : g = t2
    · subst g
      refine ⟨2, by simp [T], ?_⟩
      intro i hi
      fin_cases i <;> simp_all [T]
    · have hg1 : g ∈ R1 := Finset.mem_erase.mpr ⟨h0,hg⟩
      have hg2 : g ∈ R2 := Finset.mem_erase.mpr ⟨h1,hg1⟩
      have hg3 : g ∈ R3 := Finset.mem_erase.mpr ⟨h2,hg2⟩
      refine ⟨3, by simpa [T] using hg3, ?_⟩
      intro i hi
      fin_cases i <;> simp_all [T]
  · intro i j g hg
    fin_cases j
    · have h : g ∈ ({t0} : Finset Good) := by simpa [T] using hg
      simpa [T] using singletonHead v hn T i t0 g h
    · have h : g ∈ ({t1} : Finset Good) := by simpa [T] using hg
      simpa [T] using singletonHead v hn T i t1 g h
    · have h : g ∈ ({t2} : Finset Good) := by simpa [T] using hg
      simpa [T] using singletonHead v hn T i t2 g h
    · have hg3 : g ∈ R3 := by simpa [T] using hg
      fin_cases i
      · have h := tailHeadCap v hn 0 t0 R3 hc3
          (fun t ht => hm0 t (hR1R (hR2R1 (hR3R2 ht)))) g hg3
        simpa [T, value] using h
      · have h := tailHeadCap v hn 1 t1 R3 hc3
          (fun t ht => hm1 t (hR2R1 (hR3R2 ht))) g hg3
        simpa [T, value] using h
      · have h := tailHeadCap v hn 2 t2 R3 hc3
          (fun t ht => hm2 t (hR3R2 ht)) g hg3
        simpa [T, value] using h
      · simpa [T] using value_erase_le v hn 3 R3 g hg3

/-- Complete output for exactly the four distinct selected favorites row. -/
theorem complete_distinct (v : Valuation) (hn : Nonnegative v)
    (p : Agent → Good) (hp : ∀ i, Favorite v i (p i))
    (hinj : Function.Injective p) : HasCompleteEFX v := by
  classical
  let P := (Finset.univ : Finset Agent).image p
  let R := (Finset.univ : Finset Good) \ P
  have hP : P.card = 4 := by
    change ((Finset.univ : Finset Agent).image p).card = 4
    rw [Finset.card_image_of_injective _ hinj]
    simp
  have hsub : P ⊆ (Finset.univ : Finset Good) := Finset.subset_univ _
  have hR : R.card = 5 := by
    change ((Finset.univ : Finset Good) \ P).card = 5
    rw [Finset.card_sdiff_of_subset hsub, hP]
    simp
  obtain ⟨T, hsubT, hpartition, hEFX⟩ := fiveTailPicking v hn R hR
  refine favorites_lift_complete_literalEFX v p T hn hp hinj ?_ ?_ hEFX
  · intro i j hmem
    have hiR := hsubT j hmem
    have hiP : p i ∈ P := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    exact (Finset.mem_sdiff.mp hiR).2 hiP
  · intro g hg
    apply hpartition g
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ g, ?_⟩
    intro hgP
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hgP
    exact hg i hi.symm

/-- Bridge from the exact first branch of the five-way classifier. -/
theorem complete_distinct_card (v : Valuation) (hn : Nonnegative v)
    (p : Agent → Good) (hp : ∀ i, Canonical v i (p i))
    (hc : imageCard p = 4) : HasCompleteEFX v := by
  have hcard : ((Finset.univ : Finset Agent).image p).card =
      (Finset.univ : Finset Agent).card := by
    simpa [imageCard] using hc
  have hinj := Finset.card_image_iff.mp hcard
  exact complete_distinct v hn p (fun i => (hp i).1)
    (fun _ _ h => hinj (Finset.mem_univ _) (Finset.mem_univ _) h)

end EFXFourThird
