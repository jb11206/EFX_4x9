import EFXFourThird.PairCompletion

/-! The opening paid-pair exits of the pinned x,x,y,z favorite router. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

/-- Four physical, pairwise disjoint pairs leave exactly one free good. -/
theorem PairSeed.of_disjoint_pairs
    {v : Valuation} {p : Agent → Good} {P : Agent → Finset Good}
    (hsize : ∀ i, (P i).card = 2)
    (hdis : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hfloor : ∀ i, v i (p i) ≤ value v i (P i)) :
    ∃ g, PairSeed v p P g := by
  classical
  let A := (Finset.univ : Finset Agent)
  let T := A.biUnion P
  have hT : T.card = 8 := by
    unfold T
    rw [Finset.card_biUnion (fun i _ j _ hij => hdis i j hij)]
    simp [A, hsize]
  let R := (Finset.univ : Finset Good) \ T
  have hR : R.card = 1 := by
    unfold R
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), hT]
    decide
  obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hR
  have hgR : g ∈ R := by rw [hg]; exact Finset.mem_singleton_self g
  refine ⟨g, hsize, ?_, ?_, hfloor⟩
  · intro i hi
    exact (Finset.mem_sdiff.mp hgR).2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩)
  · intro a ha
    have haT : a ∈ T := by
      by_contra hn
      have haR : a ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, hn⟩
      rw [hg] at haR
      exact ha (Finset.mem_singleton.mp haR)
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp haT
    refine ⟨i, hi, ?_⟩
    intro j hj
    by_contra hji
    exact Finset.disjoint_left.mp (hdis j i hji) hj hi

/-- If the other three favorite labels are distinct, a paid pure pair at
the fourth row gives the four-pair route by physically padding those three
anchors from the remaining pure goods. -/
theorem seed_of_one_paid_pure_pair
    {v : Valuation} {p : Agent → Good} (hn : Nonnegative v)
    (i : Agent) (T : Finset Good)
    (hT : T.card = 2) (hpay : v i (p i) ≤ value v i T)
    (hPure : ∀ j, p j ∉ T) (hImage : imageCard p ≤ 3)
    (hDistinct : ∀ j k, j ≠ i → k ≠ i → p j = p k → j = k) :
    ∃ P g, PairSeed v p P g := by
  classical
  let A := (Finset.univ : Finset Agent).erase i
  let B := (Finset.univ : Finset Agent).image p
  let R := (Finset.univ : Finset Good) \ (B ∪ T)
  have hA : A.card = 3 := by
    unfold A
    rw [Finset.card_erase_of_mem (Finset.mem_univ i)]
    decide
  have hR : 3 ≤ R.card := by
    have hub := Finset.card_union_le B T
    change B.card ≤ 3 at hImage
    unfold R
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ (B ∪ T))]
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨pad⟩ : Nonempty (↥A ↪ ↥R) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_coe, Fintype.card_coe, hA]
    exact hR
  have memA (j : Agent) (hj : j ≠ i) : j ∈ A :=
    Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
  let a (j : Agent) (hj : j ≠ i) : Good := (pad ⟨j, memA j hj⟩).1
  have pad_mem (j : Agent) (hj : j ≠ i) : a j hj ∈ R := (pad ⟨j, memA j hj⟩).2
  have pad_no_anchor (j : Agent) (hj : j ≠ i) (k : Agent) : a j hj ≠ p k := by
    intro he
    have hpB : p k ∈ B := Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
    apply (Finset.mem_sdiff.mp (pad_mem j hj)).2
    rw [he]
    exact Finset.mem_union_left T hpB
  have pad_no_pair (j : Agent) (hj : j ≠ i) : a j hj ∉ T := fun ht =>
    (Finset.mem_sdiff.mp (pad_mem j hj)).2 (Finset.mem_union_right B ht)
  let P : Agent → Finset Good := fun j => if hj : j ≠ i then {p j, a j hj} else T
  have hiP : P i = T := by simp [P]
  have hjP (j : Agent) (hj : j ≠ i) : P j = {p j, a j hj} := by simp [P, hj]
  have hsize (j : Agent) : (P j).card = 2 := by
    by_cases hj : j = i
    · subst j
      simpa [hiP] using hT
    · rw [hjP _ hj, Finset.card_insert_of_notMem]
      · simp
      · simpa only [Finset.mem_singleton] using (pad_no_anchor j hj j).symm
  have disj (j k : Agent) (hjk : j ≠ k) : Disjoint (P j) (P k) := by
    by_cases hj : j = i
    · subst j
      rw [hiP, hjP k hjk.symm]
      apply Finset.disjoint_left.mpr
      intro x hx hh
      rw [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with he | he
      · exact hPure k (he ▸ hx)
      · exact pad_no_pair k hjk.symm (he ▸ hx)
    by_cases hk : k = i
    · subst k
      rw [hjP j hj, hiP]
      apply Finset.disjoint_left.mpr
      intro x hx hh
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with he | he
      · exact hPure j (he ▸ hh)
      · exact pad_no_pair j hj (he ▸ hh)
    rw [hjP j hj, hjP k hk]
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rw [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hjk (hDistinct j k hj hk (hx.symm.trans hy))
    · exact pad_no_anchor k hk j (hy.symm.trans hx)
    · exact pad_no_anchor j hj k (hx.symm.trans hy)
    · have hEq : pad ⟨j, memA j hj⟩ = pad ⟨k, memA k hk⟩ :=
        Subtype.ext (hx.symm.trans hy)
      exact hjk (congrArg Subtype.val (pad.injective hEq))
  have hfloor (j : Agent) : v j (p j) ≤ value v j (P j) := by
    by_cases hj : j = i
    · subst j
      simpa [hiP] using hpay
    · rw [hjP j hj, value_insert]
      · simp only [value, Finset.sum_singleton]
        exact le_add_of_nonneg_right (hn j (a j hj))
      · simpa only [Finset.mem_singleton] using (pad_no_anchor j hj j).symm
  obtain ⟨g, hSeed⟩ := PairSeed.of_disjoint_pairs hsize disj hfloor
  exact ⟨P,g,hSeed⟩


/-- The opening 2+1+1 paid pure-pair branch, followed by the exact four-pair
dependency. No reselected favorite or perturbation is used. -/
theorem complete_of_one_paid_pure_pair
    {v : Valuation} {p : Agent → Good} (hn : Nonnegative v)
    (hp : ∀ j, Favorite v j (p j)) (i : Agent) (T : Finset Good)
    (hT : T.card = 2) (hpay : v i (p i) ≤ value v i T)
    (hPure : ∀ j, p j ∉ T) (hImage : imageCard p ≤ 3)
    (hDistinct : ∀ j k, j ≠ i → k ≠ i → p j = p k → j = k) :
    HasCompleteEFX v := by
  obtain ⟨_,_,hs⟩ := seed_of_one_paid_pure_pair hn i T hT hpay hPure hImage hDistinct
  exact complete_four_paid_pairs hn hp hs

end EFXFourThird
