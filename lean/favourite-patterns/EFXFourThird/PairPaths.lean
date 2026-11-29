import EFXFourThird.PairMoves

/-!
  Whole-pair motion, cyclic Pareto exclusion, and the terminal marked-head
  move when a physical row permutation realizes the specified path.
  These are the exact moves of four-paired-floors-complete.md.
-/

namespace EFXFourThird

open EFXThirdMethod.Foundation

/-- Reindexing whole physical pairs preserves the unique inventory.  The
  valuation and true floors can be supplied freshly; the other fields are
  purely about assigned labels. -/
theorem PairSeed.reindex_with_floors
    {v w : Valuation} {p q : Agent → Good} {P : Agent → Finset Good} {g : Good}
    (hs : PairSeed v p P g) (σ : Equiv.Perm Agent)
    (hfloor : ∀ i, w i (q i) ≤ value w i (P (σ i))) :
    PairSeed w q (fun i => P (σ i)) g := by
  constructor
  · intro i
    exact hs.size (σ i)
  · intro i
    exact hs.free (σ i)
  · intro a ha
    obtain ⟨i, hi, hu⟩ := hs.otherOwned a ha
    refine ⟨σ.symm i, by simpa using hi, ?_⟩
    intro j hj
    apply σ.injective
    simpa using hu (σ j) hj
  · exact hfloor

theorem PairSeed.reindex_if_improves
    {v : Valuation} {p : Agent → Good} {P : Agent → Finset Good} {g : Good}
    (hs : PairSeed v p P g) (σ : Equiv.Perm Agent)
    (hbetter : ∀ i, value v i (P i) ≤ value v i (P (σ i))) :
    PairSeed v p (fun i => P (σ i)) g :=
  hs.reindex_with_floors σ (fun i => (hs.native i).trans (hbetter i))

/-- A nontrivial permutation supported by strict whole envy contradicts
    the selected priority maximum. -/
theorem no_whole_envy_permutation
    {v : Valuation} {p : Agent → Good} {P : Agent → Finset Good}
    {r : Agent} {g : Good}
    (hm : PriorityMaximal v p r P g) (σ : Equiv.Perm Agent)
    (hmove : ∀ i, σ i ≠ i → StrictWholeEnvy v P i (σ i))
    (hne : ∃ i, σ i ≠ i) : False := by
  have hweak : ∀ i, value v i (P i) ≤ value v i (P (σ i)) := by
    intro i
    by_cases hi : σ i = i
    · rw [hi]
    · exact (hmove i hi).le
  obtain ⟨i, hi⟩ := hne
  exact no_strict_pareto hm (hm.seed.reindex_if_improves σ hweak)
    hweak ⟨i, hmove i hi⟩

private theorem pair_mate
    (S : Finset Good) (hS : S.card = 2) (a : Good) (ha : a ∈ S) :
    ∃ b ∈ S, S.erase b = {a} := by
  obtain ⟨x, y, hxy, he⟩ := Finset.card_eq_two.mp hS
  rw [he] at ha
  rcases Finset.mem_insert.mp ha with (rfl | hey)
  · refine ⟨y, ?_, ?_⟩
    · simp [he]
    · rw [he, Finset.erase_insert_of_ne hxy]
      simp
  · have hay : a = y := Finset.mem_singleton.mp hey
    subst a
    refine ⟨x, ?_, ?_⟩
    · simp [he]
    · rw [he]
      simp [hxy]

/-- The actual terminal mark transfer from the pinned path argument.
    All nonterminal rows take the ordinary successor's old pair; the
    terminal receives the marked atom with the actual free label. -/
theorem no_debt_along_paid_permutation
    {v : Valuation} {p : Agent → Good} {P : Agent → Finset Good}
    {ρ s i : Agent} {g a : Good}
    (hm : PriorityMaximal v p ρ P g) (hd : MarkDebt v P g s i a)
    (σ : Equiv.Perm Agent) (hreturn : σ i = s)
    (hpath : ∀ j, j ≠ i → value v j (P j) ≤ value v j (P (σ j))) :
    False := by
  obtain ⟨m, hmP, hremain⟩ := pair_mate (P s) (hm.seed.size s) a hd.2.1
  let R : Agent → Finset Good := fun j => P (σ j)
  have hmi : m ∈ R i := by
    simpa [R, hreturn] using hmP
  -- Geometry only: a zero valuation permits the intermediate permutation
  -- without requiring the terminal to afford the entire source pair.
  let w : Valuation := fun _ _ => 0
  have hs0 : PairSeed w p R g := by
    apply hm.seed.reindex_with_floors σ
    intro j
    simp [w, value]
  have hq0 : PairSeed w p (swapFree R i m g) m :=
    hs0.swap_free hmi (by simp [w])
  have hag : a ≠ g := hm.seed.member_ne_free hd.2.1
  have hQi : swapFree R i m g i = ({g,a} : Finset Good) := by
    simp [swapFree, R, hreturn, hremain]
  have hgain : value v i (P i) < value v i (swapFree R i m g i) := by
    rw [hQi]
    simpa [value, Ne.symm hag, add_comm] using hd.2.2
  have hweak : ∀ j, value v j (P j) ≤ value v j (swapFree R i m g j) := by
    intro j
    by_cases hji : j = i
    · subst j
      exact hgain.le
    · simpa [swapFree, hji, R] using hpath j hji
  have hnew : PairSeed v p (swapFree R i m g) m :=
    ⟨hq0.size, hq0.free, hq0.otherOwned, fun j => (hm.seed.native j).trans (hweak j)⟩
  exact no_strict_pareto hm hnew hweak ⟨i, hgain⟩

/-- In particular a debtor cannot be reached by a single strict edge from
    its source. Longer simple paths will use the same permutation lemma. -/
theorem no_debt_along_edge
    {v : Valuation} {p : Agent → Good} {P : Agent → Finset Good}
    {ρ s i : Agent} {g a : Good}
    (hm : PriorityMaximal v p ρ P g) (hd : MarkDebt v P g s i a)
    (he : StrictWholeEnvy v P s i) : False := by
  apply no_debt_along_paid_permutation hm hd (Equiv.swap s i)
  · exact Equiv.swap_apply_right _ _
  · intro j hji
    by_cases hjs : j = s
    · subst j
      rw [Equiv.swap_apply_left]
      exact he.le
    · rw [Equiv.swap_apply_of_ne_of_ne hjs hji]

end EFXFourThird
