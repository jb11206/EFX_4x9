import EFXFourThird.Core

/-!
# The final balanced-source custody recuts

This file follows the final two allocation tests in the pinned
`three-plus-one-complete.md` (21ec19824fc1bc2f7b8c2d1597c4aaee30ecfc24).

The numerical goods are coordinates on nine physical labels, not a new tie
order. Original canonical favorites are selected before these coordinates
are used. The final transport theorem permits any bijection from these
coordinates to the original physical goods.

The custody inequalities are explicit premises of the local recut lemma.
They are not axioms or a claimed proof of the complete 3+1 endpoint.

STATUS: UNCHECKED source checkpoint. The authoring environment became
unavailable before any Lean replay.
-/

namespace Pro31ThreeAgainstOne
open EFXThirdMethod.Foundation EFXFourThird
set_option maxHeartbeats 4000000

namespace Balanced

abbrev Y : Finset Good := {1, 2}
abbrev P : Finset Good := {6, 7, 8}
abbrev Q : Finset Good := {3, 4, 5}
abbrev RA : Finset Good := {4, 5}
abbrev RC : Finset Good := {3, 5}
abbrev T : Finset Good := {4, 6, 7, 8}
abbrev nativeFavorite : Agent → Good := ![0, 0, 0, 1]

/-- Once each receipt buys a true favorite, packets of width at most two
need no further comparison. The wide packet is tested on actual deletions. -/
private theorem efx_of_one_wide
    {v : Valuation} (hn : Nonnegative v)
    (hf : ∀ i, Favorite v i (nativeFavorite i))
    (X : Agent → Finset Good) (wide : Agent)
    (hnative : ∀ i, v i (nativeFavorite i) ≤ value v i (X i))
    (hsmall : ∀ j, j ≠ wide → (X j).card ≤ 2)
    (hwide : ∀ i, i ≠ wide → ∀ g ∈ X wide,
      value v i ((X wide).erase g) ≤ value v i (X i)) :
    LiteralEFX v X := by
  intro i j g hg
  by_cases hij : i = j
  · subst j
    exact value_erase_le v hn i (X i) g hg
  by_cases hj : j = wide
  · subst j
    exact hwide i hij g hg
  exact (small_bundle_head_le_favorite v hn i (nativeFavorite i)
    (hf i) (X j) (hsmall j hj) g hg).trans (hnative i)

/-- Numerical receipt facts to be proved by the balanced custody
normalization. No existence conclusion is hidden in this structure. -/
structure Receipts (v : Valuation) : Prop where
  nonnegative : Nonnegative v
  favorite : ∀ i, Favorite v i (nativeFavorite i)
  nativeY : v 0 0 < value v 0 Y
  nativeRA : v 0 0 < value v 0 RA
  nativeRC : v 2 0 < value v 2 RC
  minorityP : value v 3 P < v 3 1
  minorityOmissions : v 3 4 < v 3 2 ∧ v 3 2 < v 3 3
  padAtA : v 0 4 < v 0 2
  majorityPairs : ∀ i : Agent, i ≠ 3 → ∀ U : Finset Good,
    U ⊆ T → U.card = 2 → value v i U ≤ v i 0
  triplesAtA : ∀ g ∈ T, value v 0 (T.erase g) ≤ v 0 0
  triplesAtB : ∀ g ∈ T, value v 1 (T.erase g) ≤ v 1 0
  oldBAtoms : ∀ g ∈ Y ∪ Q, v 1 g ≤ value v 1 P

/-- The manuscript's final allocation: A:z+s, B:x, C:P+q, D:y+r. -/
abbrev finalAllocation : Agent → Finset Good :=
  ![{2, 5}, {0}, T, {1, 3}]

theorem finalAllocation_complete : Complete finalAllocation := by
  intro g
  fin_cases g <;> norm_num [ExistsUnique, Fin.exists_fin_succ, Fin.forall_fin_succ, finalAllocation, T]

/-- Once C can buy the quartet, the final recut is complete and literal
EFX, including deletions of zero-valued physical goods. -/
theorem final_recut {v : Valuation} (h : Receipts v)
    (hquartet : v 2 0 ≤ value v 2 T) :
    Complete finalAllocation ∧ LiteralEFX v finalAllocation := by
  classical
  have hn := h.nonnegative
  have hA : v 0 0 ≤ value v 0 ({2, 5} : Finset Good) := by
    have hR := h.nativeRA
    have hs := h.padAtA
    norm_num [RA, value] at hR ⊢
    linarith
  have hD : v 3 1 ≤ value v 3 ({1, 3} : Finset Good) := by
    simpa [value] using
      (le_add_of_nonneg_right (hn 3 3) : v 3 1 ≤ v 3 1 + v 3 3)
  have hDT : value v 3 T ≤ value v 3 ({1, 3} : Finset Good) := by
    have hp := h.minorityP
    have hqr := lt_trans h.minorityOmissions.1 h.minorityOmissions.2
    norm_num [P, T, value] at hp ⊢
    linarith
  refine ⟨finalAllocation_complete, ?_⟩
  apply efx_of_one_wide hn h.favorite finalAllocation 2
  · intro i
    fin_cases i
    · exact hA
    · simp [finalAllocation, nativeFavorite, value]
    · exact hquartet
    · exact hD
  · intro j hj
    fin_cases j <;> (try norm_num [finalAllocation] at hj) <;> norm_num [finalAllocation]
  · intro i hi g hg
    change g ∈ T at hg
    fin_cases i
    · exact (h.triplesAtA g hg).trans hA
    · simpa [finalAllocation, value] using h.triplesAtB g hg
    · exact (hi rfl).elim
    · exact (value_erase_le v hn 3 T g hg).trans hDT

/-- Spend a minority veto's actual triple and refund its omitted good as
the shared-anchor pad. Majority pair caps pay every head of the triple. -/
theorem spend_minority_head {v : Valuation} (h : Receipts v)
    (g : Good) (hg : g ∈ T)
    (hveto : value v 3 Y < value v 3 (T.erase g)) :
    HasCompleteEFX v := by
  classical
  let X : Agent → Finset Good := ![Y, {0, g}, RC, T.erase g]
  have hc : Complete X := by
    fin_cases g <;> norm_num [T] at hg
    all_goals (intro a; fin_cases a <;> norm_num [ExistsUnique, Fin.exists_fin_succ, Fin.forall_fin_succ, X, T, Y, RC])
  have hgs : g ≠ 0 := by
    intro he
    subst g
    norm_num [T] at hg
  have hn := h.nonnegative
  have hy : v 3 1 ≤ value v 3 Y := by
    simpa [Y, value] using
      (le_add_of_nonneg_right (hn 3 2) : v 3 1 ≤ v 3 1 + v 3 2)
  have hnative : ∀ i, v i (nativeFavorite i) ≤ value v i (X i) := by
    intro i
    fin_cases i
    · exact h.nativeY.le
    · change v 1 0 ≤ value v 1 ({0, g} : Finset Good)
      rw [value_insert v 1 0 {g} (by simpa using hgs.symm)]
      simp only [value, Finset.sum_singleton]
      exact le_add_of_nonneg_right (hn 1 g)
    · exact h.nativeRC.le
    · exact hy.trans hveto.le
  refine ⟨X, hc, ?_⟩
  apply efx_of_one_wide hn h.favorite X 3 hnative
  · intro j hj
    fin_cases j <;> simp [X, Y, RC, Finset.card_le_two] at hj ⊢
  · intro i hi t ht
    change t ∈ T.erase g at ht
    have hsub : (T.erase g).erase t ⊆ T :=
      (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have hcard : ((T.erase g).erase t).card = 2 := by
      rw [Finset.card_erase_of_mem ht, Finset.card_erase_of_mem hg]
      norm_num [T]
    have hpaid := h.majorityPairs i hi _ hsub hcard
    have hi0 : nativeFavorite i = 0 := by
      fin_cases i <;> simp_all [nativeFavorite]
    exact hpaid.trans (by simpa [hi0] using hnative i)

/-- The reverse cut completes, spends a minority veto, or certifies C's
native quartet floor. This is the exact floor needed by final_recut. -/
theorem reverse_cut_or_quartet_floor {v : Valuation} (h : Receipts v) :
    HasCompleteEFX v ∨ v 2 0 ≤ value v 2 T := by
  classical
  by_cases hquartet : v 2 0 ≤ value v 2 T
  · exact Or.inr hquartet
  by_cases hd : ∀ g ∈ T, value v 3 (T.erase g) ≤ value v 3 Y
  · left
    let X : Agent → Finset Good := ![{0}, T, RC, Y]
    have hc : Complete X := by
      intro a
      fin_cases a <;> norm_num [ExistsUnique, Fin.exists_fin_succ, Fin.forall_fin_succ, X, T, Y, RC]
    have hn := h.nonnegative
    have hBP : value v 1 P ≤ value v 1 T := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · decide
      · intro g _ _
        exact hn 1 g
    have hC : ∀ g ∈ T, value v 2 (T.erase g) ≤ value v 2 RC := by
      intro g hg
      exact (value_erase_le v hn 2 T g hg).trans
        ((not_le.mp hquartet).le.trans h.nativeRC.le)
    refine ⟨X, hc, ?_⟩
    intro i j g hg
    by_cases hij : i = j
    · subst j
      exact value_erase_le v hn i (X i) g hg
    fin_cases j
    · change g ∈ ({0} : Finset Good) at hg
      have he : g = 0 := Finset.mem_singleton.mp hg
      subst g
      simpa [X] using value_nonnegative v hn i (X i)
    · change g ∈ T at hg
      fin_cases i
      · simpa [X, value] using h.triplesAtA g hg
      · exact (hij rfl).elim
      · exact hC g hg
      · exact hd g hg
    · change g ∈ RC at hg
      fin_cases i
      · simpa [X, value] using
          small_bundle_head_le_favorite v hn 0 0 (h.favorite 0) RC
            (by decide) g hg
      · have hpoint : ∀ t ∈ RC.erase g, v 1 t ≤ value v 1 P := by
          intro t ht
          apply h.oldBAtoms t
          have ht' := Finset.mem_of_mem_erase ht
          norm_num [Y, Q, RC] at ht' ⊢
          aesop
        have hcHead : (RC.erase g).card ≤ 1 := by
          rw [Finset.card_erase_of_mem hg]
          decide
        have hsum : value v 1 (RC.erase g) ≤ value v 1 P := by
          have hnon := value_nonnegative v hn 1 P
          have hcardR : ((RC.erase g).card : ℝ) ≤ 1 := by
            exact_mod_cast hcHead
          calc
            value v 1 (RC.erase g) ≤ ∑ _t ∈ RC.erase g, value v 1 P :=
              Finset.sum_le_sum hpoint
            _ = ((RC.erase g).card : ℝ) * value v 1 P := by
              simp [nsmul_eq_mul]
            _ ≤ value v 1 P := by nlinarith
        exact hsum.trans hBP
      · exact (hij rfl).elim
      · exact (small_bundle_head_le_favorite v hn 3 1 (h.favorite 3) RC
          (by decide) g hg).trans (by
            simpa [X, Y, value] using
              (le_add_of_nonneg_right (hn 3 2) : v 3 1 ≤ v 3 1 + v 3 2))
    · change g ∈ Y at hg
      fin_cases i
      · simpa [X, value] using
          small_bundle_head_le_favorite v hn 0 0 (h.favorite 0) Y
            (by decide) g hg
      · have hpoint : ∀ t ∈ Y.erase g, v 1 t ≤ value v 1 P := by
          intro t ht
          exact h.oldBAtoms t (Finset.mem_union_left _ (Finset.mem_of_mem_erase ht))
        have hcHead : (Y.erase g).card ≤ 1 := by
          rw [Finset.card_erase_of_mem hg]
          decide
        have hsum : value v 1 (Y.erase g) ≤ value v 1 P := by
          have hnon := value_nonnegative v hn 1 P
          have hcardR : ((Y.erase g).card : ℝ) ≤ 1 := by
            exact_mod_cast hcHead
          calc
            value v 1 (Y.erase g) ≤ ∑ _t ∈ Y.erase g, value v 1 P :=
              Finset.sum_le_sum hpoint
            _ = ((Y.erase g).card : ℝ) * value v 1 P := by
              simp [nsmul_eq_mul]
            _ ≤ value v 1 P := by nlinarith
        exact hsum.trans hBP
      · exact (small_bundle_head_le_favorite v hn 2 0 (h.favorite 2) Y
          (by decide) g hg).trans h.nativeRC.le
      · exact (hij rfl).elim
  · push_neg at hd
    obtain ⟨g, hg, hveto⟩ := hd
    exact Or.inl (spend_minority_head h g hg hveto)

/-- Closure of the final custody inequalities by the two physical recuts.
No all-shared theorem or other existence theorem is needed at this stage. -/
theorem complete_of_receipts {v : Valuation} (h : Receipts v) :
    HasCompleteEFX v := by
  rcases reverse_cut_or_quartet_floor h with he | hfloor
  · exact he
  · exact ⟨finalAllocation, final_recut h hfloor⟩

/-- Transport along a physical-goods bijection preserves every deletion;
it does not reselect favorites or change the original physical tie order. -/
theorem transport_complete {v : Valuation} (e : Equiv.Perm Good)
    (h : HasCompleteEFX (fun i g => v i (e g))) : HasCompleteEFX v := by
  classical
  obtain ⟨X, hc, he⟩ := h
  let Z : Agent → Finset Good := fun i => (X i).map e.toEmbedding
  have hval (i : Agent) (S : Finset Good) :
      value v i (S.map e.toEmbedding) =
        value (fun i g => v i (e g)) i S := by
    simp [value]
  refine ⟨Z, ?_, ?_⟩
  · intro g
    obtain ⟨i, hi, hu⟩ := hc (e.symm g)
    refine ⟨i, ?_, ?_⟩
    · exact Finset.mem_map.mpr ⟨e.symm g, hi, by simp⟩
    · intro j hj
      obtain ⟨t, ht, htg⟩ := Finset.mem_map.mp hj
      have ht' : t = e.symm g := by
        apply e.injective
        simpa using htg
      exact hu j (ht' ▸ ht)
  · intro i j g hg
    obtain ⟨t, ht, htg⟩ := Finset.mem_map.mp hg
    have hErase : ((X j).map e.toEmbedding).erase g =
        ((X j).erase t).map e.toEmbedding := by
      subst g
      ext a
      simp only [Finset.mem_erase, Finset.mem_map]
      constructor
      · rintro ⟨hne, u, hu, rfl⟩
        exact ⟨u, ⟨fun heq => hne (congrArg e heq), hu⟩, rfl⟩
      · rintro ⟨u, ⟨hne, hu⟩, rfl⟩
        exact ⟨fun heq => hne (e.injective heq), u, hu, rfl⟩
    change value v i (((X j).map e.toEmbedding).erase g) ≤
      value v i ((X i).map e.toEmbedding)
    rw [hErase, hval, hval]
    exact he i j t ht

theorem complete_of_physical_receipts {v : Valuation}
    (e : Equiv.Perm Good) (h : Receipts (fun i g => v i (e g))) :
    HasCompleteEFX v :=
  transport_complete e (complete_of_receipts h)

end Balanced
end Pro31ThreeAgainstOne
