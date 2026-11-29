import EFXFourThird.PairEntrance

/-!
# One-sided price lift for the pinned three-against-one route

Definitions are those of checkpoint e0352b41ca42c8fd1c59106c1cd0d36727fd04b2.
The prospective all-shared input has the exact signature published by its
worker. It is an explicit theorem parameter, never an axiom.

STATUS: UNCHECKED. Lean 4.36.0; Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The execution environment
became unavailable before a compiler could be installed or invoked.
-/

namespace Pro31ThreeAgainstOne

open EFXThirdMethod.Foundation EFXFourThird

/-- Exact intended type of Pro4AllShared.all_shared_complete.
The current all-shared construction has no three-agent callback. -/
abbrev AllSharedEndpoint : Prop :=
  ∀ {v : Valuation}, Nonnegative v →
    ∀ {e : Good}, (∀ i, Favorite v i e) → HasCompleteEFX v

/-- Only the minority's quote for the shared physical favorite changes. -/
def inflate (v : Valuation) (x y : Good) : Valuation :=
  fun i g => if i = 3 ∧ g = x then v 3 y else v i g

def Peaks31 (v : Valuation) (x y : Good) : Prop :=
  ∀ i, Favorite v i ((![x,x,x,y] : Agent → Good) i)

def StrictPeaks31 (v : Valuation) (x y : Good) : Prop :=
  ∀ i g, g ≠ ((![x,x,x,y] : Agent → Good) i) →
    v i g < v i ((![x,x,x,y] : Agent → Good) i)

theorem strictPeaks31_weak {v : Valuation} {x y : Good}
    (h : StrictPeaks31 v x y) : Peaks31 v x y := by
  intro i g
  by_cases hg : g = ((![x,x,x,y] : Agent → Good) i)
  · simp only [hg, le_refl]
  · exact (h i g hg).le

theorem peaks31_majority {v : Valuation} {x y : Good}
    (h : Peaks31 v x y) (i : Agent) (hi : i ≠ 3) : Favorite v i x := by
  have hh := h i
  fin_cases i <;> simp_all

theorem peaks31_minority {v : Valuation} {x y : Good}
    (h : Peaks31 v x y) : Favorite v 3 y := by
  simpa using h 3

@[simp] theorem inflate_majority (v : Valuation) (x y : Good)
    (i : Agent) (hi : i ≠ 3) (g : Good) : inflate v x y i g = v i g := by
  simp [inflate, hi]

@[simp] theorem inflate_off (v : Valuation) (x y : Good)
    (i : Agent) (g : Good) (hg : g ≠ x) : inflate v x y i g = v i g := by
  simp [inflate, hg]

@[simp] theorem inflate_at (v : Valuation) (x y : Good) :
    inflate v x y 3 x = v 3 y := by simp [inflate]

theorem inflate_nonnegative {v : Valuation} {x y : Good}
    (hn : Nonnegative v) : Nonnegative (inflate v x y) := by
  intro i g
  unfold inflate
  split
  · exact hn 3 y
  · exact hn i g

theorem inflate_positive {v : Valuation} {x y : Good}
    (hn : ∀ i g, 0 < v i g) : ∀ i g, 0 < inflate v x y i g := by
  intro i g
  unfold inflate
  split
  · exact hn 3 y
  · exact hn i g

theorem inflate_common_favorite {v : Valuation} {x y : Good}
    (hp : Peaks31 v x y) : ∀ i, Favorite (inflate v x y) i x := by
  intro i g
  by_cases hi : i = 3
  · subst i
    by_cases hg : g = x
    · simp [hg]
    · simpa [inflate, hg] using peaks31_minority hp g
  · simpa [inflate, hi] using peaks31_majority hp i hi g

theorem inflate_value_majority (v : Valuation) (x y : Good)
    (i : Agent) (hi : i ≠ 3) (S : Finset Good) :
    value (inflate v x y) i S = value v i S := by
  unfold value
  apply Finset.sum_congr rfl
  intro g hg
  exact inflate_majority v x y i hi g

theorem inflate_value_off (v : Valuation) (x y : Good)
    (i : Agent) (S : Finset Good) (hx : x ∉ S) :
    value (inflate v x y) i S = value v i S := by
  unfold value
  apply Finset.sum_congr rfl
  intro g hg
  apply inflate_off
  intro he
  exact hx (he ▸ hg)

theorem inflate_value_mono {v : Valuation} {x y : Good}
    (hp : Favorite v 3 y) (i : Agent) (S : Finset Good) :
    value v i S ≤ value (inflate v x y) i S := by
  apply Finset.sum_le_sum
  intro g hg
  unfold inflate
  split
  · rename_i h
    rcases h with ⟨rfl,rfl⟩
    exact hp _
  · exact le_rfl

theorem value_mono31 {v : Valuation} (hn : Nonnegative v)
    (i : Agent) {S T : Finset Good} (h : S ⊆ T) :
    value v i S ≤ value v i T := by
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun g _ _ => hn i g)

theorem value_atom_le31 {v : Valuation} (hn : Nonnegative v)
    (i : Agent) {S : Finset Good} {g : Good} (hg : g ∈ S) :
    v i g ≤ value v i S := by
  simpa [value] using value_mono31 hn i (Finset.singleton_subset_iff.mpr hg)

theorem headBound_mono31 {v : Valuation} (hn : Nonnegative v)
    (i : Agent) {S T : Finset Good} {b : ℝ}
    (hST : S ⊆ T) (hT : HeadBound v i T b) : HeadBound v i S b := by
  intro g hg
  have hsub : S.erase g ⊆ T.erase g := by
    intro a ha
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ha).1,
      hST (Finset.mem_of_mem_erase ha)⟩
  exact (value_mono31 hn i hsub).trans (hT g (hST hg))

theorem complete_unique31 {X : Agent → Finset Good} (hc : Complete X)
    {g : Good} {i j : Agent} (hi : g ∈ X i) (hj : g ∈ X j) : i = j :=
  (hc g).unique hi hj

theorem complete_disjoint31 {X : Agent → Finset Good} (hc : Complete X)
    (i j : Agent) (hij : i ≠ j) : Disjoint (X i) (X j) := by
  apply Finset.disjoint_left.mpr
  intro g hi hj
  exact hij (complete_unique31 hc hi hj)

/-- Every physical good is counted once, without a valuation hypothesis. -/
theorem complete_card31 {X : Agent → Finset Good} (hc : Complete X) :
    (X 0).card + (X 1).card + (X 2).card + (X 3).card = 9 := by
  classical
  have hU : (Finset.univ : Finset Agent).biUnion X = Finset.univ := by
    ext g
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact (hc g).exists
  have hsum : ((Finset.univ : Finset Agent).biUnion X).card =
      ∑ i : Agent, (X i).card :=
    Finset.card_biUnion (fun i _ j _ hij => complete_disjoint31 hc i j hij)
  rw [hU] at hsum
  simpa [Fin.sum_univ_succ, add_assoc] using hsum.symm

/-- Returning the modified allocation is immediate when the minority does
not own the raised atom. Every physical deletion is compared. -/
theorem restore_of_not_owned {v : Valuation} {x y : Good}
    (hp : Favorite v 3 y) {X : Agent → Finset Good}
    (hc : Complete X) (he : LiteralEFX (inflate v x y) X)
    (hx : x ∉ X 3) : HasCompleteEFX v := by
  refine ⟨X,hc,?_⟩
  intro i j g hg
  by_cases hi : i = 3
  · subst i
    have h := he 3 j g hg
    rw [inflate_value_off v x y 3 (X 3) hx] at h
    exact (inflate_value_mono hp 3 ((X j).erase g)).trans h
  · simpa only [inflate_value_majority v x y i hi] using he i j g hg

/-- The common favorite is weak, as in the exact same-route hand theorem. -/
theorem modified_complete_conditional
    (all_shared : AllSharedEndpoint)
    {v : Valuation} {x y : Good} (hn : Nonnegative v)
    (hp : Peaks31 v x y) : HasCompleteEFX (inflate v x y) :=
  all_shared (inflate_nonnegative hn) (inflate_common_favorite hp)

end Pro31ThreeAgainstOne
