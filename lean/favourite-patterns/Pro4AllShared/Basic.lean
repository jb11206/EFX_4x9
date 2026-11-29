import EFXFourThird.RoleNormal

/-!
# Fixed physical second favourites for the all-shared route

UNCHECKED SOURCE. Required environment: Lean 4.36.0 and Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
The definitions imported from the checkpoint are not replaced.
-/


namespace Pro4AllShared

open EFXFourThird EFXThirdMethod.Foundation

/-- A weak greatest physical good after the common favourite is removed. -/
def SecondFavorite (v : Valuation) (e : Good) (i : Agent) (h : Good) : Prop :=
  h ≠ e ∧ ∀ g : Good, g ≠ e → v i g ≤ v i h

/-- The hand proof uses the same fixed physical Fin order for every tie. -/
def CanonicalSecond (v : Valuation) (e : Good) (i : Agent) (h : Good) : Prop :=
  SecondFavorite v e i h ∧
    ∀ g : Good, SecondFavorite v e i g → h ≤ g

theorem exists_canonical_second (v : Valuation) (e : Good) (i : Agent) :
    ∃ h, CanonicalSecond v e i h := by
  classical
  let R : Finset Good := Finset.univ.erase e
  have hRcard : R.card = 8 := by simp [R]
  have hR : R.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image R (v i) hR
  let S := R.filter (fun g => v i g = v i p)
  have hS : S.Nonempty := ⟨p, by simp [S, hp]⟩
  obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image S (fun g : Good => g) hS
  have hqR : q ∈ R := (Finset.mem_filter.mp hq).1
  have hvq : v i q = v i p := (Finset.mem_filter.mp hq).2
  have hqe : q ≠ e := (Finset.mem_erase.mp hqR).1
  have hpe : p ≠ e := (Finset.mem_erase.mp hp).1
  refine ⟨q, ⟨hqe, ?_⟩, ?_⟩
  · intro g hge
    rw [hvq]
    exact hmax g (by simp [R, hge])
  · intro g hg
    apply hmin g
    apply Finset.mem_filter.mpr
    refine ⟨by simp [R, hg.1], ?_⟩
    exact le_antisymm (hmax g (by simp [R, hg.1])) (hg.2 p hpe)

theorem canonical_second_unique
    {v : Valuation} {e : Good} {i : Agent} {g h : Good}
    (hg : CanonicalSecond v e i g) (hh : CanonicalSecond v e i h) : g = h :=
  le_antisymm (hg.2 h hh.1) (hh.2 g hg.1)

noncomputable def second (v : Valuation) (e : Good) (i : Agent) : Good :=
  Classical.choose (exists_canonical_second v e i)

theorem second_spec (v : Valuation) (e : Good) (i : Agent) :
    CanonicalSecond v e i (second v e i) :=
  Classical.choose_spec (exists_canonical_second v e i)

noncomputable def localFloor (v : Valuation) (e : Good) (i : Agent) : ℝ :=
  v i (second v e i)

theorem second_ne (v : Valuation) (e : Good) (i : Agent) :
    second v e i ≠ e :=
  (second_spec v e i).1.1

theorem atom_le_localFloor (v : Valuation) (e : Good)
    (i : Agent) (g : Good) (hg : g ≠ e) :
    v i g ≤ localFloor v e i :=
  (second_spec v e i).1.2 g hg

theorem localFloor_nonnegative
    {v : Valuation} (hn : Nonnegative v) (e : Good) (i : Agent) :
    0 ≤ localFloor v e i :=
  hn i (second v e i)

theorem localFloor_le_favorite
    {v : Valuation} {e : Good} (he : ∀ i, Favorite v i e) (i : Agent) :
    localFloor v e i ≤ v i e :=
  he i (second v e i)

theorem second_price
    {v : Valuation} {e h : Good} {i : Agent}
    (hh : SecondFavorite v e i h) : localFloor v e i = v i h :=
  le_antisymm (hh.2 _ (second_ne v e i))
    (atom_le_localFloor v e i h hh.1)

/-- The endpoint promised to the 3+1 worker. This is a proposition, not a proof. -/
abbrev AllSharedTarget : Prop :=
  ∀ (v : Valuation), Nonnegative v →
    ∀ e : Good, (∀ i, Favorite v i e) → HasCompleteEFX v

/-- No change of physical goods is involved in normalizing the rows. -/
theorem second_favorite_relabel
    {v : Valuation} {e : Good} {p : Agent → Good}
    (hp : ∀ i, SecondFavorite v e i (p i)) (σ : Equiv.Perm Agent) :
    ∀ i, SecondFavorite (fun j g => v (σ j) g) e i (p (σ i)) :=
  fun i => hp (σ i)

theorem value_mono_nonnegative
    {v : Valuation} (hn : Nonnegative v) (i : Agent)
    {S T : Finset Good} (hST : S ⊆ T) :
    value v i S ≤ value v i T := by
  unfold value
  exact Finset.sum_le_sum_of_subset_of_nonneg hST (fun g _ _ => hn i g)

/-- Any physical head of a pure pair is paid by the local floor.
There is no positivity condition on the deleted good. -/
theorem pure_pair_head_le
    {v : Valuation} (hn : Nonnegative v) {e : Good}
    (i : Agent) (S : Finset Good) (heS : e ∉ S)
    (hsize : S.card ≤ 2) (g : Good) (hg : g ∈ S) :
    value v i (S.erase g) ≤ localFloor v e i := by
  have hcard : (S.erase g).card ≤ 1 := by
    rw [Finset.card_erase_of_mem hg]
    omega
  have hcardR : ((S.erase g).card : ℝ) ≤ 1 := by exact_mod_cast hcard
  have hnon := localFloor_nonnegative hn e i
  calc
    value v i (S.erase g) ≤ ∑ _a ∈ S.erase g, localFloor v e i := by
      apply Finset.sum_le_sum
      intro a ha
      apply atom_le_localFloor
      intro hae
      apply heS
      simpa [hae] using Finset.mem_of_mem_erase ha
    _ = ((S.erase g).card : ℝ) * localFloor v e i := by
      simp [nsmul_eq_mul]
    _ ≤ localFloor v e i := by
      simpa using mul_le_mul_of_nonneg_right hcardR hnon

/-- A certificate sufficient for literal EFX with a bare common-favourite row.
The non-bare head bounds quantify over the actual deleted good. -/
theorem literalEFX_of_local_head_bounds
    {v : Valuation} (hn : Nonnegative v) {e : Good}
    {X : Agent → Finset Good} {r : Agent}
    (hbare : X r = {e})
    (hfloor : ∀ i, localFloor v e i ≤ value v i (X i))
    (hhead : ∀ i j, j ≠ r → ∀ g ∈ X j,
      value v i ((X j).erase g) ≤ localFloor v e i) :
    LiteralEFX v X := by
  intro i j g hg
  by_cases hj : j = r
  · subst j
    rw [hbare] at hg
    have hge : g = e := Finset.mem_singleton.mp hg
    subst g
    simpa [hbare] using value_nonnegative v hn i (X i)
  · exact (hhead i j hj g hg).trans (hfloor i)

/-- Complete physical ownership from a disjoint family covering all goods. -/
theorem complete_of_disjoint_cover
    {X : Agent → Finset Good}
    (hdis : ∀ i j, i ≠ j → Disjoint (X i) (X j))
    (hcover : ∀ g, ∃ i, g ∈ X i) :
    Complete X := by
  intro g
  obtain ⟨i, hi⟩ := hcover g
  refine ⟨i, hi, ?_⟩
  intro j hj
  by_contra hji
  exact Finset.disjoint_left.mp (hdis j i hji) hj hi

/-- A zero-valued deletion is included by the original checkpoint definition. -/
theorem literal_zero_deletion
    {v : Valuation} {X : Agent → Finset Good}
    (h : LiteralEFX v X) (i j : Agent) (g : Good)
    (hg : g ∈ X j) (_hzero : v i g = 0) :
    value v i ((X j).erase g) ≤ value v i (X i) :=
  h i j g hg

end Pro4AllShared
