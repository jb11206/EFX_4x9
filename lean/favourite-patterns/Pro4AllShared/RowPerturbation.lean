import EFXFourThird.Core

/-!
# One-row uniform perturbation for the all-shared second-favourite router

UNCHECKED SOURCE: no Lean runtime was available in the writing session.
The proof uses the pinned Foundation's literal physical-deletion definition.
Every atom of the designated row is increased, including e, h, and g.
The other rows are unchanged. No positivity condition is imposed on a
deleted physical good.
-/

namespace Pro4AllShared

open EFXFourThird
open EFXThirdMethod.Foundation

/-- A positive uniform minimum over a finite family of positive margins. -/
private theorem row_finite_positive_minimum {A : Type*} [Finite A]
    (f : A → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ f i := by
  classical
  let : Fintype A := Fintype.ofFinite A
  by_cases h : Nonempty A
  · obtain ⟨j, _, hj⟩ := Finset.exists_min_image (Finset.univ : Finset A) f
        ⟨Classical.choice h, Finset.mem_univ _⟩
    exact ⟨f j, hf j, fun i => hj i (Finset.mem_univ i)⟩
  · exact ⟨1, by norm_num, fun i => False.elim (h ⟨i⟩)⟩

/-- Add the same amount to every physical atom of exactly one row. -/
def liftRow (v : Valuation) (o : Agent) (ε : ℝ) : Valuation :=
  fun i g => v i g + if i = o then ε else 0

@[simp] theorem liftRow_self
    (v : Valuation) (o : Agent) (ε : ℝ) (g : Good) :
    liftRow v o ε o g = v o g + ε := by
  simp [liftRow]

theorem liftRow_other
    (v : Valuation) (o : Agent) (ε : ℝ) (i : Agent) (g : Good)
    (hi : i ≠ o) :
    liftRow v o ε i g = v i g := by
  simp [liftRow, hi]

theorem liftRow_nonnegative
    {v : Valuation} {o : Agent} {ε : ℝ}
    (hn : Nonnegative v) (hε : 0 ≤ ε) :
    Nonnegative (liftRow v o ε) := by
  intro i g
  unfold liftRow
  split
  · exact add_nonneg (hn i g) hε
  · simpa using hn i g

/-- Every atom comparison is unchanged, including equality cases. -/
@[simp] theorem liftRow_atom_le_iff
    (v : Valuation) (o : Agent) (ε : ℝ) (i : Agent) (g h : Good) :
    liftRow v o ε i g ≤ liftRow v o ε i h ↔ v i g ≤ v i h := by
  simp only [liftRow, add_le_add_iff_right]

@[simp] theorem liftRow_atom_lt_iff
    (v : Valuation) (o : Agent) (ε : ℝ) (i : Agent) (g h : Good) :
    liftRow v o ε i g < liftRow v o ε i h ↔ v i g < v i h := by
  simp only [liftRow, add_lt_add_iff_right]

@[simp] theorem liftRow_atom_eq_iff
    (v : Valuation) (o : Agent) (ε : ℝ) (i : Agent) (g h : Good) :
    liftRow v o ε i g = liftRow v o ε i h ↔ v i g = v i h := by
  dsimp [liftRow]
  constructor <;> intro hgh <;> linarith

@[simp] theorem liftRow_favorite_iff
    (v : Valuation) (o : Agent) (ε : ℝ) (i : Agent) (g : Good) :
    Favorite (liftRow v o ε) i g ↔ Favorite v i g := by
  simp only [Favorite, liftRow_atom_le_iff]

/-- The checkpoint's first maximizing physical label is unchanged. -/
theorem liftRow_canonical_iff
    (v : Valuation) (o : Agent) (ε : ℝ) (i : Agent) (g : Good) :
    Canonical (liftRow v o ε) i g ↔ Canonical v i g := by
  simp only [Canonical, liftRow_favorite_iff]

/-- Maximality on any fixed physical remainder is unchanged as well. -/
theorem liftRow_restricted_max_iff
    (v : Valuation) (o : Agent) (ε : ℝ) (i : Agent)
    (S : Finset Good) (g : Good) :
    (∀ t ∈ S, liftRow v o ε i t ≤ liftRow v o ε i g) ↔
      (∀ t ∈ S, v i t ≤ v i g) := by
  simp only [liftRow_atom_le_iff]

theorem liftRow_bundle
    (v : Valuation) (o : Agent) (ε : ℝ) (i : Agent) (S : Finset Good) :
    value (liftRow v o ε) i S =
      value v i S + if i = o then (S.card : ℝ) * ε else 0 := by
  classical
  unfold liftRow value
  rw [Finset.sum_add_distrib]
  by_cases hi : i = o
  · simp [hi, nsmul_eq_mul]
  · simp [hi]

@[simp] theorem liftRow_bundle_self
    (v : Valuation) (o : Agent) (ε : ℝ) (S : Finset Good) :
    value (liftRow v o ε) o S =
      value v o S + (S.card : ℝ) * ε := by
  simp [liftRow_bundle]

theorem liftRow_bundle_other
    (v : Valuation) (o : Agent) (ε : ℝ) (i : Agent) (S : Finset Good)
    (hi : i ≠ o) :
    value (liftRow v o ε) i S = value v i S := by
  simp [liftRow_bundle, hi]

theorem value_le_liftRow
    (v : Valuation) (o : Agent) (ε : ℝ) (i : Agent) (S : Finset Good)
    (hε : 0 ≤ ε) :
    value v i S ≤ value (liftRow v o ε) i S := by
  rw [liftRow_bundle]
  split
  · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hε)
  · simp

/-- Nine physical goods give a uniform error bound for every bundle,
including a bundle obtained by deleting a zero-priced good. -/
theorem liftRow_value_le
    (v : Valuation) (o : Agent) (ε : ℝ) (i : Agent) (S : Finset Good)
    (hε : 0 ≤ ε) :
    value (liftRow v o ε) i S ≤ value v i S + 9 * ε := by
  have hcNat : S.card ≤ 9 := by
    simpa using Finset.card_le_univ S
  have hc : (S.card : ℝ) ≤ 9 := by exact_mod_cast hcNat
  rw [liftRow_bundle]
  split
  · linarith only [mul_le_mul_of_nonneg_right hc hε]
  · have h9 : 0 ≤ (9 : ℝ) * ε := mul_nonneg (by norm_num) hε
    linarith

theorem liftRow_bundle_bounds
    (v : Valuation) (o : Agent) (ε : ℝ) (i : Agent) (S : Finset Good)
    (hε : 0 ≤ ε) :
    value v i S ≤ value (liftRow v o ε) i S ∧
      value (liftRow v o ε) i S ≤ value v i S + 9 * ε :=
  ⟨value_le_liftRow v o ε i S hε, liftRow_value_le v o ε i S hε⟩

/-- A formerly weak paid packet of at least two physical goods becomes
strictly paid. This statement allows zero-priced atoms and arbitrary ties. -/
theorem liftRow_weak_paid_strict
    {v : Valuation} {o : Agent} {ε : ℝ} {g : Good} {S : Finset Good}
    (hε : 0 < ε) (hcNat : 2 ≤ S.card)
    (hp : v o g ≤ value v o S) :
    liftRow v o ε o g < value (liftRow v o ε) o S := by
  have hc : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcNat
  have hm := mul_le_mul_of_nonneg_right hc hε.le
  rw [liftRow_self, liftRow_bundle_self]
  linarith

/-- One positive tolerance preserves every originally strict deficit,
uniformly over every physical floor label and every physical packet.
No nonnegativity or exclusion assumption is needed for this finite statement. -/
theorem liftRow_stable_deficits
    (v : Valuation) (o : Agent) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε, 0 ≤ ε → ε < δ →
      ∀ (g : Good) (S : Finset Good),
        value v o S < v o g →
          value (liftRow v o ε) o S < liftRow v o ε o g := by
  classical
  let B : Type := Good × Finset Good
  let gap (b : B) : ℝ :=
    if value v o b.2 < v o b.1 then v o b.1 - value v o b.2 else 1
  have hpos (b : B) : 0 < gap b := by
    unfold gap
    split <;> linarith
  obtain ⟨η, hη, hmin⟩ := row_finite_positive_minimum gap hpos
  refine ⟨η / 10, by linarith, ?_⟩
  intro ε hε heη g S hS
  have hg := hmin (g, S)
  change η ≤ (if value v o S < v o g then v o g - value v o S else 1) at hg
  rw [if_pos hS] at hg
  have hcNat : S.card ≤ 9 := by
    simpa using Finset.card_le_univ S
  have hc : (S.card : ℝ) ≤ 9 := by exact_mod_cast hcNat
  have hm := mul_le_mul_of_nonneg_right hc hε
  rw [liftRow_bundle_self, liftRow_self]
  linarith

/-- No originally deficient packet becomes strictly paid under a sufficiently
small positive lift. The tolerance covers all packet sizes at once. -/
theorem liftRow_no_new_paid_sets
    (v : Valuation) (o : Agent) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε, 0 ≤ ε → ε < δ →
      ∀ (g : Good) (S : Finset Good),
        liftRow v o ε o g < value (liftRow v o ε) o S →
          v o g ≤ value v o S := by
  obtain ⟨δ, hδ, hs⟩ := liftRow_stable_deficits v o
  refine ⟨δ, hδ, ?_⟩
  intro ε hε heδ g S hp
  by_contra! hdef
  have hstay := hs ε hε heδ g S hdef
  exact (not_lt_of_ge hstay.le) hp

/-- The strict paid packets of size at least two after a sufficiently small
row lift are exactly the original weak paid packets. In particular this
applies simultaneously to the two- and three-good packets in the hand proof. -/
theorem liftRow_stable_paid_support
    (v : Valuation) (o : Agent) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε, 0 < ε → ε < δ →
      ∀ (g : Good) (S : Finset Good), 2 ≤ S.card →
        (liftRow v o ε o g < value (liftRow v o ε) o S ↔
          v o g ≤ value v o S) := by
  obtain ⟨δ, hδ, hs⟩ := liftRow_no_new_paid_sets v o
  refine ⟨δ, hδ, ?_⟩
  intro ε hε heδ g S hS
  exact ⟨hs ε hε.le heδ g S, liftRow_weak_paid_strict hε hS⟩

/-- Finite-limit recovery for the exact literal EFX definition. If complete
EFX allocations exist for every sufficiently small one-row lift, then one
exists at the original values. All physical deletion heads participate in
the finite margin argument, including deletion of a zero-valued good. -/
theorem complete_efx_of_small_row_lifts
    (v : Valuation) (o : Agent) (δ : ℝ) (hδ : 0 < δ)
    (h : ∀ ε, 0 < ε → ε < δ → HasCompleteEFX (liftRow v o ε)) :
    HasCompleteEFX v := by
  classical
  by_contra hn
  let A := {X : Agent → Finset Good // Complete X}
  have hd : ∀ X : A, ∃ i j a, a ∈ X.val j ∧
      value v i (X.val i) < value v i ((X.val j).erase a) := by
    intro X
    by_contra hh
    apply hn
    refine ⟨X.val, X.property, ?_⟩
    intro i j a ha
    by_contra! hf
    exact hh ⟨i, j, a, ha, hf⟩
  choose i j a hmem hveto using hd
  let gap (X : A) : ℝ :=
    value v (i X) ((X.val (j X)).erase (a X)) - value v (i X) (X.val (i X))
  have hpos (X : A) : 0 < gap X := sub_pos.mpr (hveto X)
  obtain ⟨η, hη, hmin⟩ := row_finite_positive_minimum gap hpos
  let ε := min (δ / 2) (η / 20)
  have he : 0 < ε := lt_min (by linarith) (by linarith)
  have heδ : ε < δ := (min_le_left _ _).trans_lt (by linarith)
  have heη : 9 * ε < η := by
    have hb : ε ≤ η / 20 := min_le_right _ _
    linarith
  obtain ⟨X, hX, hE⟩ := h ε he heδ
  let Z : A := ⟨X, hX⟩
  have hpay := hE (i Z) (j Z) (a Z) (hmem Z)
  have hhead := value_le_liftRow v o ε (i Z) ((X (j Z)).erase (a Z)) he.le
  have hown := liftRow_value_le v o ε (i Z) (X (i Z)) he.le
  have hre : gap Z ≤ 9 * ε := by
    change value v (i Z) ((X (j Z)).erase (a Z)) -
      value v (i Z) (X (i Z)) ≤ 9 * ε
    linarith
  exact (not_lt_of_ge ((hmin Z).trans hre)) heη

end Pro4AllShared
