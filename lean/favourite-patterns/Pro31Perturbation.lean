import EFXFourThird.RoleNormal

/-!
# Positive strict-peak reduction for the pinned three-against-one route

The physical favorite profile is selected once by `EFXFourThird.Canonical`,
using the checkpoint's fixed `Fin 9` order. The perturbation makes that very
profile strict; it does not select a different tied favorite.

Every EFX comparison below is `EFXThirdMethod.Foundation.LiteralEFX`. In
particular, the finite-margin argument includes deletions of goods whose
original price is zero. No topological endpoint or alternate EFX theorem
is imported.

STATUS: source prepared against the pinned checkpoint; locally unchecked.
-/

namespace Pro31ThreeAgainstOne

open EFXThirdMethod.Foundation EFXFourThird

/-- A positive minimum over a finite family, including the empty family. -/
private theorem finite_positive_minimum31 {A : Type*} [Finite A]
    (f : A → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ f i := by
  classical
  let : Fintype A := Fintype.ofFinite A
  by_cases h : Nonempty A
  · obtain ⟨j, _, hj⟩ := Finset.exists_min_image (Finset.univ : Finset A) f
        ⟨Classical.choice h, Finset.mem_univ _⟩
    exact ⟨f j, hf j, fun i => hj i (Finset.mem_univ i)⟩
  · exact ⟨1, by norm_num, fun i => False.elim (h ⟨i⟩)⟩

/-- Add ε to every physical price and one further ε to the chosen favorite. -/
def positivePeakLift (v : Valuation) (p : Agent → Good) (ε : ℝ) : Valuation :=
  fun i g => v i g + ε + if g = p i then ε else 0

theorem positivePeakLift_positive
    {v : Valuation} {p : Agent → Good} {ε : ℝ}
    (hn : Nonnegative v) (hε : 0 < ε) :
    ∀ i g, 0 < positivePeakLift v p ε i g := by
  intro i g
  have h := hn i g
  unfold positivePeakLift
  split <;> linarith

theorem positivePeakLift_strict
    {v : Valuation} {p : Agent → Good} {ε : ℝ}
    (hp : ∀ i, Favorite v i (p i)) (hε : 0 < ε) :
    ∀ i g, g ≠ p i →
      positivePeakLift v p ε i g < positivePeakLift v p ε i (p i) := by
  intro i g hg
  have h := hp i g
  simp [positivePeakLift, hg]
  linarith

/-- The original physical choice is also canonical after perturbation. -/
theorem positivePeakLift_canonical
    {v : Valuation} {p : Agent → Good} {ε : ℝ}
    (hp : ∀ i, Favorite v i (p i)) (hε : 0 < ε) :
    ∀ i, Canonical (positivePeakLift v p ε) i (p i) := by
  have hs := positivePeakLift_strict hp hε
  intro i
  constructor
  · intro g
    by_cases hg : g = p i
    · simp only [hg, le_refl]
    · exact (hs i g hg).le
  · intro g hg
    by_cases he : g = p i
    · exact le_of_eq he.symm
    · exact False.elim ((not_lt_of_ge (hg (p i))) (hs i g he))

theorem positivePeakLift_bundle
    (v : Valuation) (p : Agent → Good) (ε : ℝ)
    (i : Agent) (T : Finset Good) :
    value (positivePeakLift v p ε) i T =
      value v i T + (T.card : ℝ) * ε + if p i ∈ T then ε else 0 := by
  classical
  unfold positivePeakLift value
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.sum_ite_eq']

/-- A uniform finite bound on the change of every physical bundle. -/
theorem positivePeakLift_bundle_bounds
    (v : Valuation) (p : Agent → Good) (ε : ℝ) (hε : 0 ≤ ε)
    (i : Agent) (T : Finset Good) :
    value v i T ≤ value (positivePeakLift v p ε) i T ∧
      value (positivePeakLift v p ε) i T ≤ value v i T + 10 * ε := by
  have hcNat : T.card ≤ 9 := by
    simpa using Finset.card_le_card (Finset.subset_univ T)
  have hc : (T.card : ℝ) ≤ 9 := by exact_mod_cast hcNat
  have hz : (0 : ℝ) ≤ (T.card : ℝ) := by positivity
  have hmul0 : 0 ≤ (T.card : ℝ) * ε := mul_nonneg hz hε
  have hmul9 : (T.card : ℝ) * ε ≤ 9 * ε :=
    mul_le_mul_of_nonneg_right hc hε
  by_cases hT : p i ∈ T
  · simp only [positivePeakLift_bundle, if_pos hT]
    constructor <;> linarith
  · simp only [positivePeakLift_bundle, if_neg hT]
    constructor <;> linarith

/-- Exact finite-limit recovery for the physical EFX inequalities.

If no original allocation worked, select an actual failed physical deletion
in each complete allocation. There are finitely many complete allocations,
so their strict failure margins have a positive common lower bound. A lift
smaller than one twentieth of that bound cannot repair any selected failure.
-/
theorem complete_of_positivePeakLifts
    (v : Valuation) (p : Agent → Good)
    (h : ∀ ε : ℝ, 0 < ε → HasCompleteEFX (positivePeakLift v p ε)) :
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
  let gap (X : A) : ℝ := value v (i X) ((X.val (j X)).erase (a X))
    - value v (i X) (X.val (i X))
  have hpos (X : A) : 0 < gap X := sub_pos.mpr (hveto X)
  obtain ⟨η, hη, hmin⟩ := finite_positive_minimum31 gap hpos
  let ε := η / 20
  have he : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨X, hX, hE⟩ := h ε he
  let Z : A := ⟨X, hX⟩
  have hpay := hE (i Z) (j Z) (a Z) (hmem Z)
  have hhead := (positivePeakLift_bundle_bounds v p ε he.le (i Z)
    ((X (j Z)).erase (a Z))).1
  have hown := (positivePeakLift_bundle_bounds v p ε he.le (i Z) (X (i Z))).2
  have hgap : gap Z ≤ 10 * ε := by
    dsimp [gap, Z]
    change value v (i Z) ((X (j Z)).erase (a Z)) -
      value v (i Z) (X (i Z)) ≤ 10 * ε
    linarith
  have hsmall : 10 * ε < η := by dsimp [ε]; linarith
  exact (not_lt_of_ge ((hmin Z).trans hgap)) hsmall

/-- Exact input to the positive strict custody proof. This is an interface
used by the reduction, not an axiom or an assertion that the case is proved. -/
abbrev PositiveStrict31Endpoint : Prop :=
  ∀ (v : Valuation) (x y : Good), x ≠ y →
    (∀ i g, 0 < v i g) →
    (∀ i g, g ≠ (![x, x, x, y] : Agent → Good) i →
      v i g < v i ((![x, x, x, y] : Agent → Good) i)) →
    HasCompleteEFX v

theorem reduce_normalized_to_positive_strict
    (strict_case : PositiveStrict31Endpoint)
    (v : Valuation) (x y : Good) (hxy : x ≠ y)
    (hn : Nonnegative v)
    (hp : ∀ i, Favorite v i ((![x, x, x, y] : Agent → Good) i)) :
    HasCompleteEFX v := by
  let p : Agent → Good := ![x, x, x, y]
  apply complete_of_positivePeakLifts v p
  intro ε hε
  exact strict_case (positivePeakLift v p ε) x y hxy
    (positivePeakLift_positive hn hε) (positivePeakLift_strict hp hε)

/-- The complete fixed-order 3+1 router, conditional only on its displayed
positive strict case input. A final endpoint must supply that input. -/
theorem complete_canonical_triple_fiber
    (strict_case : PositiveStrict31Endpoint)
    (v : Valuation) (p : Agent → Good)
    (hn : Nonnegative v) (hp : ∀ i, Canonical v i (p i))
    (ht : hasTripleFiber p) : HasCompleteEFX v := by
  obtain ⟨e, x, y, hxy, he⟩ := normalize_triple_fiber p ht
  apply unpermute_rows_complete_efx e
  apply reduce_normalized_to_positive_strict strict_case
    (fun i g => v (e i) g) x y hxy
  · intro i g
    exact hn (e i) g
  · intro i
    have hpi := congrFun he i
    rw [← hpi]
    exact (hp (e i)).1

end Pro31ThreeAgainstOne
