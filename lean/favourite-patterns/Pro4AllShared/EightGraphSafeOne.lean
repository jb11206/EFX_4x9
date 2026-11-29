import Pro4AllShared.EightMovesPairs

/-!
# Exact remaining globally safe zero/one-path circuits

These three statements isolate the zero-length T-crop refund issue in
the opening source-circuit reduction of pinned chapter 2.  They are
**temporary theorem parameters**, not proved completion theorems.

In each case every literal T-mark-plus-free pair is already paid at the
old receipts.  A true T-crop debtor is a different pair source.  A unique
positive whole-packet path ends at a true pair-crop debtor.  Replacing
the free good in the T crop by the zero terminal's omitted pair atom
pays that terminal, but does not by itself pay every other observer's
new triple heads.  This file makes no such inference.

There is no source-count restriction in the two-source circuit field:
a third source may be present outside the circuit.  The other two
fields are the two possible orientations of the three-source circuit.
All goods below are actual physical members and erasures; zero-priced
physical deletions remain included.
-/

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

/-- The exact three unfinished same-route circuit statements.  An
endpoint accepting this record is conditional on these statements. -/
structure SafeZeroOneCompletion : Prop where
  /-- T's crop is paid strictly at the zero pair-source terminal B.
  B's marked pair is paid strictly at K on a positive T-to-K path. -/
  two :
    ∀ {v : Valuation} {e : Good} {f : Agent → ℝ}
      {X : Agent → Finset Good} {r t B K : Agent} {x p m : Good},
    Nonnegative v →
    (∀ i, Favorite v i e) →
    IsLocalFloor v e f →
    EightMaximum v e f X r t x →
    SeedSource v X t →
    B ≠ r → B ≠ t → SeedSource v X B →
    (∀ i a, a ∈ X t → v i a + v i x ≤ value v i (X i)) →
    m ∈ X t →
    value v B (X B) < value v B (insert x ((X t).erase m)) →
    MarkDebt v X x B K p →
    Relation.TransGen (StrictWholeEnvy v X) t K →
    HasCompleteEFX v
  /-- T's crop goes to D, D's marked pair goes to B, and B's
  marked pair goes to bare r on the unique positive T-to-r path. -/
  threeTPath :
    ∀ {v : Valuation} {e : Good} {f : Agent → ℝ}
      {X : Agent → Finset Good} {r t B D : Agent} {x p q m : Good},
    Nonnegative v →
    (∀ i, Favorite v i e) →
    IsLocalFloor v e f →
    EightMaximum v e f X r t x →
    SeedSource v X t →
    B ≠ r → B ≠ t → D ≠ r → D ≠ t → B ≠ D →
    SeedSource v X B → SeedSource v X D →
    (∀ i a, a ∈ X t → v i a + v i x ≤ value v i (X i)) →
    m ∈ X t →
    value v D (X D) < value v D (insert x ((X t).erase m)) →
    MarkDebt v X x D B q →
    MarkDebt v X x B r p →
    Relation.TransGen (StrictWholeEnvy v X) t r →
    HasCompleteEFX v
  /-- T's crop goes to D, D's marked pair goes to bare r on a
  positive B-to-r path, and B's marked pair goes to zero terminal T. -/
  threePairPath :
    ∀ {v : Valuation} {e : Good} {f : Agent → ℝ}
      {X : Agent → Finset Good} {r t B D : Agent} {x p q m : Good},
    Nonnegative v →
    (∀ i, Favorite v i e) →
    IsLocalFloor v e f →
    EightMaximum v e f X r t x →
    SeedSource v X t →
    B ≠ r → B ≠ t → D ≠ r → D ≠ t → B ≠ D →
    SeedSource v X B → SeedSource v X D →
    (∀ i a, a ∈ X t → v i a + v i x ≤ value v i (X i)) →
    m ∈ X t →
    value v D (X D) < value v D (insert x ((X t).erase m)) →
    MarkDebt v X x D r q →
    MarkDebt v X x B t p →
    Relation.TransGen (StrictWholeEnvy v X) B r →
    HasCompleteEFX v

/-- Original-physical adapter for the two-vertex zero/one circuit.
This endpoint is conditional on the explicitly supplied record. -/
theorem EightMaximum.complete_of_safe_zero_one
    (finish : SafeZeroOneCompletion)
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B K : Agent} {x p m : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e)
    (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x)
    (hT : SeedSource v X t)
    (hBr : B ≠ r) (hBt : B ≠ t) (hB : SeedSource v X B)
    (hmixed : ∀ i a, a ∈ X t → v i a + v i x ≤ value v i (X i))
    (hmT : m ∈ X t)
    (hcrop : value v B (X B) < value v B (insert x ((X t).erase m)))
    (hpair : MarkDebt v X x B K p)
    (hpath : Relation.TransGen (StrictWholeEnvy v X) t K) :
    HasCompleteEFX v :=
  finish.two hn he hf hm hT hBr hBt hB hmixed hmT hcrop hpair hpath

/-- Original-physical adapter when T supplies the unique positive path
in the three-vertex circuit.  Conditional on the explicit record. -/
theorem EightMaximum.complete_of_safe_zero_one_three_t_path
    (finish : SafeZeroOneCompletion)
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B D : Agent} {x p q m : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e)
    (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x)
    (hT : SeedSource v X t)
    (hBr : B ≠ r) (hBt : B ≠ t) (hDr : D ≠ r) (hDt : D ≠ t) (hBD : B ≠ D)
    (hB : SeedSource v X B) (hD : SeedSource v X D)
    (hmixed : ∀ i a, a ∈ X t → v i a + v i x ≤ value v i (X i))
    (hmT : m ∈ X t)
    (hcrop : value v D (X D) < value v D (insert x ((X t).erase m)))
    (hDB : MarkDebt v X x D B q)
    (hBrDebt : MarkDebt v X x B r p)
    (hpath : Relation.TransGen (StrictWholeEnvy v X) t r) :
    HasCompleteEFX v :=
  finish.threeTPath hn he hf hm hT hBr hBt hDr hDt hBD hB hD
    hmixed hmT hcrop hDB hBrDebt hpath

/-- Original-physical adapter when a pair source supplies the unique
positive path in the three-vertex circuit.  Conditional on the record. -/
theorem EightMaximum.complete_of_safe_zero_one_three_pair_path
    (finish : SafeZeroOneCompletion)
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B D : Agent} {x p q m : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e)
    (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x)
    (hT : SeedSource v X t)
    (hBr : B ≠ r) (hBt : B ≠ t) (hDr : D ≠ r) (hDt : D ≠ t) (hBD : B ≠ D)
    (hB : SeedSource v X B) (hD : SeedSource v X D)
    (hmixed : ∀ i a, a ∈ X t → v i a + v i x ≤ value v i (X i))
    (hmT : m ∈ X t)
    (hcrop : value v D (X D) < value v D (insert x ((X t).erase m)))
    (hDrDebt : MarkDebt v X x D r q)
    (hBtDebt : MarkDebt v X x B t p)
    (hpath : Relation.TransGen (StrictWholeEnvy v X) B r) :
    HasCompleteEFX v :=
  finish.threePairPath hn he hf hm hT hBr hBt hDr hDt hBD hB hD
    hmixed hmT hcrop hDrDebt hBtDebt hpath

end Pro4AllShared
