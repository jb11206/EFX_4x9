import Pro211HigherCap.NativePaddedRoute

/-!
# Weak reverse native gap, including insufficient C spares

Pinned routes:
* three-anchors-weak-d-upper-reverse-complete.md;
* the final three paragraphs of
  three-anchors-weak-d-ordinary-one-atom-gap-complete.md.

The internal coordinates are k=5, g=6, r=7, s=8. The exported rank-band
theorem swaps 5 and 6 back to g=5, k=6, r=7, s=8. Every terminal recut
is a complete physical allocation with all literal deletions checked.
No unfinished endpoint parameter is used in any exported theorem.

Literal deletion checks in Lean 4.36.0 and Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
-/

namespace Pro211HigherCap
open EFXFourThird EFXThirdMethod.Foundation

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The ordinary-gap correction when neither spare pays C's surcharge.
This statement requires no B purchase premise. -/
theorem native_weak_reverse_spare_failure_complete
    {v : Valuation} (h : NativeNumeric v)
    (ordinary : ∀ t : Good, 5 ≤ t.val → v 2 2 + v 2 t ≤ v 2 1)
    (r87 : v 3 8 ≤ v 3 7) (r75 : v 3 7 ≤ v 3 5)
    (kG : v 3 5 ≤ v 3 6)
    (weak : v 3 3 + v 3 4 - v 3 2 < v 3 6)
    (hi : v 3 6 - (v 3 3 + v 3 4 - v 3 2) < v 3 5 - v 3 7)
    (paid : v 2 1 < v 2 2 + v 2 7 + v 2 8)
    (spare5 : v 2 1 + v 2 5 < v 2 2 + v 2 7 + v 2 8)
    (spare6 : v 2 1 + v 2 6 < v 2 2 + v 2 7 + v 2 8) :
    HasCompleteEFX v := by
  classical
  native_numeric_facts h
  native_ordinary_facts ordinary
  have reserve : v 3 7 < v 3 3 + v 3 4 - v 3 2 := by linarith
  by_cases a5 : v 0 0 < v 0 1 + v 0 5
  · native_padded_allocation h using
      (![{1,5}, {0,6}, {2,7,8}, {3,4}] : Agent → Finset Good)
  by_cases a6 : v 0 0 < v 0 1 + v 0 6
  · native_padded_allocation h using
      (![{1,6}, {0,5}, {2,7,8}, {3,4}] : Agent → Finset Good)
  by_cases dYG : v 3 1 + v 3 6 ≤ v 3 3 + v 3 4
  · by_cases choice : v 1 2 + v 1 7 + v 1 8 ≤ v 1 1 + v 1 5 + v 1 6
    · native_padded_allocation h using
        (![{0}, {1,5,6}, {2,7,8}, {3,4}] : Agent → Finset Good)
    · native_padded_allocation h using
        (![{0}, {2,7,8}, {1,5,6}, {3,4}] : Agent → Finset Good)
  let budget := max (v 1 1+v 1 6) (v 1 3+v 1 4+v 1 5)
  have bg : v 1 1+v 1 6≤budget := le_max_left _ _
  have bp : v 1 3+v 1 4+v 1 5≤budget := le_max_right _ _
  by_cases covers : v 1 2+v 1 7≤budget ∧ v 1 2+v 1 8≤budget ∧ v 1 7+v 1 8≤budget
  · rcases covers with ⟨zr,zs,rs⟩
    by_cases choose : v 1 3+v 1 4+v 1 5≤v 1 1+v 1 6
    · have e : budget=v 1 1+v 1 6 := max_eq_left choose
      rw [e] at zr zs rs
      native_padded_allocation h using
        (![{0}, {1,6}, {2,7,8}, {3,4,5}] : Agent → Finset Good)
    · have e : budget=v 1 3+v 1 4+v 1 5 := max_eq_right (lt_of_not_ge choose).le
      rw [e] at zr zs rs
      native_padded_allocation h using
        (![{0}, {3,4,5}, {2,7,8}, {1,6}] : Agent → Finset Good)
  · have whole : budget ≤ v 1 2+v 1 7+v 1 8 := by
      rcases not_and_or.mp covers with nr|other
      · linarith only [lt_of_not_ge nr,h.nonnegative 1 8]
      rcases not_and_or.mp other with ns|rs
      · linarith only [lt_of_not_ge ns,h.nonnegative 1 7]
      · linarith only [lt_of_not_ge rs,h.nonnegative 1 2]
    have a := bg.trans whole
    have b := bp.trans whole
    native_padded_allocation h using
      (![{0}, {2,7,8}, {1,6}, {3,4,5}] : Agent → Finset Good)

/-- The simultaneous mixed C-head, B tariff and D transfer veto, with
physical T=z+r+s. Only the weak ordinary C atom guards are required. -/
theorem native_weak_reverse_mixed_complete
    {v : Valuation} (h : NativeNumeric v)
    (ordinary : ∀ t : Good, 5 ≤ t.val → v 2 2 + v 2 t ≤ v 2 1)
    (r87 : v 3 8 ≤ v 3 7) (r75 : v 3 7 ≤ v 3 5)
    (kG : v 3 5 ≤ v 3 6)
    (weak : v 3 3 + v 3 4 - v 3 2 < v 3 6)
    (hi : v 3 6 - (v 3 3 + v 3 4 - v 3 2) < v 3 5 - v 3 7)
    (aGuard : ∀ t ∈ ({2,6,7,8} : Finset Good),
      value v 0 (({2,6,7,8} : Finset Good).erase t) ≤ v 0 0)
    (paid : v 2 1 < v 2 2 + v 2 7 + v 2 8)
    (failed : max (v 1 2 + v 1 7 + v 1 8) (v 1 1 + v 1 6) <
      max (v 1 3 + v 1 4) (max (v 1 3 + v 1 5) (v 1 4 + v 1 5))) :
    HasCompleteEFX v := by
  classical
  native_numeric_facts h
  native_ordinary_facts ordinary
  have reserve : v 3 7 < v 3 3 + v 3 4 - v 3 2 := by linarith
  have a2 : v 0 6 + v 0 7 + v 0 8 ≤ v 0 0 := by
    have er : ({2,6,7,8}:Finset Good).erase 2=({6,7,8}:Finset Good) := by decide
    simpa [er,value,add_assoc] using aGuard 2 (by decide)
  have a6 : v 0 2 + v 0 7 + v 0 8 ≤ v 0 0 := by
    have er : ({2,6,7,8}:Finset Good).erase 6=({2,7,8}:Finset Good) := by decide
    simpa [er,value,add_assoc] using aGuard 6 (by decide)
  have a7 : v 0 2 + v 0 6 + v 0 8 ≤ v 0 0 := by
    have er : ({2,6,7,8}:Finset Good).erase 7=({2,6,8}:Finset Good) := by decide
    simpa [er,value,add_assoc] using aGuard 7 (by decide)
  have a8 : v 0 2 + v 0 6 + v 0 7 ≤ v 0 0 := by
    have er : ({2,6,7,8}:Finset Good).erase 8=({2,6,7}:Finset Good) := by decide
    simpa [er,value,add_assoc] using aGuard 8 (by decide)
  by_cases raw : max (v 1 3 + v 1 5) (v 1 4 + v 1 5) ≤ v 1 3 + v 1 4
  · rw [max_eq_left raw] at failed
    have bT : v 1 2 + v 1 7 + v 1 8 < v 1 3 + v 1 4 :=
      (le_max_left _ _).trans_lt failed
    have bYG : v 1 1 + v 1 6 < v 1 3 + v 1 4 :=
      (le_max_right _ _).trans_lt failed
    have k3 : v 1 5 ≤ v 1 3 := by
      have bound := (le_max_right (v 1 3 + v 1 5) (v 1 4 + v 1 5)).trans raw
      linarith
    have k4 : v 1 5 ≤ v 1 4 := by
      have bound := (le_max_left (v 1 3 + v 1 5) (v 1 4 + v 1 5)).trans raw
      linarith
    have g3 : v 1 6 ≤ v 1 3 := by linarith
    have g4 : v 1 6 ≤ v 1 4 := by linarith
    have bFloor : v 1 1 < v 1 3 + v 1 4 := by linarith
    by_cases cOrder : v 2 6 ≤ v 2 5
    · by_cases spare : v 2 2 + v 2 7 + v 2 8 ≤ v 2 1 + v 2 5
      · -- m=k. The old A guard already buys every head of T+g.
        by_cases b2 : v 1 3 + v 1 4 < v 1 6 + v 1 7 + v 1 8
        · native_padded_allocation h using
            (![{0}, {6,7,8}, {1,2}, {3,4,5}] : Agent → Finset Good)
        by_cases b7 : v 1 3 + v 1 4 < v 1 2 + v 1 6 + v 1 8
        · native_padded_allocation h using
            (![{0}, {2,6,8}, {1,7}, {3,4,5}] : Agent → Finset Good)
        by_cases b8 : v 1 3 + v 1 4 < v 1 2 + v 1 6 + v 1 7
        · native_padded_allocation h using
            (![{0}, {2,6,7}, {1,8}, {3,4,5}] : Agent → Finset Good)
        native_padded_allocation h using
          (![{0}, {3,4}, {1,5}, {2,6,7,8}] : Agent → Finset Good)
      · exact native_weak_reverse_spare_failure_complete h ordinary r87 r75 kG weak hi paid
          (lt_of_not_ge spare) (by linarith)
    · by_cases spare : v 2 2 + v 2 7 + v 2 8 ≤ v 2 1 + v 2 6
      · -- m=g. Spend an actual A debt first, then an actual B debt.
        by_cases a2x : v 0 0 < v 0 5 + v 0 7 + v 0 8
        · native_padded_allocation h using
            (![{5,7,8}, {0}, {1,2}, {3,4,6}] : Agent → Finset Good)
        by_cases a7x : v 0 0 < v 0 2 + v 0 5 + v 0 8
        · native_padded_allocation h using
            (![{2,5,8}, {0}, {1,7}, {3,4,6}] : Agent → Finset Good)
        by_cases a8x : v 0 0 < v 0 2 + v 0 5 + v 0 7
        · native_padded_allocation h using
            (![{2,5,7}, {0}, {1,8}, {3,4,6}] : Agent → Finset Good)
        by_cases b2 : v 1 3 + v 1 4 < v 1 5 + v 1 7 + v 1 8
        · native_padded_allocation h using
            (![{0}, {5,7,8}, {1,2}, {3,4,6}] : Agent → Finset Good)
        by_cases b7 : v 1 3 + v 1 4 < v 1 2 + v 1 5 + v 1 8
        · native_padded_allocation h using
            (![{0}, {2,5,8}, {1,7}, {3,4,6}] : Agent → Finset Good)
        by_cases b8 : v 1 3 + v 1 4 < v 1 2 + v 1 5 + v 1 7
        · native_padded_allocation h using
            (![{0}, {2,5,7}, {1,8}, {3,4,6}] : Agent → Finset Good)
        native_padded_allocation h using
          (![{0}, {3,4}, {1,6}, {2,5,7,8}] : Agent → Finset Good)
      · exact native_weak_reverse_spare_failure_complete h ordinary r87 r75 kG weak hi paid
          (by linarith) (lt_of_not_ge spare)
  · have rawLt : v 1 3+v 1 4≤max (v 1 3+v 1 5) (v 1 4+v 1 5) := (lt_of_not_ge raw).le
    rw [max_eq_right rawLt] at failed
    have up : max (v 1 3+v 1 5) (v 1 4+v 1 5)≤v 1 1+v 1 5 := by
      apply max_le <;> linarith only [h.b_pure 3 (by decide),h.b_pure 4 (by decide)]
    have bT := (le_max_left (v 1 2+v 1 7+v 1 8) (v 1 1+v 1 6)).trans_lt (failed.trans_le up)
    have bYG := (le_max_right (v 1 2+v 1 7+v 1 8) (v 1 1+v 1 6)).trans_lt (failed.trans_le up)
    have bBook := rawLt.trans up
    native_padded_allocation h using
      (![{0}, {1,5}, {2,7,8}, {3,4,6}] : Agent → Finset Good)

/-- The reverse scalar cut in k=5,g=6 coordinates. The transfer veto
excludes physical omissions r and s, leaving exactly T=z+r+s. -/
theorem native_weak_reverse_fixed_complete
    {v : Valuation} (h : NativeNumeric v)
    (ordinary : ∀ t : Good, 5 ≤ t.val → v 2 2 + v 2 t ≤ v 2 1)
    (r87 : v 3 8 ≤ v 3 7) (r75 : v 3 7 ≤ v 3 5)
    (kG : v 3 5 ≤ v 3 6)
    (weak : v 3 3 + v 3 4 - v 3 2 < v 3 6)
    (hi : v 3 6 - (v 3 3 + v 3 4 - v 3 2) < v 3 5 - v 3 7) :
    HasCompleteEFX v := by
  have reserve : v 3 7 < v 3 3+v 3 4-v 3 2 := by linarith only [hi,kG]
  have z3 : v 3 3≤v 3 2 := h.favorites 3 3
  have z4 : v 3 4≤v 3 2 := h.favorites 3 4
  have z6 : v 3 6≤v 3 2 := h.favorites 3 6
  have nn7 := h.nonnegative 3 7
  have nn8 := h.nonnegative 3 8
  have scalar : ScalarIsEFX v 3 ({3,4,5} : Finset Good)
      ({2,6,7,8} : Finset Good) := by
    constructor
    · intro t ht
      simp only [Finset.mem_insert,Finset.mem_singleton] at ht
      rcases ht with rfl|rfl|rfl
      · have er : ({3,4,5}:Finset Good).erase 3=({4,5}:Finset Good) := by decide
        simp [er,value]
        linarith only [z4,kG,nn7,nn8]
      · have er : ({3,4,5}:Finset Good).erase 4=({3,5}:Finset Good) := by decide
        simp [er,value]
        linarith only [z3,kG,nn7,nn8]
      · have er : ({3,4,5}:Finset Good).erase 5=({3,4}:Finset Good) := by decide
        simp [er,value]
        linarith only [weak,nn7,nn8]
    · intro t ht
      simp only [Finset.mem_insert,Finset.mem_singleton] at ht
      rcases ht with rfl|rfl|rfl|rfl
      · have er : ({2,6,7,8}:Finset Good).erase 2=({6,7,8}:Finset Good) := by decide
        simp [er,value]
        linarith only [z6,r75,r87,reserve]
      · have er : ({2,6,7,8}:Finset Good).erase 6=({2,7,8}:Finset Good) := by decide
        simp [er,value]
        linarith only [r75,r87,reserve]
      · have er : ({2,6,7,8}:Finset Good).erase 7=({2,6,8}:Finset Good) := by decide
        simp [er,value]
        linarith only [hi,r87]
      · have er : ({2,6,7,8}:Finset Good).erase 8=({2,6,7}:Finset Good) := by decide
        simp [er,value]
        linarith only [hi]
  apply native_padded_scalar_route h ordinary scalar
  intro t ht aGuard _minimum paid failed dLow
  simp only [Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl
  · have er : ({2,6,7,8}:Finset Good).erase 6=({2,7,8}:Finset Good) := by decide
    apply native_weak_reverse_mixed_complete h ordinary r87 r75 kG weak hi aGuard
    · simpa [er,value,add_assoc] using paid
    · simpa [er,value,add_assoc] using failed
  · have er : ({2,6,7,8}:Finset Good).erase 7=({2,6,8}:Finset Good) := by decide
    simp [er,value] at dLow
    linarith only [dLow,weak,nn8]
  · have er : ({2,6,7,8}:Finset Good).erase 8=({2,6,7}:Finset Good) := by decide
    simp [er,value] at dLow
    linarith only [dLow,weak,nn7]

/-- Exact weak reverse rank-gap interface, now with the conventional
D order g=5 >= k=6 >= r=7 >= s=8. The lower-gap premise is retained for
the rank router; weak plus hi already suffice for this reverse cut. -/
theorem native_weak_reverse_complete
    {v : Valuation} (h : NativeNumeric v)
    (ordinary : ∀ t : Good, 5 ≤ t.val → v 2 2 + v 2 t ≤ v 2 1)
    (r87 : v 3 8 ≤ v 3 7) (r76 : v 3 7 ≤ v 3 6)
    (r65 : v 3 6 ≤ v 3 5)
    (weak : v 3 3 + v 3 4 - v 3 2 < v 3 5)
    (_lo : v 3 7 + v 3 8 < v 3 5 - (v 3 3 + v 3 4 - v 3 2))
    (hi : v 3 5 - (v 3 3 + v 3 4 - v 3 2) < v 3 6 - v 3 7) :
    HasCompleteEFX v := by
  classical
  let e : Equiv.Perm Good := Equiv.swap 5 6
  have fixed : ∀ t : Good, t.val < 5 → e t = t := by
    dsimp [e]
    decide
  have e2 : e 2=2 := by decide
  have e3 : e 3=3 := by decide
  have e4 : e 4=4 := by decide
  have e5 : e 5=6 := by decide
  have e6 : e 6=5 := by decide
  have e7 : e 7=7 := by decide
  have e8 : e 8=8 := by decide
  let w : Valuation := fun i t => v i (e t)
  have hw : NativeNumeric w := h.permute e fixed
  have ordinaryW : ∀ t : Good, 5 ≤ t.val → w 2 2 + w 2 t ≤ w 2 1 := by
    exact native_ordinary_permute ordinary e fixed
  have result : HasCompleteEFX w := by
    apply native_weak_reverse_fixed_complete hw ordinaryW
    · simpa only [w,e2,e3,e4,e5,e6,e7,e8] using r87
    · simpa only [w,e2,e3,e4,e5,e6,e7,e8] using r76
    · simpa only [w,e2,e3,e4,e5,e6,e7,e8] using r65
    · simpa only [w,e2,e3,e4,e5,e6,e7,e8] using weak
    · simpa only [w,e2,e3,e4,e5,e6,e7,e8] using hi
  exact unpermute_goods_complete_efx e result

end Pro211HigherCap
