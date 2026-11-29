import Pro211HigherCap.NativeNumeric

/-!
# A pure C veto of the native P+one / z+three cut

Pinned source: `three-anchors-weak-d-upper-native-pure-veto.md` and the
pure-veto section of `three-anchors-upper-c-gap-native-d-bands.md`,
hand-proof commit 21ec19824fc1bc2f7b8c2d1597c4aaee30ecfc24.

Numeric labels are a bijective naming of the original physical goods:
x=0, y=1, z=2, P={3,4}, k=5, T={6,7,8}. They never merge goods with
equal prices. The final allocation tactic proves every literal erase
inequality, including deletion of a good whose observer price is zero.

                                                                             
-/

namespace Pro211HigherCap
open EFXFourThird EFXThirdMethod.Foundation

set_option maxHeartbeats 0 in
theorem native_pure_veto_complete
    {v : Valuation} (h : NativeNumeric v)
    (cOrd : ∀ t : Good, 5 ≤ t.val → v 2 2 + v 2 t ≤ v 2 1)
    (nativeC : ∀ t ∈ ({6,7,8} : Finset Good), v 2 2 ≤ v 2 t)
    (cPaid : v 2 1 < v 2 6 + v 2 7 + v 2 8)
    (bFail : max (v 1 6 + v 1 7 + v 1 8) (v 1 1 + v 1 2) <
      max (v 1 3 + v 1 4) (max (v 1 3 + v 1 5) (v 1 4 + v 1 5))) :
    HasCompleteEFX v := by
  classical
  native_numeric_facts h
  have c5 := cOrd 5 (by decide)
  have c6 := cOrd 6 (by decide)
  have c7 := cOrd 7 (by decide)
  have c8 := cOrd 8 (by decide)
  have cz6 := nativeC 6 (by simp)
  have cz3 : v 2 2 + v 2 3 ≤ v 2 1 := by linarith
  have cz4 : v 2 2 + v 2 4 ≤ v 2 1 := by linarith
  have hHeadWhole :
      max (v 1 3 + v 1 4) (max (v 1 3 + v 1 5) (v 1 4 + v 1 5)) ≤
        v 1 3 + v 1 4 + v 1 5 := by
    apply max_le
    · linarith
    · apply max_le <;> linarith
  have bXT : v 1 6 + v 1 7 + v 1 8 < v 1 3 + v 1 4 + v 1 5 :=
    lt_of_le_of_lt (le_max_left _ _) (bFail.trans_le hHeadWhole)
  have bXYZ : v 1 1 + v 1 2 < v 1 3 + v 1 4 + v 1 5 :=
    lt_of_le_of_lt (le_max_right _ _) (bFail.trans_le hHeadWhole)
  by_cases dy : v 3 3 + v 3 4 - v 3 2 ≤ v 3 1
  · native_allocation h using (![{0}, {3,4,5}, {6,7,8}, {1,2}] : Agent → Finset Good)
  by_cases d67 : v 3 3 + v 3 4 - v 3 2 ≤ v 3 6 + v 3 7
  · native_allocation h using (![{0}, {3,4,5}, {1,8}, {2,6,7}] : Agent → Finset Good)
  by_cases d68 : v 3 3 + v 3 4 - v 3 2 ≤ v 3 6 + v 3 8
  · native_allocation h using (![{0}, {3,4,5}, {1,7}, {2,6,8}] : Agent → Finset Good)
  by_cases d78 : v 3 3 + v 3 4 - v 3 2 ≤ v 3 7 + v 3 8
  · native_allocation h using (![{0}, {3,4,5}, {1,6}, {2,7,8}] : Agent → Finset Good)
  have z67 : v 3 6 + v 3 7 ≤ v 3 2 := by linarith
  have z68 : v 3 6 + v 3 8 ≤ v 3 2 := by linarith
  have z78 : v 3 7 + v 3 8 ≤ v 3 2 := by linarith
  by_cases raw : max (v 1 3 + v 1 5) (v 1 4 + v 1 5) ≤ v 1 3 + v 1 4
  · have rk3 : v 1 5 ≤ v 1 3 := by
      have t := (le_max_right (v 1 3 + v 1 5) (v 1 4 + v 1 5)).trans raw
      linarith
    have rk4 : v 1 5 ≤ v 1 4 := by
      have t := (le_max_left (v 1 3 + v 1 5) (v 1 4 + v 1 5)).trans raw
      linarith
    rw [max_eq_left raw] at bFail
    have bTP : v 1 6 + v 1 7 + v 1 8 < v 1 3 + v 1 4 :=
      lt_of_le_of_lt (le_max_left _ _) bFail
    have bYZP : v 1 1 + v 1 2 < v 1 3 + v 1 4 :=
      lt_of_le_of_lt (le_max_right _ _) bFail
    by_cases qp : v 1 4 ≤ v 1 3
    · by_cases aNative : v 0 2 + v 0 4 ≤ v 0 0
      · by_cases choice : v 1 6 + v 1 7 + v 1 8 ≤ v 1 1 + v 1 3
        · native_allocation h using (![{0}, {1,3}, {6,7,8}, {2,4,5}] : Agent → Finset Good)
        · native_allocation h using (![{0}, {6,7,8}, {1,3}, {2,4,5}] : Agent → Finset Good)
      · native_allocation h using (![{1,4}, {0,3}, {6,7,8}, {2,5}] : Agent → Finset Good)
    · by_cases aNative : v 0 2 + v 0 3 ≤ v 0 0
      · by_cases choice : v 1 6 + v 1 7 + v 1 8 ≤ v 1 1 + v 1 4
        · native_allocation h using (![{0}, {1,4}, {6,7,8}, {2,3,5}] : Agent → Finset Good)
        · native_allocation h using (![{0}, {6,7,8}, {1,4}, {2,3,5}] : Agent → Finset Good)
      · native_allocation h using (![{1,3}, {0,4}, {6,7,8}, {2,5}] : Agent → Finset Good)
  · by_cases pq : v 1 4 ≤ v 1 3
    · have price : max (v 1 3 + v 1 4)
          (max (v 1 3 + v 1 5) (v 1 4 + v 1 5)) = v 1 3 + v 1 5 := by
        have hs : max (v 1 3 + v 1 5) (v 1 4 + v 1 5) = v 1 3 + v 1 5 := by
          rw [max_eq_left (by linarith)]
        rw [hs]
        have r : v 1 3 + v 1 4 ≤ v 1 3 + v 1 5 := by
          rw [hs] at raw
          linarith
        exact max_eq_right r
      rw [price] at bFail
      have bTpk : v 1 6 + v 1 7 + v 1 8 < v 1 3 + v 1 5 :=
        lt_of_le_of_lt (le_max_left _ _) bFail
      have bYZpk : v 1 1 + v 1 2 < v 1 3 + v 1 5 :=
        lt_of_le_of_lt (le_max_right _ _) bFail
      have kq : v 1 4 ≤ v 1 5 := by
        have pr : v 1 3 + v 1 4 ≤ v 1 3 + v 1 5 := by
          rw [← price]
          exact le_max_left _ _
        linarith
      have kz : v 1 2 < v 1 5 := by linarith
      by_cases a3 : v 0 2 + v 0 3 ≤ v 0 0
      · by_cases a4 : v 0 2 + v 0 4 ≤ v 0 0
        · by_cases choice : v 1 6 + v 1 7 + v 1 8 ≤ v 1 1 + v 1 5
          · native_allocation h using (![{0}, {1,5}, {6,7,8}, {2,3,4}] : Agent → Finset Good)
          · native_allocation h using (![{0}, {6,7,8}, {1,5}, {2,3,4}] : Agent → Finset Good)
        · native_allocation h using (![{1,4}, {0,5}, {6,7,8}, {2,3}] : Agent → Finset Good)
      · native_allocation h using (![{1,3}, {0,5}, {6,7,8}, {2,4}] : Agent → Finset Good)
    · have price : max (v 1 3 + v 1 4)
          (max (v 1 3 + v 1 5) (v 1 4 + v 1 5)) = v 1 4 + v 1 5 := by
        have hs : max (v 1 3 + v 1 5) (v 1 4 + v 1 5) = v 1 4 + v 1 5 := by
          rw [max_eq_right (by linarith)]
        rw [hs]
        have r : v 1 3 + v 1 4 ≤ v 1 4 + v 1 5 := by
          rw [hs] at raw
          linarith
        exact max_eq_right r
      rw [price] at bFail
      have bTpk : v 1 6 + v 1 7 + v 1 8 < v 1 4 + v 1 5 :=
        lt_of_le_of_lt (le_max_left _ _) bFail
      have bYZpk : v 1 1 + v 1 2 < v 1 4 + v 1 5 :=
        lt_of_le_of_lt (le_max_right _ _) bFail
      have kq : v 1 3 ≤ v 1 5 := by
        have pr : v 1 3 + v 1 4 ≤ v 1 4 + v 1 5 := by
          rw [← price]
          exact le_max_left _ _
        linarith
      have kz : v 1 2 < v 1 5 := by linarith
      by_cases a3 : v 0 2 + v 0 3 ≤ v 0 0
      · by_cases a4 : v 0 2 + v 0 4 ≤ v 0 0
        · by_cases choice : v 1 6 + v 1 7 + v 1 8 ≤ v 1 1 + v 1 5
          · native_allocation h using (![{0}, {1,5}, {6,7,8}, {2,3,4}] : Agent → Finset Good)
          · native_allocation h using (![{0}, {6,7,8}, {1,5}, {2,3,4}] : Agent → Finset Good)
        · native_allocation h using (![{1,4}, {0,5}, {6,7,8}, {2,3}] : Agent → Finset Good)
      · native_allocation h using (![{1,3}, {0,5}, {6,7,8}, {2,4}] : Agent → Finset Good)

end Pro211HigherCap
