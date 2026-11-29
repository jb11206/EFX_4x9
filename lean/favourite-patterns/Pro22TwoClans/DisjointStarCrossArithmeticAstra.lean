import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! The exact four bills of the same foreign chooser in the corrected
crossed two-by-two disjoint star. No EFX imports are needed for the price
algebra. -/

namespace Pro22TwoClans

theorem crossed_disjoint_star_four_bills_astra
    (x r p q z w : ℝ)
    (hr : 0 ≤ r) (hp : 0 ≤ p) (hq : 0 ≤ q) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (h1 : x + p < max (r + q) (max (r + w) (q + w)))
    (h2 : r + q + z < max x p)
    (h3 : x + q < max (r + p) (max (r + z) (p + z)))
    (h4 : r + p + w < max x q) : False := by
  have hpX : p ≤ x := by
    by_contra h
    have hxp : x < p := lt_of_not_ge h
    rw [max_eq_right hxp.le] at h2
    have hqp : q ≤ p := by linarith
    have hmax : max x q ≤ p := max_le hxp.le hqp
    linarith
  have hqX : q ≤ x := by
    by_contra h
    have hxq : x < q := lt_of_not_ge h
    rw [max_eq_right hxq.le] at h4
    have hpq : p ≤ q := by linarith
    have hmax : max x p ≤ q := max_le hxq.le hpq
    linarith
  rw [max_eq_left hpX] at h2
  rw [max_eq_left hqX] at h4
  have hwz : z + p < w := by
    by_contra h
    have hle : w ≤ z + p := le_of_not_gt h
    exact (not_lt_of_ge (max_le (by linarith : r + q ≤ x + p)
      (max_le (by linarith : r + w ≤ x + p) (by linarith : q + w ≤ x + p)))) h1
  have hzw : w + q < z := by
    by_contra h
    have hle : z ≤ w + q := le_of_not_gt h
    exact (not_lt_of_ge (max_le (by linarith : r + p ≤ x + q)
      (max_le (by linarith : r + z ≤ x + q) (by linarith : p + z ≤ x + q)))) h3
  linarith

end Pro22TwoClans
