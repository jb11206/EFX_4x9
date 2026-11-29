import Pro31Custody
import Pro31Widths

/-!
# The deficient pure packet at the minority

This is the direct whole-packet return in the custody manuscript. It uses
neither another existence theorem nor an additional conditional endpoint.

STATUS: UNCHECKED source for Lean 4.36.0 / pinned Mathlib.
-/

namespace Pro31ThreeAgainstOne
open EFXThirdMethod.Foundation EFXFourThird

namespace WidthWitness
variable {v w : Valuation} {x y : Good} {Y P Q : Finset Good}

theorem modified_eq_inflate (h : WidthWitness v w x y Y P Q) :
    w = inflate v x y := by
  funext i g
  by_cases hi : i = 3
  · subst i
    by_cases hg : g = x
    · subst g
      simpa [inflate] using h.raised
    · simpa [inflate,hg] using h.other g hg
  · simpa [inflate,hi] using h.majority i hi g

/-- If the minority buys its favorite with the whole deficient packet,
give it that packet and give its former holder bare x. Every old physical
head is retained and both changed receipts cover their old budgets. -/
theorem return_of_minority_native_P
    (h : WidthWitness v w x y Y P Q)
    (hP : v 3 y ≤ value v 3 P) : HasCompleteEFX v := by
  have hp : Peaks31 v x y := h.favorite
  have he : LiteralEFX (inflate v x y)
      (![Y,P,Q,({x} : Finset Good)] : Agent → Finset Good) := by
    rw [← h.modified_eq_inflate]
    exact h.efx
  apply custody_permute_return (peaks31_minority hp) h.complete he
    (Equiv.swap (1 : Agent) 3)
  intro i
  fin_cases i
  · change value (inflate v x y) 0 Y ≤ value v 0 Y
    rw [inflate_value_majority v x y 0 (by decide)]
  · change value (inflate v x y) 1 P ≤ value v 1 ({x} : Finset Good)
    rw [inflate_value_majority v x y 1 (by decide)]
    simpa [value] using h.p_deficient.le
  · change value (inflate v x y) 2 Q ≤ value v 2 Q
    rw [inflate_value_majority v x y 2 (by decide)]
  · change value (inflate v x y) 3 ({x} : Finset Good) ≤ value v 3 P
    simpa [value,inflate] using hP

theorem minority_P_strictly_deficient
    (h : WidthWitness v w x y Y P Q) (hno : ¬ HasCompleteEFX v) :
    value v 3 P < v 3 y := by
  by_contra! hp
  exact hno (h.return_of_minority_native_P hp)

end WidthWitness
end Pro31ThreeAgainstOne
