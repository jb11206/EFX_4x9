import Pro22TwoClans.ScalarThreeOneHardSoleSmallJAstra

/-!
# Entire hard sole-S 3+1 route under the original paid-pair invoice

The actual two-clan scalar state supplies D+each original ≤ native F
at T: otherwise that pair is disjoint from I's actual paid C+free pair.
The low-T recut below is the pinned manuscript's universal outlet.
When it fails, either small-guard failure forces D+its actual offender
above F at T, contradicting precisely that original-price invoice.
No completion theorem is used as a premise.

                                         
-/

set_option maxHeartbeats 14000000
set_option maxRecDepth 4000

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo

private theorem astraHardSoleRows (i : Agent) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide

private theorem astraHardSoleLows (a : Fin 5) :
    a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by fin_cases a <;> decide

section

variable {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
  {lower : Agent → ℝ} {X : Agent → Finset Good}
variable (h : HardSoleContext w B base low lower X)

include h

/-- Any genuine small-C offender releases every other original (and
the free low) below t at T.  This is an exact partial allocation, not
a claim that its unused lows are already assigned. -/
theorem HardSoleContext.small_failure_releases
    (hplain : price w base low 3 0 {3} ≤ w 3 (base 3))
    (r : Agent) (hr : r = 0 ∨ r = 3) (a : Fin 5)
    (ha : a ∈ ({0,1,2} : Finset (Fin 5)))
    (hbad : (if r = 0 then price w base low 0 1 {4} else w 3 (base 3)) <
      price w base low r 0 {3,a})
    (b : Fin 5) (hb3 : b ≠ 3) (hba : b ≠ a) :
    w 1 (low b) < w 1 (low 3) := by
  rcases hr with rfl | rfl
  · exact h.small_failure_releases_S hplain a ha (by simpa using hbad) b hb3 hba
  · exact h.small_failure_releases_J hplain a ha (by simpa using hbad) b hb3 hba

theorem HardSoleContext.small_failure_low_T
    (hplain : price w base low 3 0 {3} ≤ w 3 (base 3))
    (hD : ∀ a ∈ ({0,1,2} : Finset (Fin 5)), price w base low 1 1 {a} ≤ w 1 (base 2))
    (r : Agent) (hr : r = 0 ∨ r = 3) (a : Fin 5)
    (ha : a ∈ ({0,1,2} : Finset (Fin 5)))
    (hbad : (if r = 0 then price w base low 0 1 {4} else w 3 (base 3)) <
      price w base low r 0 {3,a}) :
    HardSoleLowT w base low := by
  have hrest (b : Fin 5) (hb : b ∈ ({0,1,2} : Finset (Fin 5))) (hba : b ≠ a) :=
    h.small_failure_releases hplain r hr a ha hbad b
      (by fin_cases b <;> simp_all) hba
  have hd := hD a ha
  have hf := h.T_gain
  fin_cases a
  · have hs1 := hrest 1 (by decide) (by decide)
    have hs2 := hrest 2 (by decide) (by decide)
    intro k hk
    rcases astraHardSoleLows k with rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) [price,Finset.erase_insert_of_ne] at * <;> linarith
  · have hs0 := hrest 0 (by decide) (by decide)
    have hs2 := hrest 2 (by decide) (by decide)
    intro k hk
    rcases astraHardSoleLows k with rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) [price,Finset.erase_insert_of_ne] at * <;> linarith
  · have hs0 := hrest 0 (by decide) (by decide)
    have hs1 := hrest 1 (by decide) (by decide)
    intro k hk
    rcases astraHardSoleLows k with rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) [price,Finset.erase_insert_of_ne] at * <;> linarith
  · simp at ha
  · simp at ha


end

end Pro22TwoClans
