import Pro4AllShared.EightSafeGeometry

/-!
# Normalized original-price interface for the sole-unsafe-C cash route

The raw-Q guard at C is the actual V={m,x} receipt, as required by the
direct two-source transport in pinned Chapter 7. No raw-Q bound at bare C
is assumed. Numbers name physical labels, preserving their original order.
                 
-/

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

structure SoleCSplicePrices (v : Valuation) : Prop where
  triple_source : ∀ i, value v i {1,2,3} ≤ value v i (safeOld i)
  pair_source : ∀ i, value v i {4,5} ≤ value v i (safeOld i)
  q_at_a : value v 0 {6,7} ≤ value v 0 {1,2,3}
  q_at_b : value v 1 {6,7} ≤ value v 1 {4,5}
  q_at_c : value v 2 {6,7} ≤ v 2 1 + v 2 8
  a_funded : v 0 0 ≤ value v 0 {1,2,3}
  b_deficient : value v 1 {4,5} < v 1 0
  d_funded : v 3 0 ≤ value v 3 {6,7}
  a_debt : value v 0 {1,2,3} < v 0 4 + v 0 8
  a_refunds : v 0 2 < v 0 8 ∧ v 0 3 < v 0 8
  d_fee : value v 3 {6,7} < v 3 4 + v 3 2
  d_refund_order : v 3 3 ≤ v 3 2
  c_unsafe : v 2 0 < v 2 1 + v 2 8
  c_greatest : v 2 2 ≤ v 2 1 ∧ v 2 3 ≤ v 2 1
  c_pair_cone : ∀ p ∈ ({4,5} : Finset Good), v 2 p + v 2 8 ≤ v 2 0
  mixed_safe : ∀ i, i ≠ (2 : Agent) → ∀ m ∈ ({1,2,3} : Finset Good),
    v i m + v i 8 ≤ value v i (safeOld i)
  b_refunds : v 1 8 ≤ v 1 4 ∧ v 1 8 ≤ v 1 5
  d_refunds : v 3 8 ≤ v 3 6 ∧ v 3 8 ≤ v 3 7

structure SoleCMixedVetoPrices (v : Valuation) extends SoleCSplicePrices v : Prop where
  c_veto : v 2 1 + v 2 8 < v 2 6 + v 2 2
  d_pair_cone : ∀ p ∈ ({4,5} : Finset Good),
    v 3 p + v 3 8 ≤ value v 3 {6,7}

/-- A seven with the sole old deficient row strictly improving is a real
completion portal even when that new receipt is still below e. -/
theorem sole_c_deficient_seven
    {v : Valuation} {f : Agent → ℝ}
    {Y : Agent → Finset Good} {r : Agent}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f)
    (hm : EightMaximum v 0 f safeOld 2 0 8)
    (hB : value v 1 {4,5} < v 1 0)
    (hdis : ∀ i j, i ≠ j → Disjoint (Y i) (Y j))
    (hbare : Y r = {0}) (hsizes : ∀ i, i ≠ r → (Y i).card = 2)
    (hother : ∀ i, i ≠ (1 : Agent) → v i 0 ≤ value v i (Y i))
    (hgain : value v 1 {4,5} < value v 1 (Y 1)) : HasCompleteEFX v := by
  have hfloor : ∀ i, f i ≤ value v i (Y i) := by
    intro i
    by_cases hi : i = 1
    · subst i
      exact (hm.state.floor 1).trans hgain.le
    · exact (localFloor_below_common he hf i).trans (hother i hi)
  have h7 := seven_of_disjoint_pair_floors hn hf hdis hbare hsizes hfloor
  exact hm.complete_of_deficient_seven hn he hf h7
    (d := 1) hB hother hgain

/-- Every P+s head at C is paid by V from the original P cone and the
greatest old triple mark, independently of any Q crop at C. -/
theorem sole_c_padded_pair_at_c
    {v : Valuation} (hn : Nonnegative v) (pr : SoleCSplicePrices v) :
    HeadBound v 2 ({4,5,3} : Finset Good) (v 2 1 + v 2 8) := by
  have t := pr.triple_source 2
  have p := pr.pair_source 2
  have cp4 := pr.c_pair_cone 4 (by decide)
  have cp5 := pr.c_pair_cone 5 (by decide)
  have cu := pr.c_unsafe
  have n21 := hn 2 1
  have n22 := hn 2 2
  have n23 := hn 2 3
  norm_num [safeOld, value] at t p
  intro g hg
  fin_cases g <;> (try norm_num [value] at hg) <;> norm_num [value] <;> linarith


theorem physical_pair_head_bound
    {v : Valuation} (i : Agent) {a b : Good} {c : ℝ}
    (hab : a ≠ b) (ha : v i a ≤ c) (hb : v i b ≤ c) :
    HeadBound v i ({a,b} : Finset Good) c := by
  intro g hg
  have hh : g = a ∨ g = b := by simpa using hg
  rcases hh with rfl | rfl
  · simpa [value, hab, hab.symm] using hb
  · simpa [value, hab, hab.symm] using ha

end Pro4AllShared

