import Pro4AllShared.EightSoleCGeneralSafe
import Pro4AllShared.EightSoleCMixed

/-!
# The complete normalized sole-C splice

The last C invoice is a literal deletion of Q+r. Its raw-Q deletion is
already paid, and naming the fixed physical C-maximum of Q as 6 turns any
remaining true invoice into the proved mixed-veto branch. UNCHECKED SOURCE.
-/

set_option maxHeartbeats 0
set_option linter.unusedTactic false

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

theorem sole_c_splice_complete_of_prices
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f)
    (hm : EightMaximum v 0 f safeOld 2 0 8)
    (pr : SoleCSplicePrices v)
    (hDcone : ∀ p ∈ ({4,5} : Finset Good),
      v 3 p + v 3 8 ≤ value v 3 {6,7})
    (hQorder : v 2 7 ≤ v 2 6) : HasCompleteEFX v := by
  classical
  by_cases hC : HeadBound v 2 ({6,7,2} : Finset Good) (v 2 1 + v 2 8)
  · exact sole_c_general_safe_splice_complete hn he hf hm
      pr.b_deficient pr.c_unsafe (pr.pair_source 3) (pr.triple_source 3)
      pr.d_fee pr.d_refund_order (sole_c_padded_pair_at_c hn pr) hC
  · have hfee : v 2 1 + v 2 8 < v 2 6 + v 2 2 := by
      obtain ⟨g, hg, hbad⟩ := (not_headBound_iff v 2 {6,7,2}
        (v 2 1 + v 2 8)).mp hC
      have hraw := pr.q_at_c
      norm_num [value] at hraw
      fin_cases g <;> (try norm_num [value] at hg) <;> norm_num [value] at hbad <;> linarith
    exact sole_c_mixed_veto_complete hn he hf hm
      { toSoleCSplicePrices := pr
        c_veto := hfee
        d_pair_cone := hDcone }

end Pro4AllShared

