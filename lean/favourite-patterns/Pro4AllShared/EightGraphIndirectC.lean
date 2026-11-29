import Pro4AllShared.EightGraphIndirectCCore
import Pro4AllShared.EightIndirectCEntrance

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

theorem indirect_c_complete_of_normalized_graph
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f)
    (hm : EightMaximum v 0 f reverseOld 2 0 8)
    (hT : SeedSource v reverseOld 0) (hB : SeedSource v reverseOld 1)
    (hBD : StrictWholeEnvy v reverseOld 1 3)
    (hDC : StrictWholeEnvy v reverseOld 3 2)
    (hNoBC : ¬ StrictWholeEnvy v reverseOld 1 2)
    (hPA : MarkDebt v reverseOld 8 1 0 4)
    (hCU : MarkDebt v reverseOld 8 0 2 1)
    (hSole : ∀ i, i ≠ 2 → ∀ g ∈ ({1,2,3} : Finset Good),
      v i g + v i 8 ≤ value v i (reverseOld i))
    (hMax : ∀ g ∈ ({1,2,3} : Finset Good), v 2 g ≤ v 2 1)
    (hRefundOrder : v 1 3 ≤ v 1 2) (hQOrder : v 1 7 ≤ v 1 6) :
    HasCompleteEFX v := by
  exact indirect_c_complete_of_normalized_graph_from_start
    IndirectC.start_complete hn he hf hm hT hB hBD hDC hNoBC hPA hCU hSole hMax
    hRefundOrder hQOrder

theorem EightMaximum.complete_of_indirect_sole_unsafe_bare_graph
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B D : Agent} {x p m₀ : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e) (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x)
    (hBr : B ≠ r) (hBt : B ≠ t) (hDr : D ≠ r) (hDt : D ≠ t) (hBD : B ≠ D)
    (hT : SeedSource v X t) (hB : SeedSource v X B)
    (hBDedge : StrictWholeEnvy v X B D) (hDCedge : StrictWholeEnvy v X D r)
    (hNoBC : ¬ StrictWholeEnvy v X B r)
    (hPA : MarkDebt v X x B t p) (hCU : MarkDebt v X x t r m₀)
    (hSole : ∀ i, i ≠ r → ∀ a ∈ X t, v i a + v i x ≤ value v i (X i)) :
    HasCompleteEFX v := by
  exact EightMaximum.complete_of_indirect_sole_unsafe_bare_graph_from_start
    IndirectC.start_complete hn he hf hm hBr hBt hDr hDt hBD hT hB hBDedge hDCedge
    hNoBC hPA hCU hSole

end Pro4AllShared
