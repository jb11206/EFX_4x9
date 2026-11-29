import Pro4AllShared.EightGraphUnsafe
import Pro4AllShared.EightGraphLabels
import Pro4AllShared.EightSoleCQGuards
import Pro4AllShared.EightSoleCComplete

/-! Direct sole-unsafe-C original graph entrance. The apparently additional
Q guards and C→D edge are consequences of the actual first-splice fees;
none is required from the caller. UNCHECKED SOURCE. -/

set_option maxHeartbeats 0
set_option linter.unusedTactic false

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

theorem direct_c_complete_of_normalized_graph
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f)
    (hm : EightMaximum v 0 f safeOld 2 0 8)
    (hT : SeedSource v safeOld 0) (hB : SeedSource v safeOld 1)
    (hDNot : ¬ SeedSource v safeOld 3)
    (hBC : StrictWholeEnvy v safeOld 1 2)
    (hPA : MarkDebt v safeOld 8 1 0 4)
    (hCU : MarkDebt v safeOld 8 0 2 1)
    (hSole : ∀ i, i ≠ 2 → ∀ g ∈ ({1,2,3} : Finset Good),
      v i g + v i 8 ≤ value v i (safeOld i))
    (hMax : ∀ g ∈ ({1,2,3} : Finset Good), v 2 g ≤ v 2 1)
    (hRefundOrder : v 3 3 ≤ v 3 2) (hQOrder : v 2 7 ≤ v 2 6) :
    HasCompleteEFX v := by
  classical
  by_contra hNo
  have noAC : ¬ Relation.ReflTransGen (StrictWholeEnvy v safeOld) 0 2 := by
    intro hp
    exact hNo (hm.complete_of_triple_mark_gain_reach hn he hf hp hCU.2.1 hCU.2.2)
  have hAF : v 0 0 ≤ value v 0 ({1,2,3} : Finset Good) := by
    by_contra! hbad
    apply noAC
    apply Relation.ReflTransGen.single
    simpa [StrictWholeEnvy,safeOld,value] using hbad
  have srcT : ∀ i, value v i {1,2,3} ≤ value v i (safeOld i) := by
    intro i
    exact le_of_not_gt (hT i)
  have srcP : ∀ i, value v i {4,5} ≤ value v i (safeOld i) := by
    intro i
    exact le_of_not_gt (hB i)
  have hBdef : value v 1 {4,5} < v 1 0 := by
    simpa [StrictWholeEnvy,safeOld,value] using hBC
  have first : SoleCFirstPrices v 4 6 :=
    { a_funded := hAF
      a_debt := hPA.2.2
      b_deficient := hBdef
      c_unsafe := by simpa [safeOld,value] using hCU.2.2
      c_triple := by simpa [safeOld,value] using srcT 2
      c_greatest := ⟨hMax 2 (by decide),hMax 3 (by decide)⟩
      mixed_safe := hSole
      d_bank := le_rfl
      d_order := hRefundOrder }
  obtain ⟨ar,as_,dfee⟩ := sole_c_first_splice_common hn he hf hm first hNo
  obtain ⟨qA,qB,qC⟩ := sole_c_first_splice_q_guards hn he hf hm first hNo
  have hCD : StrictWholeEnvy v safeOld 2 3 := by
    by_contra hbad
    apply hDNot
    intro i
    fin_cases i
    · exact not_lt_of_ge qA
    · exact not_lt_of_ge qB
    · exact hbad
    · exact lt_irrefl _
  have hDF : v 3 0 ≤ value v 3 ({6,7} : Finset Good) := by
    by_contra! hbad
    have hDC : StrictWholeEnvy v safeOld 3 2 := by
      simpa [StrictWholeEnvy,safeOld,value] using hbad
    exact hm.envy_acyclic 2 (Relation.TransGen.tail
      (Relation.TransGen.single hCD) hDC)
  have cCone : ∀ p ∈ ({4,5} : Finset Good), v 2 p + v 2 8 ≤ v 2 0 := by
    intro p hp
    have hh := hm.pair_cone_mixed_paid hn hf
      (s := 1) (i := 2) (by decide) (by decide)
      (Relation.ReflTransGen.single hBC)
      (show p ∈ safeOld 1 by simpa [safeOld] using hp)
    simpa [safeOld,value] using hh
  have dCone : ∀ p ∈ ({4,5} : Finset Good),
      v 3 p + v 3 8 ≤ value v 3 {6,7} := by
    intro p hp
    exact hm.pair_cone_mixed_paid hn hf
      (s := 1) (i := 3) (by decide) (by decide)
      (Relation.ReflTransGen.tail (Relation.ReflTransGen.single hBC) hCD)
      (show p ∈ safeOld 1 by simpa [safeOld] using hp)
  have hBp : v 1 8 ≤ v 1 4 := hm.pair_free_price_le_atom hn hf
    (by decide) (by decide) (show (4 : Good) ∈ safeOld 1 by simp [safeOld])
  have hBq : v 1 8 ≤ v 1 5 := hm.pair_free_price_le_atom hn hf
    (by decide) (by decide) (show (5 : Good) ∈ safeOld 1 by simp [safeOld])
  have hDa : v 3 8 ≤ v 3 6 := hm.pair_free_price_le_atom hn hf
    (by decide) (by decide) (show (6 : Good) ∈ safeOld 3 by simp [safeOld])
  have hDb : v 3 8 ≤ v 3 7 := hm.pair_free_price_le_atom hn hf
    (by decide) (by decide) (show (7 : Good) ∈ safeOld 3 by simp [safeOld])
  have pr : SoleCSplicePrices v :=
    { triple_source := srcT
      pair_source := srcP
      q_at_a := qA
      q_at_b := qB
      q_at_c := qC.le
      a_funded := hAF
      b_deficient := hBdef
      d_funded := hDF
      a_debt := hPA.2.2
      a_refunds := ⟨ar,as_⟩
      d_fee := dfee
      d_refund_order := hRefundOrder
      c_unsafe := first.c_unsafe
      c_greatest := first.c_greatest
      c_pair_cone := cCone
      mixed_safe := hSole
      b_refunds := ⟨hBp,hBq⟩
      d_refunds := ⟨hDa,hDb⟩ }
  exact hNo (sole_c_splice_complete_of_prices hn he hf hm pr dCone hQOrder)

end Pro4AllShared

