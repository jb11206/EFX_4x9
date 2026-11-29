import Pro4AllShared.EightGraphDirectCBase
import Pro4AllShared.EightSoleCPOnlyD

/-! Normalized closures for the two actual P-debtor locations in the
three-source sole-unsafe-bare case. All numerical guards are derived
from the original sources, cones, and actual debt cycles. UNCHECKED SOURCE. -/

set_option maxHeartbeats 0
set_option linter.unusedTactic false

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

theorem three_c_a_debt_complete_of_normalized_graph
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f)
    (hm : EightMaximum v 0 f safeOld 2 0 8)
    (hT : SeedSource v safeOld 0) (hB : SeedSource v safeOld 1)
    (hD : SeedSource v safeOld 3)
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
  have hAF : v 0 0 ≤ value v 0 ({1,2,3} : Finset Good) := by
    by_contra! hbad
    have hp : Relation.ReflTransGen (StrictWholeEnvy v safeOld) 0 2 :=
      Relation.ReflTransGen.single
        (by simpa [StrictWholeEnvy,safeOld,value] using hbad)
    exact hNo (hm.complete_of_triple_mark_gain_reach hn he hf hp hCU.2.1 hCU.2.2)
  have srcT : ∀ i, value v i {1,2,3} ≤ value v i (safeOld i) :=
    fun i => le_of_not_gt (hT i)
  have srcP : ∀ i, value v i {4,5} ≤ value v i (safeOld i) :=
    fun i => le_of_not_gt (hB i)
  have srcQ : ∀ i, value v i {6,7} ≤ value v i (safeOld i) :=
    fun i => le_of_not_gt (hD i)
  have hBdef : value v 1 {4,5} < v 1 0 := by
    simpa [StrictWholeEnvy,safeOld,value] using hBC
  have cT : value v 2 {1,2,3} ≤ v 2 0 := by
    simpa [safeOld,value] using srcT 2
  have cP : value v 2 {4,5} ≤ v 2 0 := by
    simpa [safeOld,value] using srcP 2
  have cQ : value v 2 {6,7} ≤ v 2 0 := by
    simpa [safeOld,value] using srcQ 2
  have cU : v 2 0 < v 2 1 + v 2 8 := by
    simpa [safeOld,value] using hCU.2.2
  have first : SoleCFirstPrices v 4 6 :=
    { a_funded := hAF
      a_debt := hPA.2.2
      b_deficient := hBdef
      c_unsafe := cU
      c_triple := cT
      c_greatest := ⟨hMax 2 (by decide),hMax 3 (by decide)⟩
      mixed_safe := hSole
      d_bank := le_rfl
      d_order := hRefundOrder }
  obtain ⟨ar,as_,dfee⟩ := sole_c_first_splice_common hn he hf hm first hNo
  have cCone : ∀ p ∈ ({4,5} : Finset Good), v 2 p + v 2 8 ≤ v 2 0 := by
    intro p hp
    simpa [safeOld,value] using hm.pair_cone_mixed_paid hn hf
      (s := 1) (i := 2) (by decide) (by decide)
      (Relation.ReflTransGen.single hBC)
      (show p ∈ safeOld 1 by simpa [safeOld] using hp)
  by_cases hDdef : value v 3 {6,7} < v 3 0
  · have hDC : StrictWholeEnvy v safeOld 3 2 := by
      simpa [StrictWholeEnvy,safeOld,value] using hDdef
    have qCone : ∀ q ∈ ({6,7} : Finset Good), v 2 q + v 2 8 ≤ v 2 0 := by
      intro q hq
      simpa [safeOld,value] using hm.pair_cone_mixed_paid hn hf
        (s := 3) (i := 2) (by decide) (by decide)
        (Relation.ReflTransGen.single hDC)
        (show q ∈ safeOld 3 by simpa [safeOld] using hq)
    exact hNo (sole_c_both_cones_splice_complete hn he hf hm hBdef cU
      cT cP cQ cCone qCone (srcP 3) (srcT 3) dfee hRefundOrder)
  · have hDF : v 3 0 ≤ value v 3 {6,7} := le_of_not_gt hDdef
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
        q_at_a := srcQ 0
        q_at_b := srcQ 1
        q_at_c := cQ.trans cU.le
        a_funded := hAF
        b_deficient := hBdef
        d_funded := hDF
        a_debt := hPA.2.2
        a_refunds := ⟨ar,as_⟩
        d_fee := dfee
        d_refund_order := hRefundOrder
        c_unsafe := cU
        c_greatest := first.c_greatest
        c_pair_cone := cCone
        mixed_safe := hSole
        b_refunds := ⟨hBp,hBq⟩
        d_refunds := ⟨hDa,hDb⟩ }
    by_cases hC : HeadBound v 2 ({6,7,2} : Finset Good) (v 2 1 + v 2 8)
    · exact hNo (sole_c_general_safe_splice_complete hn he hf hm hBdef cU
        (srcP 3) (srcT 3) dfee hRefundOrder
        (sole_c_padded_pair_at_c hn pr) hC)
    · have cfee : v 2 1 + v 2 8 < v 2 6 + v 2 2 := by
        obtain ⟨g,hg,hbad⟩ := (not_headBound_iff v 2 {6,7,2}
          (v 2 1 + v 2 8)).mp hC
        have cq := cQ
        norm_num [value] at cq
        fin_cases g <;> (try norm_num [value] at hg) <;> norm_num [value] at hbad <;> linarith
      have qDebt : MarkDebt v safeOld 8 3 2 6 := by
        refine ⟨by decide, by simp [safeOld], ?_⟩
        have n21 := hn 2 1
        have n23 := hn 2 3
        have ct := cT
        (try norm_num [safeOld,value] at ct) <;> norm_num [safeOld,value]
        linarith
      have dCone : ∀ p ∈ ({4,5} : Finset Good),
          v 3 p + v 3 8 ≤ value v 3 {6,7} := by
        intro p hp
        by_contra! hbad
        have pd : MarkDebt v safeOld 8 1 3 p :=
          ⟨by decide, by simpa [safeOld] using hp, hbad⟩
        exact hm.no_mixed_two_pair_source_reach hn hf
          (by decide) (by decide) (by decide) (by decide)
          hD pd qDebt (Relation.ReflTransGen.single hBC)
      exact hNo (sole_c_mixed_veto_complete hn he hf hm
        { toSoleCSplicePrices := pr
          c_veto := cfee
          d_pair_cone := dCone })

theorem three_c_d_debt_complete_of_normalized_graph
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f)
    (hm : EightMaximum v 0 f safeOld 2 0 8)
    (hT : SeedSource v safeOld 0) (hB : SeedSource v safeOld 1)
    (hD : SeedSource v safeOld 3)
    (hBC : StrictWholeEnvy v safeOld 1 2)
    (hPD : MarkDebt v safeOld 8 1 3 4)
    (hQA : MarkDebt v safeOld 8 3 0 6)
    (hCU : MarkDebt v safeOld 8 0 2 1)
    (hSole : ∀ i, i ≠ 2 → ∀ g ∈ ({1,2,3} : Finset Good),
      v i g + v i 8 ≤ value v i (safeOld i))
    (hMax : ∀ g ∈ ({1,2,3} : Finset Good), v 2 g ≤ v 2 1)
    (hRefundOrder : v 3 3 ≤ v 3 2) : HasCompleteEFX v := by
  classical
  by_contra hNo
  have hAF : v 0 0 ≤ value v 0 ({1,2,3} : Finset Good) := by
    by_contra! hbad
    have hp : Relation.ReflTransGen (StrictWholeEnvy v safeOld) 0 2 :=
      Relation.ReflTransGen.single
        (by simpa [StrictWholeEnvy,safeOld,value] using hbad)
    exact hNo (hm.complete_of_triple_mark_gain_reach hn he hf hp hCU.2.1 hCU.2.2)
  have srcT : ∀ i, value v i {1,2,3} ≤ value v i (safeOld i) :=
    fun i => le_of_not_gt (hT i)
  have srcP : ∀ i, value v i {4,5} ≤ value v i (safeOld i) :=
    fun i => le_of_not_gt (hB i)
  have srcQ : ∀ i, value v i {6,7} ≤ value v i (safeOld i) :=
    fun i => le_of_not_gt (hD i)
  have hBdef : value v 1 {4,5} < v 1 0 := by
    simpa [StrictWholeEnvy,safeOld,value] using hBC
  have hDb : v 3 8 ≤ v 3 7 := hm.pair_free_price_le_atom hn hf
    (by decide) (by decide) (show (7 : Good) ∈ safeOld 3 by simp [safeOld])
  have dBank : value v 3 {6,7} ≤ value v 3 {4,7} := by
    have hh := hPD.2.2
    (try norm_num [safeOld,value] at hh) <;> norm_num [safeOld,value]
    linarith
  have first : SoleCFirstPrices v 6 4 :=
    { a_funded := hAF
      a_debt := hQA.2.2
      b_deficient := hBdef
      c_unsafe := by simpa [safeOld,value] using hCU.2.2
      c_triple := by simpa [safeOld,value] using srcT 2
      c_greatest := ⟨hMax 2 (by decide),hMax 3 (by decide)⟩
      mixed_safe := hSole
      d_bank := dBank
      d_order := hRefundOrder }
  have cCone : ∀ p ∈ ({4,5} : Finset Good), v 2 p + v 2 8 ≤ v 2 0 := by
    intro p hp
    simpa [safeOld,value] using hm.pair_cone_mixed_paid hn hf
      (s := 1) (i := 2) (by decide) (by decide)
      (Relation.ReflTransGen.single hBC)
      (show p ∈ safeOld 1 by simpa [safeOld] using hp)
  have qCone : ∀ q ∈ ({6,7} : Finset Good), v 2 q + v 2 8 ≤ v 2 0 := by
    intro q hq
    by_contra! hbad
    have qd : MarkDebt v safeOld 8 3 2 q :=
      ⟨by decide, by simpa [safeOld] using hq, by simpa [safeOld,value] using hbad⟩
    exact hm.no_mixed_two_pair_source_reach hn hf
      (by decide) (by decide) (by decide) (by decide)
      hD hPD qd (Relation.ReflTransGen.single hBC)
  exact hNo (sole_c_p_only_d_complete hn he hf hm first
    (by simpa [safeOld,value] using srcP 2)
    (by simpa [safeOld,value] using srcQ 2)
    cCone qCone (srcP 3) (srcT 3) hPD.2.2 hDb)

end Pro4AllShared

