import Pro4AllShared.EightGraphUnsafe
import Pro4AllShared.EightGraphLabels
import Pro4AllShared.EightIndirectCStartPrices

/-! Complete adapter from the actual indirect sole-unsafe-bare graph to
Chapters 8--10. Every price is read in the original valuation. The only
renaming is a row/good bijection, with the fixed physical tie order used
for the selected maximum and the two triple refunds. -/

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

abbrev IndirectCStartFinish : Prop :=
  ∀ {v : Valuation} {f : Agent → ℝ},
    Nonnegative v → (∀ i, Favorite v i (0 : Good)) →
    IsLocalFloor v 0 f → EightMaximum v 0 f IndirectC.old 2 0 8 →
    IndirectC.StartPrices v → HasCompleteEFX v

theorem indirect_c_complete_of_normalized_graph_from_start (finish : IndirectCStartFinish)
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
  classical
  by_contra hNo
  have noAC : ¬ Relation.ReflTransGen (StrictWholeEnvy v reverseOld) 0 2 := by
    intro hp
    exact hNo (hm.complete_of_triple_mark_gain_reach hn he hf hp hCU.2.1 hCU.2.2)
  have hAF : v 0 0 ≤ value v 0 ({1,2,3} : Finset Good) := by
    by_contra! hbad
    apply noAC
    apply Relation.ReflTransGen.single
    simpa [StrictWholeEnvy, reverseOld, value] using hbad
  have hAQ : value v 0 ({6,7} : Finset Good) ≤ value v 0 {1,2,3} := by
    by_contra! hbad
    apply noAC
    apply Relation.ReflTransGen.tail
      (Relation.ReflTransGen.single (show StrictWholeEnvy v reverseOld 0 3 from
        by simpa [StrictWholeEnvy, reverseOld] using hbad)) hDC
  have hBF : v 1 0 ≤ value v 1 ({4,5} : Finset Good) := by
    have h := le_of_not_gt hNoBC
    simpa [StrictWholeEnvy, reverseOld, value] using h
  have hCQ : value v 2 ({6,7} : Finset Good) ≤ v 2 0 := by
    by_contra! hbad
    have hCD : StrictWholeEnvy v reverseOld 2 3 := by
      simpa [StrictWholeEnvy, reverseOld, value] using hbad
    exact hm.envy_acyclic 2 (Relation.TransGen.tail
      (Relation.TransGen.single hCD) hDC)
  have hPcones : ∀ i, i = 2 ∨ i = 3 → ∀ g ∈ ({4,5} : Finset Good),
      v i g + v i 8 ≤ value v i (reverseOld i) := by
    intro i hi g hg
    have hgP : g ∈ reverseOld 1 := by simpa [reverseOld] using hg
    rcases hi with rfl | rfl
    · exact hm.pair_cone_mixed_paid hn hf (by decide) (by decide)
        (Relation.ReflTransGen.tail (Relation.ReflTransGen.single hBD) hDC) hgP
    · exact hm.pair_cone_mixed_paid hn hf (by decide) (by decide)
        (Relation.ReflTransGen.single hBD) hgP
  have hBp : v 1 8 ≤ v 1 4 := hm.pair_free_price_le_atom hn hf
    (by decide) (by decide) (show (4 : Good) ∈ reverseOld 1 by simp [reverseOld])
  have hBq : v 1 8 ≤ v 1 5 := hm.pair_free_price_le_atom hn hf
    (by decide) (by decide) (show (5 : Good) ∈ reverseOld 1 by simp [reverseOld])
  have hDa : v 3 8 ≤ v 3 6 := hm.pair_free_price_le_atom hn hf
    (by decide) (by decide) (show (6 : Good) ∈ reverseOld 3 by simp [reverseOld])
  have hDb : v 3 8 ≤ v 3 7 := hm.pair_free_price_le_atom hn hf
    (by decide) (by decide) (show (7 : Good) ∈ reverseOld 3 by simp [reverseOld])
  have pr : IndirectC.StartPrices v := by
    refine
      { triple_guard := ?_
        pair_guard := ?_
        a_funded := ?_
        a_Q := ?_
        b_funded := ?_
        b_to_d := ?_
        d_deficient := ?_
        a_cash := ?_
        c_cash := ?_
        c_Q := ?_
        pair_cones := ?_
        triple_safe := ?_
        b_refunds := ⟨hBp,hBq⟩
        d_refunds := ⟨hDa,hDb⟩
        m_greatest_C := ⟨hMax 2 (by decide),hMax 3 (by decide)⟩
        r_greatest_B := hRefundOrder
        a_greatest_B := hQOrder }
    · intro i
      have hh : value v i (reverseOld 0) ≤ value v i (reverseOld i) :=
        le_of_not_gt (hT i)
      simpa [reverseOld, IndirectC.old] using hh
    · intro i
      have hh : value v i (reverseOld 1) ≤ value v i (reverseOld i) :=
        le_of_not_gt (hB i)
      simpa [reverseOld, IndirectC.old] using hh
    · norm_num [value] at hAF
      linarith
    · norm_num [value] at hAQ
      linarith
    · simpa [value] using hBF
    · have hh := hBD
      norm_num [StrictWholeEnvy, reverseOld, value] at hh
      linarith
    · simpa [StrictWholeEnvy, reverseOld, value] using hDC
    · have hh := hPA.2.2
      norm_num [reverseOld, value] at hh
      linarith
    · simpa [reverseOld, value] using hCU.2.2
    · simpa [value] using hCQ
    · intro i hi g hg
      simpa [IndirectC.old, reverseOld] using hPcones i hi g hg
    · intro i hi g hg
      simpa [IndirectC.old, reverseOld] using hSole i hi g hg
  have hm' : EightMaximum v 0 f IndirectC.old 2 0 8 := by
    simpa [IndirectC.old, reverseOld] using hm
  exact hNo (finish hn he hf hm' pr)

/-- Original-physical indirect B→D→bare case with the bare row as the only
unsafe observer of actual T-mark+x pairs. No numerical recut hypothesis is
left for the caller. -/
theorem EightMaximum.complete_of_indirect_sole_unsafe_bare_graph_from_start (finish : IndirectCStartFinish)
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
  classical
  obtain ⟨m, hmT, hMax, hTie⟩ := exists_fixed_physical_max v r (X t)
    ((EightFrame.ofLocal hm.state).nonempty t)
  have hCU' : MarkDebt v X x t r m :=
    ⟨hm.state.triple_ne.symm, hmT,
      hCU.2.2.trans_le (by linarith [hMax m₀ hCU.2.1])⟩
  obtain ⟨a, haD, hQMax, hQTie⟩ := exists_fixed_physical_max v B (X D)
    ((EightFrame.ofLocal hm.state).nonempty D)
  obtain ⟨ρ, γ, ρ0, ρ1, ρ2, ρ3, γ0, γ1, γ4, γ6, γ8,
      hAlloc, hOrder, hOrderTie⟩ :=
    exists_triple_pair_labeling_ordered hm.state hBr hBt hDr hDt hBD
      hmT hPA.2.1 haD B
  have γe : γ.symm e = 0 := by rw [← γ0]; simp
  have γx : γ.symm x = 8 := by rw [← γ8]; simp
  have ρr : ρ.symm r = 2 := by rw [← ρ2]; simp
  have ρt : ρ.symm t = 0 := by rw [← ρ0]; simp
  let w := relabelValuation ρ γ v
  have hn' : Nonnegative w := relabel_nonnegative ρ γ hn
  have he' : ∀ i, Favorite w i (0 : Good) := by
    simpa only [γe] using relabel_common_favorite ρ γ he
  have hf' : IsLocalFloor w 0 (fun i => f (ρ i)) := by
    simpa only [γe] using relabel_local_floor ρ γ hf
  have hm' : EightMaximum w 0 (fun i => f (ρ i)) reverseOld 2 0 8 := by
    simpa only [γe, γx, ρr, ρt, hAlloc] using hm.relabel ρ γ
  have hT' : SeedSource w reverseOld 0 := by
    have hh := (seedSource_relabel_iff ρ γ v X 0).mpr (by simpa only [ρ0] using hT)
    simpa only [hAlloc] using hh
  have hB' : SeedSource w reverseOld 1 := by
    have hh := (seedSource_relabel_iff ρ γ v X 1).mpr (by simpa only [ρ1] using hB)
    simpa only [hAlloc] using hh
  have hBD' : StrictWholeEnvy w reverseOld 1 3 := by
    have hh := (strictWholeEnvy_relabel_iff ρ γ v X 1 3).mpr
      (by simpa only [ρ1,ρ3] using hBDedge)
    simpa only [hAlloc] using hh
  have hDC' : StrictWholeEnvy w reverseOld 3 2 := by
    have hh := (strictWholeEnvy_relabel_iff ρ γ v X 3 2).mpr
      (by simpa only [ρ3,ρ2] using hDCedge)
    simpa only [hAlloc] using hh
  have hNoBC' : ¬ StrictWholeEnvy w reverseOld 1 2 := by
    intro hbad
    apply hNoBC
    have hh := (strictWholeEnvy_relabel_iff ρ γ v X 1 2).mp
      (by simpa only [hAlloc] using hbad)
    simpa only [ρ1,ρ2] using hh
  have hPA' : MarkDebt w reverseOld 8 1 0 4 := by
    have hh := (markDebt_relabel_iff ρ γ v X 8 1 0 4).mpr
      (by simpa only [ρ1,ρ0,γ4,γ8] using hPA)
    simpa only [hAlloc] using hh
  have hCU'' : MarkDebt w reverseOld 8 0 2 1 := by
    have hh := (markDebt_relabel_iff ρ γ v X 8 0 2 1).mpr
      (by simpa only [ρ0,ρ2,γ1,γ8] using hCU')
    simpa only [hAlloc] using hh
  have hTmem : ∀ g ∈ ({1,2,3} : Finset Good), γ g ∈ X t := by
    intro g hg
    have hg' : g ∈ relabelAllocation ρ γ X 0 := by
      rw [hAlloc]
      exact hg
    have hh := (mem_image_symm_iff γ (X (ρ 0)) g).mp hg'
    simpa only [ρ0] using hh
  have hSole' : ∀ i, i ≠ 2 → ∀ g ∈ ({1,2,3} : Finset Good),
      w i g + w i 8 ≤ value w i (reverseOld i) := by
    intro i hi g hg
    have hir : ρ i ≠ r := by
      intro hEq
      apply hi
      apply ρ.injective
      simpa only [ρ2] using hEq
    have hpaid := hSole (ρ i) hir (γ g) (hTmem g hg)
    have hreceipt : value w i (reverseOld i) = value v (ρ i) (X (ρ i)) := by
      rw [← hAlloc]
      exact value_relabel_receipt ρ γ v X i
    rw [hreceipt]
    simpa only [w,relabelValuation,γ8] using hpaid
  have hMax' : ∀ g ∈ ({1,2,3} : Finset Good), w 2 g ≤ w 2 1 := by
    intro g hg
    simpa only [w,relabelValuation,ρ2,γ1] using hMax (γ g) (hTmem g hg)
  have hOrder' : w 1 3 ≤ w 1 2 := by
    simpa only [w,relabelValuation,ρ1] using hOrder
  have hQOrder' : w 1 7 ≤ w 1 6 := by
    have hg' : (7 : Good) ∈ relabelAllocation ρ γ X 3 := by
      rw [hAlloc]
      exact (show (7 : Good) ∈ ({6,7} : Finset Good) by decide)
    have hgD : γ 7 ∈ X D := by
      have hh := (mem_image_symm_iff γ (X (ρ 3)) 7).mp hg'
      simpa only [ρ3] using hh
    simpa only [w,relabelValuation,ρ1,γ6] using hQMax (γ 7) hgD
  exact unrelabel_complete_efx ρ γ
    (indirect_c_complete_of_normalized_graph_from_start finish hn' he' hf' hm' hT' hB'
      hBD' hDC' hNoBC' hPA' hCU'' hSole' hMax' hOrder' hQOrder')

end Pro4AllShared
