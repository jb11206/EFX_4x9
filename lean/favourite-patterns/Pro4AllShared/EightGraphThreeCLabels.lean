import Pro4AllShared.EightGraphThreeCBase

/-! Physical relabeling for the two actual-debt closures of the three-source
sole-C route. Only the original physical maxima and literal source marks
are renamed; no values are perturbed. UNCHECKED SOURCE. -/

set_option maxHeartbeats 0
set_option linter.unusedTactic false

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

theorem EightMaximum.complete_of_three_c_actual_debts
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B D : Agent} {x p a m₀ : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e) (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x)
    (hBr : B ≠ r) (hBt : B ≠ t) (hDr : D ≠ r) (hDt : D ≠ t) (hBD : B ≠ D)
    (hT : SeedSource v X t) (hB : SeedSource v X B) (hD : SeedSource v X D)
    (hBC : StrictWholeEnvy v X B r)
    (hpB : p ∈ X B) (haD : a ∈ X D)
    (hCase : (MarkDebt v X x B t p ∧ ∀ q ∈ X D, v r q ≤ v r a) ∨
      (MarkDebt v X x B D p ∧ MarkDebt v X x D t a))
    (hCU : MarkDebt v X x t r m₀)
    (hSole : ∀ i, i ≠ r → ∀ g ∈ X t, v i g + v i x ≤ value v i (X i)) :
    HasCompleteEFX v := by
  classical
  obtain ⟨m, hmT, hMax, hTie⟩ := exists_fixed_physical_max v r (X t)
    ((EightFrame.ofLocal hm.state).nonempty t)
  have hCU' : MarkDebt v X x t r m :=
    ⟨hm.state.triple_ne.symm, hmT,
      hCU.2.2.trans_le (by linarith [hMax m₀ hCU.2.1])⟩
  obtain ⟨ρ, γ, ρ0, ρ1, ρ2, ρ3, γ0, γ1, γ4, γ6, γ8,
      hAlloc0, hOrder, hOrderTie⟩ :=
    exists_triple_pair_labeling_ordered hm.state hBr hBt hDr hDt hBD
      hmT hpB haD D
  have hAlloc : relabelAllocation ρ γ X = safeOld := by
    simpa [reverseOld,safeOld] using hAlloc0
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
  have hm' : EightMaximum w 0 (fun i => f (ρ i)) safeOld 2 0 8 := by
    simpa only [γe,γx,ρr,ρt,hAlloc] using hm.relabel ρ γ
  have hT' : SeedSource w safeOld 0 := by
    have hh := (seedSource_relabel_iff ρ γ v X 0).mpr
      (by simpa only [ρ0] using hT)
    simpa only [hAlloc] using hh
  have hB' : SeedSource w safeOld 1 := by
    have hh := (seedSource_relabel_iff ρ γ v X 1).mpr
      (by simpa only [ρ1] using hB)
    simpa only [hAlloc] using hh
  have hD' : SeedSource w safeOld 3 := by
    have hh := (seedSource_relabel_iff ρ γ v X 3).mpr
      (by simpa only [ρ3] using hD)
    simpa only [hAlloc] using hh
  have hBC' : StrictWholeEnvy w safeOld 1 2 := by
    have hh := (strictWholeEnvy_relabel_iff ρ γ v X 1 2).mpr
      (by simpa only [ρ1,ρ2] using hBC)
    simpa only [hAlloc] using hh
  have hCU'' : MarkDebt w safeOld 8 0 2 1 := by
    have hh := (markDebt_relabel_iff ρ γ v X 8 0 2 1).mpr
      (by simpa only [ρ0,ρ2,γ1,γ8] using hCU')
    simpa only [hAlloc] using hh
  have hTmem : ∀ g ∈ ({1,2,3} : Finset Good), γ g ∈ X t := by
    intro g hg
    have hg' : g ∈ relabelAllocation ρ γ X 0 := by
      simpa only [hAlloc, show safeOld (0 : Agent) = ({1,2,3} : Finset Good) from rfl] using hg
    have hh := (mem_image_symm_iff γ (X (ρ 0)) g).mp hg'
    simpa only [ρ0] using hh
  have hSole' : ∀ i, i ≠ 2 → ∀ g ∈ ({1,2,3} : Finset Good),
      w i g + w i 8 ≤ value w i (safeOld i) := by
    intro i hi g hg
    have hir : ρ i ≠ r := by
      intro hEq
      apply hi
      apply ρ.injective
      simpa only [ρ2] using hEq
    have hpaid := hSole (ρ i) hir (γ g) (hTmem g hg)
    have hreceipt : value w i (safeOld i) = value v (ρ i) (X (ρ i)) := by
      rw [← hAlloc]
      exact value_relabel_receipt ρ γ v X i
    rw [hreceipt]
    simpa only [w,relabelValuation,γ8] using hpaid
  have hMax' : ∀ g ∈ ({1,2,3} : Finset Good), w 2 g ≤ w 2 1 := by
    intro g hg
    simpa only [w,relabelValuation,ρ2,γ1] using hMax (γ g) (hTmem g hg)
  have hOrder' : w 3 3 ≤ w 3 2 := by
    simpa only [w,relabelValuation,ρ3] using hOrder
  rcases hCase with ⟨hPA,hQMax⟩ | ⟨hPD,hQA⟩
  · have hPA' : MarkDebt w safeOld 8 1 0 4 := by
      have hh := (markDebt_relabel_iff ρ γ v X 8 1 0 4).mpr
        (by simpa only [ρ1,ρ0,γ4,γ8] using hPA)
      simpa only [hAlloc] using hh
    have hQOrder' : w 2 7 ≤ w 2 6 := by
      have hg' : (7 : Good) ∈ relabelAllocation ρ γ X 3 := by
        simpa only [hAlloc, show safeOld (3 : Agent) = ({6,7} : Finset Good) from rfl] using
          (show (7 : Good) ∈ ({6,7} : Finset Good) by decide)
      have hgD : γ 7 ∈ X D := by
        have hh := (mem_image_symm_iff γ (X (ρ 3)) 7).mp hg'
        simpa only [ρ3] using hh
      simpa only [w,relabelValuation,ρ2,γ6] using hQMax (γ 7) hgD
    exact unrelabel_complete_efx ρ γ
      (three_c_a_debt_complete_of_normalized_graph hn' he' hf' hm' hT' hB' hD'
        hBC' hPA' hCU'' hSole' hMax' hOrder' hQOrder')
  · have hPD' : MarkDebt w safeOld 8 1 3 4 := by
      have hh := (markDebt_relabel_iff ρ γ v X 8 1 3 4).mpr
        (by simpa only [ρ1,ρ3,γ4,γ8] using hPD)
      simpa only [hAlloc] using hh
    have hQA' : MarkDebt w safeOld 8 3 0 6 := by
      have hh := (markDebt_relabel_iff ρ γ v X 8 3 0 6).mpr
        (by simpa only [ρ3,ρ0,γ6,γ8] using hQA)
      simpa only [hAlloc] using hh
    exact unrelabel_complete_efx ρ γ
      (three_c_d_debt_complete_of_normalized_graph hn' he' hf' hm' hT' hB' hD'
        hBC' hPD' hQA' hCU'' hSole' hMax' hOrder')

end Pro4AllShared

