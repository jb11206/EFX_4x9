import Pro4AllShared.EightSafeTwoBareNonsourceRouter
import Pro4AllShared.EightGraphLabels
import Pro4AllShared.EightTwoIndirectRetainedFinishA
import Pro4AllShared.EightTwoIndirectOmittedA
import Pro4AllShared.EightSafeTwoDirectInvoice

/-!
# Original-label indirect strict-refund invoice

The original literal B-erasure is named 1. Among its two remaining labels
the larger A-price is named 2 (stable tie convention). If the original
erasure is greatest at A, use the greatest-omitted proof. Otherwise the
physical rotation of normalized indices 1,2,3 invokes the retained proof.
-/

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

def SafeTwoIndirectOmittedVoucher : Prop :=
  ∀ {v : Valuation} {f : Agent → ℝ},
    Nonnegative v → (∀ i, Favorite v i (0 : Good)) → IsLocalFloor v 0 f →
    EightMaximum v 0 f safeOld 2 0 8 → SafeMixed v →
    (∀ c ∈ ({2,3} : Finset Good), v 0 c ≤ v 0 1) →
    v 0 0 ≤ value v 0 (safeOld 0) →
    value v 0 (safeOld 0) < value v 0 ({6,7} : Finset Good) →
    value v 0 ({6,7} : Finset Good) < value v 0 ({5,1} : Finset Good) →
    value v 1 (safeOld 1) < value v 1 ({2,3,8} : Finset Good) →
    v 1 8 ≤ v 1 5 →
    v 2 0 < value v 2 ({4,8} : Finset Good) →
    value v 2 (safeOld 1) ≤ v 2 0 →
    value v 3 (safeOld 3) < v 3 0 → HasCompleteEFX v

def SafeTwoIndirectRetainedVoucher : Prop :=
  ∀ {v : Valuation} {f : Agent → ℝ},
    Nonnegative v → (∀ i, Favorite v i (0 : Good)) → IsLocalFloor v 0 f →
    EightMaximum v 0 f safeOld 2 0 8 → SafeMixed v →
    v 0 0 ≤ value v 0 (safeOld 0) →
    value v 0 (safeOld 0) < value v 0 ({6,7} : Finset Good) →
    value v 0 ({6,7} : Finset Good) < value v 0 ({5,1} : Finset Good) →
    v 0 2 ≤ v 0 1 →
    value v 0 (safeOld 1) ≤ value v 0 (safeOld 0) →
    value v 1 (safeOld 1) < value v 1 ({1,2,8} : Finset Good) →
    v 2 0 < value v 2 ({4,8} : Finset Good) →
    value v 2 (safeOld 1) ≤ v 2 0 →
    value v 3 (safeOld 3) < v 3 0 → HasCompleteEFX v

private theorem safe_two_indirect_normal_relabel
    (omitted : SafeTwoIndirectOmittedVoucher)
    (retained : SafeTwoIndirectRetainedVoucher)
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (hm : EightMaximum v 0 f safeOld 2 0 8)
    (hmix : SafeMixed v)
    (hA0 : v 0 0 ≤ value v 0 (safeOld 0))
    (hAQ : value v 0 (safeOld 0) < value v 0 ({6,7} : Finset Good))
    (hAq : value v 0 ({6,7} : Finset Good) < v 0 5 + v 0 2)
    (hAz : v 0 3 ≤ v 0 2)
    (hPA : value v 0 (safeOld 1) ≤ value v 0 (safeOld 0))
    (hBx : value v 1 (safeOld 1) < value v 1 ({2,3,8} : Finset Good))
    (hBq : v 1 8 ≤ v 1 5)
    (hC : v 2 0 < value v 2 ({4,8} : Finset Good))
    (hCP : value v 2 (safeOld 1) ≤ v 2 0)
    (hDlow : value v 3 (safeOld 3) < v 3 0) : HasCompleteEFX v := by
  classical
  by_cases hAm : v 0 2 ≤ v 0 1
  · apply omitted hn he hf hm hmix _ hA0 hAQ _ hBx hBq hC hCP hDlow
    · intro c hc
      have hh : c = 2 ∨ c = 3 := by simpa using hc
      rcases hh with rfl | rfl
      · exact hAm
      · exact hAz.trans hAm
    · norm_num [value] at hAq ⊢
      linarith
  let ρ : Equiv.Perm Agent := Equiv.refl _
  let γ : Equiv.Perm Good := (Equiv.swap 1 2).trans (Equiv.swap 1 3)
  have γ0 : γ 0 = 0 := by decide
  have γ1 : γ 1 = 2 := by decide
  have γ2 : γ 2 = 3 := by decide
  have γ4 : γ 4 = 4 := by decide
  have γ5 : γ 5 = 5 := by decide
  have γ8 : γ 8 = 8 := by decide
  have e0 : γ.symm 0 = 0 := by decide
  have x8 : γ.symm 8 = 8 := by decide
  have hAlloc : relabelAllocation ρ γ safeOld = safeOld := by
    funext i
    fin_cases i <;> decide
  let w := relabelValuation ρ γ v
  have hn' : Nonnegative w := relabel_nonnegative ρ γ hn
  have he' : ∀ i, Favorite w i (0 : Good) := by
    simpa only [e0] using relabel_common_favorite ρ γ he
  have hf' : IsLocalFloor w 0 f := by
    simpa [e0,ρ] using relabel_local_floor ρ γ hf
  have hm' : EightMaximum w 0 f safeOld 2 0 8 := by
    simpa [e0,x8,ρ,hAlloc] using hm.relabel ρ γ
  have packet (i j : Agent) : value w i (safeOld j) = value v i (safeOld j) := by
    nth_rw 1 [← hAlloc]
    change value (relabelValuation ρ γ v) i ((safeOld (ρ j)).image γ.symm) =
      value v (ρ i) (safeOld (ρ j))
    exact value_relabel_bundle ρ γ v i (safeOld (ρ j))
  have mixed' : SafeMixed w := by
    intro i z hz
    rw [packet]
    have hz' : γ z ∈ ({1,2,3} : Finset Good) := by
      have hb : z ∈ relabelAllocation ρ γ safeOld 0 := by
        rw [hAlloc]
        exact hz
      exact (mem_image_symm_iff γ (safeOld (ρ 0)) z).mp hb
    change v i (γ z) + v i (γ 8) ≤ value v i (safeOld i)
    rw [γ8]
    exact hmix i (γ z) hz'
  apply unrelabel_complete_efx ρ γ
  apply retained hn' he' hf' hm' mixed'
  · simpa [packet,w,relabelValuation,ρ,γ0] using hA0
  · simpa only [show ({6,7} : Finset Good) = safeOld 3 from rfl, packet] using hAQ
  · rw [show ({6,7} : Finset Good) = safeOld 3 from rfl,packet]
    simpa [w,relabelValuation,ρ,γ1,γ5,safeOld,value,add_comm] using hAq
  · simpa [w,relabelValuation,ρ,γ2,γ1] using hAz
  · simpa only [packet] using hPA
  · rw [packet]
    simpa [w,relabelValuation,ρ,γ1,γ2,γ8,value] using hBx
  · simpa [w,relabelValuation,ρ,γ0,γ4,γ8,value] using hC
  · simpa [packet,w,relabelValuation,ρ,γ0] using hCP
  · simpa [packet,w,relabelValuation,ρ,γ0] using hDlow

theorem safe_two_indirect_invoice_of_normalized_vouchers
    (omitted : SafeTwoIndirectOmittedVoucher)
    (retained : SafeTwoIndirectRetainedVoucher) : SafeTwoBareIndirectPriceTarget := by
  classical
  intro v e f X r t B D x p q m hn he hf hm hT hBr hBt hB hDr hDt hBD
    hP hpq hrefund hmix hmT hcrop hpair hAD hDC hA0 _hBQ a ha hcharge
  have hp : p ∈ X B := by simp [hP]
  obtain ⟨d,hd⟩ := (EightFrame.ofLocal hm.state).nonempty D
  obtain ⟨ρ,γ,ρ0,ρ1,ρ2,ρ3,γ0,γ1,γ4,γ6,γ8,hA,hRank,_⟩ :=
    exists_triple_pair_labeling_ordered hm.state hBr hBt hDr hDt hBD hmT hp hd t
  have hq : q ∈ X B := by simp [hP]
  have hq' : γ.symm q ∈ relabelAllocation ρ γ X 1 := by
    change γ.symm q ∈ (X (ρ 1)).image γ.symm
    exact Finset.mem_image.mpr ⟨q, by simpa only [ρ1] using hq, rfl⟩
  have hq5 : γ.symm q = 4 ∨ γ.symm q = 5 := by
    simpa [hA, reverseOld] using hq'
  have γ5 : γ 5 = q := by
    rcases hq5 with h | h
    · exact False.elim (hpq (by simpa only [Equiv.apply_symm_apply, γ4] using
        (congrArg γ h).symm))
    · simpa only [Equiv.apply_symm_apply] using (congrArg γ h).symm
  have hAs : relabelAllocation ρ γ X = safeOld := hA
  have γe : γ.symm e = 0 := by rw [← γ0]; simp
  have γx : γ.symm x = 8 := by rw [← γ8]; simp
  have ρr : ρ.symm r = 2 := by rw [← ρ2]; simp
  have ρt : ρ.symm t = 0 := by rw [← ρ0]; simp
  let w := relabelValuation ρ γ v
  let f' : Agent → ℝ := fun i => f (ρ i)
  have hn' : Nonnegative w := relabel_nonnegative ρ γ hn
  have he' : ∀ i, Favorite w i (0 : Good) := by
    simpa only [γe] using relabel_common_favorite ρ γ he
  have hf' : IsLocalFloor w 0 f' := by
    simpa only [γe] using relabel_local_floor ρ γ hf
  have hm' : EightMaximum w 0 f' safeOld 2 0 8 := by
    simpa only [γe, γx, ρr, ρt, hAs] using hm.relabel ρ γ
  have packet (i j : Agent) :
      value w i (safeOld j) = value v (ρ i) (X (ρ j)) := by
    rw [← hAs]
    exact value_relabel_bundle ρ γ v i (X (ρ j))
  have hB' : SeedSource w safeOld 1 := by
    have hh := (seedSource_relabel_iff ρ γ v X 1).mpr
      (by simpa only [ρ1] using hB)
    simpa only [hAs] using hh
  have mixed' : SafeMixed w := by
    intro i z hz
    have hzNew : z ∈ relabelAllocation ρ γ X 0 := by
      simpa [hAs, safeOld] using hz
    have hzT : γ z ∈ X t := by
      simpa only [ρ0] using
        (mem_image_symm_iff γ (X (ρ 0)) z).mp hzNew
    change v (ρ i) (γ z) + v (ρ i) (γ 8) ≤ value w i (safeOld i)
    rw [packet, γ8]
    exact hmix (ρ i) (γ z) hzT
  have hpair' : MarkDebt w safeOld 8 1 2 4 := by
    have hh := (markDebt_relabel_iff ρ γ v X 8 1 2 4).mpr
      (by simpa only [γ8,ρ1,ρ2,γ4] using hpair)
    simpa only [hAs] using hh
  have crop (i : Agent) : value w i ({2,3,8} : Finset Good) =
      value v (ρ i) (insert x ((X t).erase m)) := by
    have hh := safe_two_pro_value_relabel_crop ρ γ v X i 0 8 1
    have hset : insert (8 : Good) (({1,2,3} : Finset Good).erase 1) = {2,3,8} := by decide
    rw [hAs, show safeOld (0 : Agent) = ({1,2,3} : Finset Good) from rfl,
      hset, ρ0, γ8, γ1] at hh
    exact hh
  have hc' : value w 1 (safeOld 1) < value w 1 ({2,3,8} : Finset Good) := by
    rw [crop,packet,ρ1]
    exact hcrop
  have aRet : γ.symm a = 2 ∨ γ.symm a = 3 := by
    have ha' : γ.symm a ∈ relabelAllocation ρ γ X 0 := by
      change γ.symm a ∈ (X (ρ 0)).image γ.symm
      exact Finset.mem_image.mpr ⟨a,by simpa only [ρ0] using (Finset.mem_of_mem_erase ha),rfl⟩
    have ha'' : γ.symm a ∈ ({1,2,3} : Finset Good) := by simpa [hAs,safeOld] using ha'
    have hne : γ.symm a ≠ 1 := by
      intro h
      apply (Finset.mem_erase.mp ha).1
      simpa only [Equiv.apply_symm_apply,γ1] using congrArg γ h
    simpa [hne] using ha''
  have hAz : w 0 3 ≤ w 0 2 := by simpa [w,relabelValuation,ρ0] using hRank
  have hCharge : value w 0 ({6,7} : Finset Good) < w 0 5 + w 0 2 := by
    change value w 0 (safeOld 3) < _
    have hv := hcharge
    rw [← ρ0, ← ρ3, ← packet 0 3] at hv
    have hqa : v (ρ 0) q + v (ρ 0) a = w 0 5 + w 0 (γ.symm a) := by
      simp [w,relabelValuation,γ5]
    rw [hqa] at hv
    rcases aRet with h | h
    · simpa [h] using hv
    · rw [h] at hv
      exact hv.trans_le (by linarith)
  have hA0' : w 0 0 ≤ value w 0 (safeOld 0) := by
    rw [packet]
    simpa [w,relabelValuation,ρ0,γ0] using hA0
  have hAQ' : value w 0 (safeOld 0) < value w 0 ({6,7} : Finset Good) := by
    rw [show ({6,7} : Finset Good) = safeOld 3 from rfl,packet,packet,ρ0,ρ3]
    exact hAD
  have hPA' : value w 0 (safeOld 1) ≤ value w 0 (safeOld 0) := le_of_not_gt (hB' 0)
  have hBq' : w 1 8 ≤ w 1 5 := by
    simpa [w,relabelValuation,ρ1,γ5,γ8] using hrefund
  have hC' : w 2 0 < value w 2 ({4,8} : Finset Good) := by
    simpa [value,safeOld] using hpair'.2.2
  have hCP' : value w 2 (safeOld 1) ≤ w 2 0 := by
    have hh := le_of_not_gt (hB' 2)
    simpa [StrictWholeEnvy,safeOld,value] using hh
  have hDlow' : value w 3 (safeOld 3) < w 3 0 := by
    rw [packet]
    simpa [w,relabelValuation,StrictWholeEnvy,hm.state.bare,value,ρ3,γ0] using hDC
  exact unrelabel_complete_efx ρ γ (safe_two_indirect_normal_relabel omitted retained hn' he' hf' hm' mixed'
    hA0' hAQ' hCharge hAz hPA' hc' hBq' hC' hCP' hDlow')

theorem safe_two_indirect_invoice_complete : SafeTwoBareIndirectPriceTarget :=
  safe_two_indirect_invoice_of_normalized_vouchers
    complete_safe_two_indirect_greatest_omitted
    complete_safe_two_indirect_retained_refund

theorem safeTwoBareNonsource_complete : SafeTwoBareNonsourceTarget :=
  safeTwoBareNonsource_of_indirect safe_two_indirect_invoice_complete

/-- Fully checked three-field record. The two-source branch includes the
actual weak-price tie and uses no inherited unsafe completion callback. -/
theorem safeZeroOne_complete : SafeZeroOneCompletion :=
  safeZeroOne_of_bare_nonsource safeTwoBareNonsource_complete

#print axioms safe_two_indirect_invoice_complete
#print axioms safeTwoBareNonsource_complete
#print axioms safeZeroOne_complete

end Pro4AllShared
