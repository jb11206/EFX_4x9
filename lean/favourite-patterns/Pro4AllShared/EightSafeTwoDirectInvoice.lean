import Pro4AllShared.EightSafeTwoBareNonsourceRouter
import Pro4AllShared.EightSafeTwoNonsourceDirectScalar
import Pro4AllShared.EightSafeTwoDirectNativeQ
import Pro4AllShared.EightGraphLabels
import Pro4AllShared.EightSafeTwoDirectHardD

/-!
# Original-physical direct strict-refund invoice

The original direct invoice is routed to the verified large D-floor scalar
cut; otherwise an attained D maximum lies in old Q, and the retained T
label is chosen at maximal original D price. The remaining literal a+m+s shield/spend is independently proved in
EightSafeTwoDirectHardD and is discharged here.
-/

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

def SafeTwoDirectHardVoucher : Prop :=
  ∀ {v : Valuation} {f : Agent → ℝ},
    Nonnegative v → (∀ i, Favorite v i (0 : Good)) → IsLocalFloor v 0 f →
    v 2 0 < v 2 4 + v 2 8 →
    v 2 0 ≤ v 2 6 + v 2 7 →
    v 2 7 ≤ v 2 8 →
    v 2 5 ≤ v 2 8 →
    v 2 2 + v 2 1 ≤ v 2 0 →
    v 2 2 + v 2 8 ≤ v 2 0 →
    v 2 1 + v 2 8 ≤ v 2 0 →
    v 2 3 + v 2 8 ≤ v 2 0 →
    v 1 0 ≤ v 1 4 + v 1 5 →
    v 1 3 ≤ v 1 4 →
    v 1 8 ≤ v 1 5 →
    v 3 0 ≤ v 3 6 + v 3 5 →
    v 3 6 + v 3 5 < v 3 2 + v 3 1 + v 3 7 →
    v 3 3 ≤ v 3 5 →
    v 3 8 ≤ v 3 5 →
    v 3 4 ≤ v 3 6 →
    v 3 5 ≤ v 3 6 →
    HasCompleteEFX v

theorem safe_two_direct_invoice_of_hard_voucher
    (hard : SafeTwoDirectHardVoucher) : SafeTwoBareDirectInvoiceTarget := by
  classical
  intro v e f X r t B D x p q m hn he hf hm hT hBr hBt hB hDr hDt hBD
    hP hpq hrefund hmix hmT hcrop hpair hAC hCD _hAD _hBQ
    a b ha hb hab hTab hcharge _hInvoice
  let R : Finset Good := insert x ((X t).erase m)
  let Z : Finset Good := insert m (X B)
  have label (d : Good) (hd : d ∈ X D) :
      ∃ ρ : Equiv.Perm Agent, ∃ γ : Equiv.Perm Good,
        ρ 0 = t ∧ ρ 1 = B ∧ ρ 2 = r ∧ ρ 3 = D ∧
        γ 0 = e ∧ γ 1 = m ∧ γ 4 = p ∧ γ 5 = q ∧ γ 6 = d ∧ γ 8 = x ∧
        relabelAllocation ρ γ X = safeOld ∧ v D (γ 3) ≤ v D (γ 2) := by
    have hp : p ∈ X B := by simp [hP]
    obtain ⟨ρ,γ,ρ0,ρ1,ρ2,ρ3,γ0,γ1,γ4,γ6,γ8,hA,hRank,_⟩ :=
      exists_triple_pair_labeling_ordered hm.state hBr hBt hDr hDt hBD hmT hp hd D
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
    exact ⟨ρ,γ,ρ0,ρ1,ρ2,ρ3,γ0,γ1,γ4,γ5,γ6,γ8,hA,hRank⟩
  have hd : ∃ d ∈ X D, (¬ f D ≤ max (value v D R) (value v D Z)) →
      v D d = f D := by
    by_cases hF : f D ≤ max (value v D R) (value v D Z)
    · obtain ⟨d,hd⟩ := (EightFrame.ofLocal hm.state).nonempty D
      exact ⟨d,hd,fun hn => False.elim (hn hF)⟩
    · obtain ⟨d,hd0,hdv⟩ := (hf D).1
      have abs {S : Finset Good} (hdS : d ∈ S)
          (hs : value v D S ≤ max (value v D R) (value v D Z)) : False := by
        have hh := value_mono_nonnegative hn D (Finset.singleton_subset_iff.mpr hdS)
        have hh' : v D d ≤ value v D S := by simpa [value] using hh
        exact hF (hdv ▸ (hh'.trans hs))
      have hdR : d ∉ R := fun h => abs h (le_max_left _ _)
      have hdZ : d ∉ Z := fun h => abs h (le_max_right _ _)
      have hdx : d ≠ x := by
        intro h
        exact hdR (by simp [R,h])
      have hdm : d ≠ m := by
        intro h
        exact hdZ (by simp [Z,h])
      have hFnot : d ∉ ({x} : Finset Good) := by simpa using hdx
      obtain ⟨i, hi, _⟩ := hm.state.inventory.owned d hFnot
      have hroles := four_agent_roles_exhaust t B r D hBt.symm hm.state.triple_ne
        hDt.symm hBr hBD hDr.symm
      have hiD : i = D := by
        rcases hroles i with ht | hB' | hr | hD
        · subst i
          exact False.elim (hdR (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hdm,hi⟩)))
        · subst i
          exact False.elim (hdZ (Finset.mem_insert_of_mem hi))
        · subst i
          exact False.elim (hd0 (by simpa [hm.state.bare] using hi))
        · exact hD
      exact ⟨d,hiD ▸ hi,fun _ => hdv⟩
  obtain ⟨d,hdQ,hdmax⟩ := hd
  obtain ⟨ρ,γ,ρ0,ρ1,ρ2,ρ3,γ0,γ1,γ4,γ5,γ6,γ8,hA,hRank⟩ := label d hdQ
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
    simpa only [γe, γx, ρr, ρt, hA] using hm.relabel ρ γ
  have packet (i j : Agent) :
      value w i (safeOld j) = value v (ρ i) (X (ρ j)) := by
    rw [← hA]
    exact value_relabel_bundle ρ γ v i (X (ρ j))
  have hT' : SeedSource w safeOld 0 := by
    have hh := (seedSource_relabel_iff ρ γ v X 0).mpr
      (by simpa only [ρ0] using hT)
    simpa only [hA] using hh
  have hB' : SeedSource w safeOld 1 := by
    have hh := (seedSource_relabel_iff ρ γ v X 1).mpr
      (by simpa only [ρ1] using hB)
    simpa only [hA] using hh
  have mixed' : SafeMixed w := by
    intro i z hz
    have hzNew : z ∈ relabelAllocation ρ γ X 0 := by
      simpa [hA, safeOld] using hz
    have hzT : γ z ∈ X t := by
      simpa only [ρ0] using
        (mem_image_symm_iff γ (X (ρ 0)) z).mp hzNew
    change v (ρ i) (γ z) + v (ρ i) (γ 8) ≤ value w i (safeOld i)
    rw [packet, γ8]
    exact hmix (ρ i) (γ z) hzT
  have edge (i j : Agent) (hh : StrictWholeEnvy v X (ρ i) (ρ j)) :
      StrictWholeEnvy w safeOld i j := by
    simpa only [hA] using (strictWholeEnvy_relabel_iff ρ γ v X i j).mpr hh
  have hAC' : StrictWholeEnvy w safeOld 0 2 := edge 0 2
    (by simpa only [ρ0,ρ2] using hAC)
  have hCD' : StrictWholeEnvy w safeOld 2 3 := edge 2 3
    (by simpa only [ρ2,ρ3] using hCD)
  have hpair' : MarkDebt w safeOld 8 1 2 4 := by
    have hh := (markDebt_relabel_iff ρ γ v X 8 1 2 4).mpr
      (by simpa only [γ8,ρ1,ρ2,γ4] using hpair)
    simpa only [hA] using hh
  have crop (i : Agent) : value w i ({2,3,8} : Finset Good) =
      value v (ρ i) R := by
    have hh := safe_two_pro_value_relabel_crop ρ γ v X i 0 8 1
    have hset : insert (8 : Good) (({1,2,3} : Finset Good).erase 1) = {2,3,8} := by decide
    rw [hA, show safeOld (0 : Agent) = ({1,2,3} : Finset Good) from rfl,
      hset, ρ0, γ8, γ1] at hh
    exact hh
  have hc' : value w 1 ({4,5} : Finset Good) < value w 1 {2,3,8} := by
    rw [crop, ρ1, ← show value w 1 (safeOld 1) = value w 1 ({4,5} : Finset Good) from rfl, packet, ρ1]
    exact hcrop
  have zval (i : Agent) : value w i ({4,5,1} : Finset Good) = value v (ρ i) Z := by
    have hh := value_relabel_bundle ρ γ v i Z
    have hz : Z = ({p,q,m} : Finset Good) := by
      rw [show Z = insert m (X B) from rfl,hP]
      ext g; simp; tauto
    have hA' : ({4,5,1} : Finset Good) = Z.image γ.symm := by
      rw [hz]
      simp [← γ4, ← γ5, ← γ1]
    rw [hA']
    exact hh
  apply unrelabel_complete_efx ρ γ
  by_cases hFloor : f D ≤ max (value v D R) (value v D Z)
  · apply safe_two_nonsource_direct_scalar_normal hn' he' hf' hm' hT' hB' mixed' hAC' hCD' hc'
    simpa [f',crop,zval,ρ3] using hFloor
  have hd6 : w 3 6 = f D := by
    simpa [w,relabelValuation,ρ3,γ6] using hdmax hFloor
  have hDnative (g : Good) (hg : g ≠ 0) : w 3 g ≤ w 3 6 := by
    rw [hd6]
    change v (ρ 3) (γ g) ≤ f D
    rw [ρ3]
    exact (hf D).2 (γ g) (fun h => hg (γ.injective (h.trans γ0.symm)))
  have hRlow : value w 3 ({2,3,8} : Finset Good) < w 3 6 := by
    rw [crop,ρ3,hd6]
    exact (lt_of_not_ge hFloor).trans_le' (le_max_left _ _)
  have hZlow : value w 3 ({4,5,1} : Finset Good) < w 3 6 := by
    rw [zval,ρ3,hd6]
    exact (le_max_right _ _).trans_lt (lt_of_not_ge hFloor)
  have aRet : γ.symm a = 2 ∨ γ.symm a = 3 := by
    have ha' : γ.symm a ∈ relabelAllocation ρ γ X 0 := by
      change γ.symm a ∈ (X (ρ 0)).image γ.symm
      exact Finset.mem_image.mpr ⟨a,by simpa only [ρ0] using (Finset.mem_of_mem_erase ha),rfl⟩
    have ha'' : γ.symm a ∈ ({1,2,3} : Finset Good) := by simpa [hA,safeOld] using ha'
    have hne : γ.symm a ≠ 1 := by
      intro h
      apply (Finset.mem_erase.mp ha).1
      simpa only [Equiv.apply_symm_apply,γ1] using congrArg γ h
    simpa [hne] using ha''
  have hCharge : w 3 6 + w 3 7 < w 3 2 + w 3 5 := by
    have hv := hcharge
    rw [← ρ3, ← packet 3 3] at hv
    have hqa : v (ρ 3) a + v (ρ 3) q = w 3 (γ.symm a) + w 3 5 := by
      simp [w,relabelValuation,γ5]
    rw [hqa] at hv
    norm_num [safeOld,value] at hv
    have hh : w 3 3 ≤ w 3 2 := by simpa [w,relabelValuation,ρ3] using hRank
    rcases aRet with h | h
    · simpa [h] using hv
    · rw [h] at hv
      linarith
  have hAdef : value w 0 ({1,2,3} : Finset Good) < w 0 0 := by
    simpa [StrictWholeEnvy,safeOld,value] using hAC'
  have hCpx : w 2 0 < w 2 4 + w 2 8 := by simpa [safeOld,value] using hpair'.2.2
  have hCqs : w 2 0 ≤ w 2 6 + w 2 7 := by
    exact (show w 2 0 < w 2 6 + w 2 7 by simpa [StrictWholeEnvy,safeOld,value] using hCD').le
  have hDF : w 3 0 ≤ w 3 6 + w 3 7 := by
    by_contra! hdebt
    have hDC : StrictWholeEnvy w safeOld 3 2 := by simpa [StrictWholeEnvy,safeOld,value] using hdebt
    exact hm'.envy_acyclic 2 (Relation.TransGen.tail (Relation.TransGen.single hCD') hDC)
  by_cases hSoft : w 2 7 ≤ w 2 8 → w 3 2 + w 3 1 + w 3 7 ≤ w 3 6 + w 3 5
  · exact safe_two_direct_nonsource_native_q_quote hn' he' hf' hm' hT' mixed'
      hAdef hCpx hDF hDnative hRlow hZlow hCharge hSoft
  have hhard : w 2 7 ≤ w 2 8 ∧ w 3 6 + w 3 5 < w 3 2 + w 3 1 + w 3 7 := by
    push_neg at hSoft
    exact hSoft
  have hBP : w 1 0 ≤ w 1 4 + w 1 5 := by
    by_contra! hdebt
    apply hm'.no_pair_debt_along_reach hn' hf' (by decide) (by decide) hpair'
    apply Relation.ReflTransGen.single
    simpa [StrictWholeEnvy,safeOld,value] using hdebt
  have hCx : w 2 5 ≤ w 2 8 := by
    have h := le_of_not_gt (hB' 2)
    norm_num [StrictWholeEnvy,safeOld,value] at h
    linarith
  have hBxp : w 1 8 ≤ w 1 5 := by
    simpa [w,relabelValuation,ρ1,γ5,γ8] using hrefund
  have hCam := hm'.state.efx 2 0 3 (by decide)
  have hCax := mixed' 2 2 (by decide)
  have hCmx := mixed' 2 1 (by decide)
  have hCbx := mixed' 2 3 (by decide)
  norm_num [safeOld,value] at hCam hCax hCmx hCbx
  have dq := hDnative 5 (by decide)
  have da := hDnative 2 (by decide)
  have dp := hDnative 4 (by decide)
  have nb := hn' 3 3
  have nx := hn' 3 8
  have ns := hn' 3 7
  norm_num [value] at hRlow
  have hDq : w 3 3 + w 3 8 + w 3 7 < w 3 5 := by linarith
  have hDR : w 3 0 ≤ w 3 6 + w 3 5 := by linarith
  by_cases hbP : w 1 3 ≤ w 1 4
  · exact hard hn' he' hf' hCpx hCqs hhard.1 hCx (by linarith)
      hCax hCmx hCbx hBP hbP hBxp hDR hhard.2 (by linarith) (by linarith) dp dq
  · apply safe_all_e_seven_of_disjoint (f := f')
      (Y := (![{0},{3,5},{4,8},{6,7}] : Agent → Finset Good)) (r := 0) hn' he' hf'
      (by decide) rfl (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith

theorem safe_two_direct_invoice_complete : SafeTwoBareDirectInvoiceTarget :=
  safe_two_direct_invoice_of_hard_voucher SafeTwoDirectHardD.complete

/-- The direct path is complete; this exposes only the independent via-D
original-price statement needed to finish bare-nonsource. -/
theorem safeTwoBareNonsource_of_indirect
    (indirect : SafeTwoBareIndirectPriceTarget) : SafeTwoBareNonsourceTarget :=
  safeTwoBareNonsource_of_two_price_leaves safe_two_direct_invoice_complete indirect

#print axioms safe_two_direct_invoice_complete
#print axioms safeTwoBareNonsource_of_indirect

end Pro4AllShared
