import Pro4AllShared.EightSafeTwoProLabels

/-!
# The old-pair endpoint of the safe zero/one source circuit

This module exports only the strict-refund/new-Q-holder-veto wing of
`SafeZeroOneCompletion.two`, with K equal to the OLD other pair holder D.
The literal path is either A -> D (new Q holder A), or A -> C -> D
(new Q holder C), where A=t, B is the old P source, and C=r holds bare e.
The public statement keeps x_B < q_B and the actual physical refund veto.
It does not discharge the K=C wing, either three-source field, or the
whole `SafeZeroOneCompletion` record.

The private cash calculation is stronger inside these two topologies.
Put R = T.erase m + x and Z = P + m. The old pair endpoint D chooses the
larger whole R/Z, and B takes the other. A/C keep Q/e in path order.
Actual pair spends establish the external Z-head bounds using the
existing safe recut, all-e seven/eight, and exact clipped-progress moves
from hand Chapters 1 and 2. No refund-head payment is assumed.

All labels below denote distinct physical goods. The normalization is a
bijection of the original rows/goods, never a price perturbation. Every
head is a literal erasure; zero-valued deletions and whole-choice ties
remain included. There is no hypothesis on the total number of sources.

Pinned source base: ed751d8c30a86b36077e87cc61cfd58cd191fbd1.
Target: Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
Validation status: SOURCE-ONLY. The required compiler is unavailable in
the authoring workspace; no compiler or `#print axioms` output is claimed.
-/

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

namespace SafeTwoPairEndpoint

macro "pro_pair_static_complete" : tactic => `(tactic|
  (apply complete_of_disjoint_cover (by decide)
   intro g
   fin_cases g <;> first
   | exact ⟨0, by decide⟩
   | exact ⟨1, by decide⟩
   | exact ⟨2, by decide⟩
   | exact ⟨3, by decide⟩))


/-- The actual safe crop at B buys every old receipt-valued deletion. -/
private theorem crop_heads
    {v : Valuation} {f : Agent → ℝ}
    (hm : EightMaximum v 0 f safeOld 2 0 8) (hmix : SafeMixed v)
    (i : Agent) :
    HeadBound v i ({2,3,8} : Finset Good) (value v i (safeOld i)) := by
  have h := safe_replacement_triple_heads hm hmix (m := 1) (by decide) i
  have hs : insert (8 : Good) (({1,2,3} : Finset Good).erase 1) = {2,3,8} := by
    decide
  rwa [hs] at h

/-- The old T owner buys every head of P plus the actual omitted T mark.
Each proposed strict veto gives the vetoing row its physical pair and B
the original safe crop; the other rows keep their old packets. -/
theorem a_residual_heads
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (hf : IsLocalFloor v 0 f)
    (hm : EightMaximum v 0 f safeOld 2 0 8)
    (hB : SeedSource v safeOld 1) (hmix : SafeMixed v)
    (hcrop : value v 1 ({4,5} : Finset Good) < value v 1 {2,3,8}) :
    HeadBound v 0 ({4,5,1} : Finset Good) (value v 0 {1,2,3}) := by
  classical
  have hP : value v 0 ({4,5} : Finset Good) ≤ value v 0 {1,2,3} := by
    have h := le_of_not_gt (hB 0)
    simpa [StrictWholeEnvy, safeOld] using h
  have hcap (g : Good) (hg : g ∈ ({4,5} : Finset Good)) :
      v 0 1 + v 0 g ≤ value v 0 {1,2,3} := by
    by_contra! hbad
    have hg1 : g ≠ (1 : Good) := by
      fin_cases g <;> norm_num at hg <;> norm_num
    let Y : Agent → Finset Good := ![{1,g},{2,3,8},{0},{6,7}]
    have hmono : ∀ i, value v i (safeOld i) ≤ value v i (Y i) := by
      intro i
      fin_cases i
      · simpa [Y, safeOld, value, hg1, hg1.symm] using hbad.le
      · simpa [Y, safeOld] using hcrop.le
      · simp [Y, safeOld]
      · simp [Y, safeOld]
    have hdis : ∀ i j, i ≠ j → Disjoint (Y i) (Y j) := by
      fin_cases g <;> norm_num at hg <;> decide
    have hsizes : ∀ i, i ≠ (2 : Agent) → (Y i).card = if i = 1 then 3 else 2 := by
      fin_cases g <;> norm_num at hg <;> decide
    obtain ⟨y, hY⟩ := safe_recut_replacement_eight hn hf hm hmix
      (m := 1) (by decide) hdis (r := 2) (t := 1)
      (by rfl) (by decide) hsizes (by norm_num [Y] <;> decide) hmono
    apply hm.no_strict_receipt_improvement hY hmono
    · intro i heq
      fin_cases i
      · have hne : value v 0 (safeOld 0) < value v 0 (Y 0) := by
          simpa [Y, safeOld, value, hg1, hg1.symm] using hbad
        exact False.elim ((ne_of_lt hne) heq)
      · simp [Y, safeOld]
      · simp [Y, safeOld]
      · simp [Y, safeOld, hg1, hg1.symm]
    · exact ⟨1, by simpa [Y, safeOld] using hcrop⟩
  have h14 := hcap 4 (by decide)
  have h15 := hcap 5 (by decide)
  intro a ha
  norm_num [value] at hP h14 h15
  fin_cases a <;> norm_num at ha <;> norm_num [value] <;> linarith

/-- On A→C, the old bare holder buys the same residual heads from e.
A takes e, B takes its safe crop, and a purported C veto is a paid pair. -/
theorem c_residual_heads
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (hf : IsLocalFloor v 0 f)
    (hm : EightMaximum v 0 f safeOld 2 0 8)
    (hB : SeedSource v safeOld 1) (hmix : SafeMixed v)
    (hcrop : value v 1 ({4,5} : Finset Good) < value v 1 {2,3,8})
    (hAC : StrictWholeEnvy v safeOld 0 2) :
    HeadBound v 2 ({4,5,1} : Finset Good) (v 2 0) := by
  classical
  have hAC' : value v 0 ({1,2,3} : Finset Good) < v 0 0 := by
    simpa [StrictWholeEnvy, safeOld, value] using hAC
  have hP : value v 2 ({4,5} : Finset Good) ≤ v 2 0 := by
    have h := le_of_not_gt (hB 2)
    simpa [StrictWholeEnvy, safeOld, value] using h
  have hcap (g : Good) (hg : g ∈ ({4,5} : Finset Good)) :
      v 2 1 + v 2 g ≤ v 2 0 := by
    by_contra! hbad
    have hg1 : g ≠ (1 : Good) := by
      fin_cases g <;> norm_num at hg <;> norm_num
    let Y : Agent → Finset Good := ![{0},{2,3,8},{1,g},{6,7}]
    have hmono : ∀ i, value v i (safeOld i) ≤ value v i (Y i) := by
      intro i
      fin_cases i
      · simpa [Y, safeOld, value] using hAC'.le
      · simpa [Y, safeOld] using hcrop.le
      · simpa [Y, safeOld, value, hg1, hg1.symm] using hbad.le
      · simp [Y, safeOld]
    have hdis : ∀ i j, i ≠ j → Disjoint (Y i) (Y j) := by
      fin_cases g <;> norm_num at hg <;> decide
    have hsizes : ∀ i, i ≠ (0 : Agent) → (Y i).card = if i = 1 then 3 else 2 := by
      fin_cases g <;> norm_num at hg <;> decide
    obtain ⟨y, hY⟩ := safe_recut_replacement_eight hn hf hm hmix
      (m := 1) (by decide) hdis (r := 0) (t := 1)
      (by rfl) (by decide) hsizes (by norm_num [Y] <;> decide) hmono
    apply hm.no_strict_receipt_improvement hY hmono
    · intro i heq
      fin_cases i
      · have hne : value v 0 (safeOld 0) < value v 0 (Y 0) := by
          simpa [Y, safeOld, value] using hAC'
        exact False.elim ((ne_of_lt hne) heq)
      · simp [Y, safeOld]
      · simp [Y, safeOld, hg1, hg1.symm]
      · simp [Y, safeOld, hg1, hg1.symm]
    · exact ⟨1, by simpa [Y, safeOld] using hcrop⟩
  have h14 := hcap 4 (by decide)
  have h15 := hcap 5 (by decide)
  intro a ha
  norm_num [value] at hP h14 h15
  fin_cases a <;> norm_num at ha <;> norm_num [value] <;> linarith

/-- On the direct A→D topology, the old bare holder buys every physical
head of Z=P+m. A hypothetical unpaid physical pair either improves the
old eight strictly, gives an all-e seven, or gives an all-e eight / strict
clipped progress at the old deficient B. No strict price comparison is
replaced by a generic-position assumption. -/
private theorem direct_bare_residual_heads
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i 0)
    (hf : IsLocalFloor v 0 f)
    (hm : EightMaximum v 0 f safeOld 2 0 8)
    (hmix : SafeMixed v)
    (hcrop : value v 1 ({4,5} : Finset Good) < value v 1 {2,3,8})
    (hAD : StrictWholeEnvy v safeOld 0 3)
    (hNo : ¬ HasCompleteEFX v) :
    HeadBound v 2 ({4,5,1} : Finset Good) (v 2 0) := by
  classical
  have hAD' : value v 0 ({1,2,3} : Finset Good) < value v 0 {6,7} := by
    simpa [StrictWholeEnvy, safeOld] using hAD
  have left_disj {S T W : Finset Good} (hST : S ⊆ T)
      (hTW : Disjoint T W) : Disjoint S W := by
    apply Finset.disjoint_left.mpr
    intro a ha haw
    exact Finset.disjoint_left.mp hTW (hST ha) haw
  intro g hg
  by_contra! hbad
  let U : Finset Good := ({4,5,1} : Finset Good).erase g
  have hUc : U.card = 2 := by
    dsimp [U]
    rw [Finset.card_erase_of_mem hg]
    decide
  have hUs : U ⊆ ({4,5,1} : Finset Good) := Finset.erase_subset _ _
  have hU : v 2 0 < value v 2 U := hbad
  have hUe : Disjoint U ({0} : Finset Good) := left_disj hUs (by decide)
  have hUQ : Disjoint U ({6,7} : Finset Good) := left_disj hUs (by decide)
  have hUR : Disjoint U ({2,3,8} : Finset Good) := left_disj hUs (by decide)
  by_cases hAdef : value v 0 ({1,2,3} : Finset Good) < v 0 0
  · let Y : Agent → Finset Good := ![{0},{2,3,8},U,{6,7}]
    have hdis : ∀ i j, i ≠ j → Disjoint (Y i) (Y j) :=
      safe_four_vector_disjoint (by decide) hUe.symm (by decide)
        hUR.symm (by decide) hUQ
    have hsizes : ∀ i, i ≠ (0 : Agent) →
        (Y i).card = if i = 1 then 3 else 2 := by
      intro i hi
      fin_cases i <;> norm_num at hi <;> norm_num [Y, hUc]
    have hmono : ∀ i, value v i (safeOld i) ≤ value v i (Y i) := by
      intro i
      fin_cases i
      · simpa [safeOld, Y, value] using hAdef.le
      · simpa [safeOld, Y] using hcrop.le
      · simpa [safeOld, Y, value] using hU.le
      · simp [safeOld, Y]
    have hheads : ∀ i, i ≠ (1 : Agent) →
        HeadBound v i (Y 1) (value v i (Y i)) := by
      intro i _
      exact headBound_mono_budget (crop_heads hm hmix i) (hmono i)
    obtain ⟨y, hY⟩ := safe_eight_of_receipt_heads hn hf
      (Y := Y) (r := 0) (t := 1) hdis (by rfl) (by decide) hsizes
      (fun i => (hm.state.floor i).trans (hmono i)) hheads
    apply hm.no_strict_receipt_improvement hY hmono
    · intro i heq
      fin_cases i
      · have hne : value v 0 (safeOld 0) < value v 0 (Y 0) := by
          simpa [safeOld, Y, value] using hAdef
        exact False.elim ((ne_of_lt hne) heq)
      · norm_num [safeOld, Y]
      · norm_num [safeOld, Y, hUc]
      · norm_num [safeOld, Y]
    · exact ⟨1, by simpa [safeOld, Y] using hcrop⟩
  · have hA : v 0 0 ≤ value v 0 ({6,7} : Finset Good) :=
      (le_of_not_gt hAdef).trans hAD'.le
    by_cases hD : HeadBound v 3 ({2,3,8} : Finset Good) (v 3 0)
    · let Y : Agent → Finset Good := ![{6,7},{2,3,8},U,{0}]
      have hdis : ∀ i j, i ≠ j → Disjoint (Y i) (Y j) :=
        safe_four_vector_disjoint (by decide) hUQ.symm (by decide)
          hUR.symm (by decide) hUe
      have hsizes : ∀ i, i ≠ (3 : Agent) →
          (Y i).card = if i = 1 then 3 else 2 := by
        intro i hi
        fin_cases i <;> norm_num at hi <;> norm_num [Y, hUc]
      have hother : ∀ i, i ≠ (1 : Agent) → v i 0 ≤ value v i (Y i) := by
        intro i hi
        fin_cases i
        · exact hA
        · exact False.elim (hi rfl)
        · exact hU.le
        · simp [Y, value]
      have hfloor : ∀ i, f i ≤ value v i (Y i) := by
        intro i
        by_cases hi : i = 1
        · subst i
          have hb := (hm.state.floor 1).trans hcrop.le
          simpa [Y, safeOld] using hb
        · exact (localFloor_below_common he hf i).trans (hother i hi)
      have hheads : ∀ i, i ≠ (1 : Agent) →
          HeadBound v i (Y 1) (value v i (Y i)) := by
        intro i hi
        fin_cases i
        · apply headBound_mono_budget (crop_heads hm hmix 0)
          simpa [Y, safeOld] using hAD'.le
        · exact False.elim (hi rfl)
        · apply headBound_mono_budget (crop_heads hm hmix 2)
          simpa [Y, safeOld, value] using hU.le
        · simpa [Y, value] using hD
      obtain ⟨y, hY⟩ := safe_eight_of_receipt_heads hn hf
        (Y := Y) (r := 3) (t := 1) hdis (by rfl) (by decide) hsizes
        hfloor hheads
      by_cases hBfund : v 1 0 ≤ value v 1 ({2,3,8} : Finset Good)
      · apply hNo
        apply all_e_eight_complete hn he hY
        intro i
        by_cases hi : i = 1
        · subst i
          exact hBfund
        · exact hother i hi
      · apply hm.no_deficient_receipt_gain hY (d := 1)
        · have hd := hcrop.trans (lt_of_not_ge hBfund)
          simpa [safeOld] using hd
        · exact hother
        · simpa [safeOld, Y] using hcrop
    · unfold HeadBound at hD
      push_neg at hD
      obtain ⟨a, ha, hpaid⟩ := hD
      let V : Finset Good := ({2,3,8} : Finset Good).erase a
      have hVc : V.card = 2 := by
        dsimp [V]
        rw [Finset.card_erase_of_mem ha]
        decide
      have hVs : V ⊆ ({2,3,8} : Finset Good) := Finset.erase_subset _ _
      have hV : v 3 0 < value v 3 V := hpaid
      have hVe : Disjoint V ({0} : Finset Good) := left_disj hVs (by decide)
      have hVQ : Disjoint V ({6,7} : Finset Good) := left_disj hVs (by decide)
      have hUV : Disjoint U V := (left_disj hVs hUR.symm).symm
      let Y : Agent → Finset Good := ![{6,7},{0},U,V]
      have hdis : ∀ i j, i ≠ j → Disjoint (Y i) (Y j) :=
        safe_four_vector_disjoint (by decide) hUQ.symm hVQ.symm
          hUe.symm hVe.symm hUV
      apply hNo
      apply safe_all_e_seven_of_disjoint (Y := Y) (r := 1)
        hn he hf hdis (by rfl)
      · intro i hi
        fin_cases i <;> norm_num at hi <;> norm_num [Y, hUc, hVc]
      · intro i
        fin_cases i
        · exact hA
        · simp [Y, value]
        · exact hU.le
        · exact hV.le


/-- The old pair holder D is the endpoint of either A→D or A→C→D.
D chooses the greater whole of R=T−m+x and Z=P+m, B takes the other,
and the path moves Q and bare e to their actual new holders. Every
comparison uses the original prices and every deletion is physical. -/
private theorem complete
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f)
    (hm : EightMaximum v 0 f safeOld 2 0 8)
    (hT : SeedSource v safeOld 0) (hB : SeedSource v safeOld 1)
    (hmix : SafeMixed v)
    (hcrop : value v 1 ({4,5} : Finset Good) < value v 1 {2,3,8})
    (hDP : value v 3 ({6,7} : Finset Good) < v 3 4 + v 3 8)
    (hpath : StrictWholeEnvy v safeOld 0 3 ∨
      (StrictWholeEnvy v safeOld 0 2 ∧ StrictWholeEnvy v safeOld 2 3)) :
    HasCompleteEFX v := by
  classical
  by_contra hNo
  have pr := safe_source_prices hT hB hmix
  have hA := a_residual_heads hn hf hm hB hmix hcrop
  have hBT := pr.triple_source 1
  have hDmix1 := hmix 3 1 (by decide)
  have hDmix2 := hmix 3 2 (by decide)
  have hDmix3 := hmix 3 3 (by decide)
  have hDPguard := pr.pair_source 3
  have hBx4 := hm.pair_free_price_le_atom hn hf (i := 1) (a := 4)
    (by decide) (by decide) (by decide)
  have hBx5 := hm.pair_free_price_le_atom hn hf (i := 1) (a := 5)
    (by decide) (by decide) (by decide)
  have hDx6 := hm.pair_free_price_le_atom hn hf (i := 3) (a := 6)
    (by decide) (by decide) (by decide)
  have hDx7 := hm.pair_free_price_le_atom hn hf (i := 3) (a := 7)
    (by decide) (by decide) (by decide)
  have hBm : v 1 1 < v 1 8 := by
    norm_num [safeOld, value] at hBT hcrop
    linarith
  have hDmax : ∀ g : Good, g ≠ 0 → v 3 g ≤ v 3 4 := by
    norm_num [safeOld, value] at hDmix1 hDmix2 hDmix3 hDPguard hDP
    intro g hg
    fin_cases g <;> norm_num at hg <;> norm_num <;> linarith
  have hDf : f 3 ≤ v 3 4 := by
    obtain ⟨g, hg, hgf⟩ := (hf 3).1
    rw [← hgf]
    exact hDmax g hg
  have n11 := hn 1 1
  have n31 := hn 3 1
  have n35 := hn 3 5
  have hBf := hm.state.floor 1
  have hBfloorR : f 1 ≤ value v 1 ({2,3,8} : Finset Good) := by
    have h := hcrop.le
    simpa only [safeOld] using hBf.trans h
  have hBfloorZ : f 1 ≤ value v 1 ({4,5,1} : Finset Good) := by
    norm_num [safeOld, value] at hBf ⊢
    linarith
  have hDfloor : f 3 ≤ max (value v 3 ({2,3,8} : Finset Good))
      (value v 3 ({4,5,1} : Finset Good)) := by
    apply le_trans (b := value v 3 ({4,5,1} : Finset Good))
    · norm_num [value]
      linarith
    · exact le_max_right _ _
  have hBZ : HeadBound v 1 ({4,5,1} : Finset Good) (value v 1 {4,5}) := by
    intro a ha
    fin_cases a <;> norm_num at ha <;> norm_num [value] <;> linarith
  have hBRZ : HeadBound v 1 ({4,5,1} : Finset Good) (value v 1 {2,3,8}) :=
    headBound_mono_budget hBZ hcrop.le
  have hBZR : HeadBound v 1 ({2,3,8} : Finset Good) (value v 1 {4,5,1}) := by
    apply headBound_mono_budget (crop_heads hm hmix 1)
    norm_num [safeOld, value]
    linarith
  rcases hpath with hAD | ⟨hAC, hCD⟩
  · have hAD' : value v 0 ({1,2,3} : Finset Good) < value v 0 {6,7} := by
      simpa [StrictWholeEnvy, safeOld] using hAD
    have hC := direct_bare_residual_heads hn he hf hm hmix hcrop hAD hNo
    apply hNo
    apply two_packet_whole_chooser_complete hn hf
      (a := 0) (b := 2) (c := 1) (d := 3)
      (Q := ({6,7} : Finset Good)) (S := ({2,3,8} : Finset Good))
      (T := ({4,5,1} : Finset Good))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by pro_pair_static_complete) (by pro_pair_static_complete) (by decide) (by decide)
      (by simpa [safeOld] using (hm.state.floor 0).trans hAD'.le)
      (localFloor_below_common he hf 2) hBfloorR hBfloorZ hDfloor
    · apply headBound_mono_budget (crop_heads hm hmix 0)
      simpa [safeOld] using hAD'.le
    · exact headBound_mono_budget hA hAD'.le
    · simpa [safeOld, value] using crop_heads hm hmix 2
    · exact hC
    · exact hBRZ
    · exact hBZR
  · have hAC' : value v 0 ({1,2,3} : Finset Good) < v 0 0 := by
      simpa [StrictWholeEnvy, safeOld, value] using hAC
    have hCD' : v 2 0 < value v 2 ({6,7} : Finset Good) := by
      simpa [StrictWholeEnvy, safeOld, value] using hCD
    have hC := c_residual_heads hn hf hm hB hmix hcrop hAC
    apply hNo
    apply two_packet_whole_chooser_complete hn hf
      (a := 2) (b := 0) (c := 1) (d := 3)
      (Q := ({6,7} : Finset Good)) (S := ({2,3,8} : Finset Good))
      (T := ({4,5,1} : Finset Good))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by pro_pair_static_complete) (by pro_pair_static_complete) (by decide) (by decide)
      ((localFloor_below_common he hf 2).trans hCD'.le)
      (localFloor_below_common he hf 0) hBfloorR hBfloorZ hDfloor
    · apply headBound_mono_budget (crop_heads hm hmix 2)
      simpa [safeOld, value] using hCD'.le
    · exact headBound_mono_budget hC hCD'.le
    · apply headBound_mono_budget (crop_heads hm hmix 0)
      simpa [safeOld] using hAC'.le
    · exact headBound_mono_budget hA hAC'.le
    · exact hBRZ
    · exact hBZR

end SafeTwoPairEndpoint

/-- Original-physical transport of the two old-pair-endpoint cash layouts.
The normalized helpers have no unfinished completion parameter. -/
private theorem safe_two_pair_endpoint_complete_of_graph
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B D : Agent} {x p m : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e)
    (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x)
    (hBr : B ≠ r) (hBt : B ≠ t)
    (hDr : D ≠ r) (hDt : D ≠ t) (hBD : B ≠ D)
    (hT : SeedSource v X t) (hB : SeedSource v X B)
    (hmixed : ∀ i a, a ∈ X t → v i a + v i x ≤ value v i (X i))
    (hmT : m ∈ X t)
    (hcrop : value v B (X B) < value v B (insert x ((X t).erase m)))
    (hpair : MarkDebt v X x B D p)
    (hcase : StrictWholeEnvy v X t D ∨
      (StrictWholeEnvy v X t r ∧ StrictWholeEnvy v X r D)) :
    HasCompleteEFX v := by
  classical
  obtain ⟨a, ha⟩ := (EightFrame.ofLocal hm.state).nonempty D
  obtain ⟨ρ, γ, ρ0, ρ1, ρ2, ρ3, γ0, γ1, γ4, γ6, γ8, hAlloc⟩ :=
    exists_safe_two_pro_labels hm.state hBr hBt hDr hDt hBD hmT hpair.2.1 ha
  have hAlloc' : relabelAllocation ρ γ X = safeOld := hAlloc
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
    simpa only [γe, γx, ρr, ρt, hAlloc'] using hm.relabel ρ γ
  have hT' : SeedSource w safeOld 0 := by
    have hh := (seedSource_relabel_iff ρ γ v X 0).mpr
      (by simpa only [ρ0] using hT)
    simpa only [hAlloc'] using hh
  have hB' : SeedSource w safeOld 1 := by
    have hh := (seedSource_relabel_iff ρ γ v X 1).mpr
      (by simpa only [ρ1] using hB)
    simpa only [hAlloc'] using hh
  have receipt (i : Agent) : value w i (safeOld i) = value v (ρ i) (X (ρ i)) := by
    simpa only [hAlloc'] using value_relabel_receipt ρ γ v X i
  have crop (i : Agent) : value w i ({2,3,8} : Finset Good) =
      value v (ρ i) (insert x ((X t).erase m)) := by
    have hh := safe_two_pro_value_relabel_crop ρ γ v X i 0 8 1
    have hset : insert (8 : Good) (({1,2,3} : Finset Good).erase 1) = {2,3,8} := by decide
    rw [hAlloc', show safeOld (0 : Agent) = ({1,2,3} : Finset Good) from rfl,
      hset, γ8, γ1, ρ0] at hh
    exact hh
  have hmix' : SafeMixed w := by
    intro i g hg
    have hg' : g ∈ relabelAllocation ρ γ X 0 := by
      simpa [hAlloc', safeOld] using hg
    have hgT : γ g ∈ X t := by
      simpa only [ρ0] using
        (mem_image_symm_iff γ (X (ρ 0)) g).mp hg'
    change v (ρ i) (γ g) + v (ρ i) (γ 8) ≤ value w i (safeOld i)
    rw [receipt, γ8]
    exact hmixed (ρ i) (γ g) hgT
  have hcrop' : value w 1 ({4,5} : Finset Good) < value w 1 {2,3,8} := by
    have hrec : value w 1 ({4,5} : Finset Good) = value v B (X B) := by
      simpa [safeOld, ρ1] using receipt 1
    rw [hrec, crop, ρ1]
    exact hcrop
  have hpair' : value w 3 ({6,7} : Finset Good) < w 3 4 + w 3 8 := by
    have hrec : value w 3 ({6,7} : Finset Good) = value v D (X D) := by
      simpa [safeOld, ρ3] using receipt 3
    rw [hrec]
    simpa only [w, relabelValuation, ρ3, γ4, γ8] using hpair.2.2
  have edge (i j : Agent) (hh : StrictWholeEnvy v X (ρ i) (ρ j)) :
      StrictWholeEnvy w safeOld i j := by
    simpa only [hAlloc'] using (strictWholeEnvy_relabel_iff ρ γ v X i j).mpr hh
  have hcase' : StrictWholeEnvy w safeOld 0 3 ∨
      (StrictWholeEnvy w safeOld 0 2 ∧ StrictWholeEnvy w safeOld 2 3) := by
    rcases hcase with hAD | ⟨hAC, hCD⟩
    · exact Or.inl (edge 0 3 (by simpa only [ρ0, ρ3] using hAD))
    · exact Or.inr
        ⟨edge 0 2 (by simpa only [ρ0, ρ2] using hAC),
          edge 2 3 (by simpa only [ρ2, ρ3] using hCD)⟩
  exact unrelabel_complete_efx ρ γ
    (SafeTwoPairEndpoint.complete hn' he' hf' hm' hT' hB' hmix' hcrop' hpair' hcase')

/-- The requested K=D wing of `SafeZeroOneCompletion.two`.

The old roles are A=t:T, B:P={p,q}, C=r:{e}, and D:Q, with x free.
B strictly wants the actual crop T.erase m + x, and D strictly wants
the actual B mark p plus x on a positive strict path from A.

This export is scoped to x_B < q_B and a STRICT LITERAL refund veto at
the NEW Q holder after the indicated exchange:
* direct A -> D: the veto is at A, whose proposed receipt is old Q;
* A -> C -> D: the veto is at C, whose proposed receipt is old Q.
The quantified deletion z is a physical member of T.erase m + q;
no positivity condition is imposed on z or on any other physical good.

The scope hypotheses on q and the veto are deliberately retained here.
The private two-packet cash repair proves these topologies without using
their monetary sign; it does not invoke a tie wing, a new-bare-holder
veto wing, an unfinished completion field, or another full EFX theorem.
-/
theorem EightMaximum.complete_of_safe_two_pair_endpoint_graph
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B D : Agent} {x p m : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e)
    (hf : IsLocalFloor v e f) (hm : EightMaximum v e f X r t x)
    (hT : SeedSource v X t) (hBr : B ≠ r) (hBt : B ≠ t)
    (hDr : D ≠ r)
    (hmixed : ∀ i a, a ∈ X t → v i a + v i x ≤ value v i (X i))
    (hmT : m ∈ X t)
    (hcrop : value v B (X B) < value v B (insert x ((X t).erase m)))
    (hpair : MarkDebt v X x B D p) (hB : SeedSource v X B)
    (hcase : StrictWholeEnvy v X t D ∨
      (StrictWholeEnvy v X t r ∧ StrictWholeEnvy v X r D)) :
    HasCompleteEFX v := by
  have hDt : D ≠ t := by
    intro heq
    subst D
    rcases hcase with hr | ⟨hr,hs⟩
    · exact lt_irrefl _ hr
    · exact hm.envy_acyclic t (Relation.TransGen.tail (Relation.TransGen.single hr) hs)
  exact safe_two_pair_endpoint_complete_of_graph hn he hf hm hBr hBt hDr hDt
    hpair.1.symm hT hB hmixed hmT hcrop hpair hcase

theorem EightMaximum.complete_of_safe_two_pair_endpoint_pro
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B D : Agent} {x p q m : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e)
    (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x)
    (hT : SeedSource v X t)
    (hBr : B ≠ r) (hBt : B ≠ t) (hB : SeedSource v X B)
    (hmixed : ∀ i a, a ∈ X t → v i a + v i x ≤ value v i (X i))
    (hmT : m ∈ X t)
    (hcrop : value v B (X B) < value v B (insert x ((X t).erase m)))
    (hpair : MarkDebt v X x B D p)
    (hpath : Relation.TransGen (StrictWholeEnvy v X) t D)
    (hDr : D ≠ r)
    (_hpq : p ≠ q) (_hP : X B = {p,q}) (_hqx : v B x < v B q)
    (hveto :
      (StrictWholeEnvy v X t D ∧
        ∃ z ∈ insert q ((X t).erase m),
          value v t (X D) < value v t ((insert q ((X t).erase m)).erase z)) ∨
      (StrictWholeEnvy v X t r ∧ StrictWholeEnvy v X r D ∧
        ∃ z ∈ insert q ((X t).erase m),
          value v r (X D) < value v r ((insert q ((X t).erase m)).erase z))) :
    HasCompleteEFX v := by
  have hDt : D ≠ t := by
    intro hh
    subst D
    exact hm.envy_acyclic t hpath
  apply safe_two_pair_endpoint_complete_of_graph hn he hf hm
    hBr hBt hDr hDt hpair.1.symm hT hB hmixed hmT hcrop hpair
  rcases hveto with ⟨hAD, _⟩ | ⟨hAC, hCD, _⟩
  · exact Or.inl hAD
  · exact Or.inr ⟨hAC, hCD⟩

end Pro4AllShared

#print Pro4AllShared.EightMaximum.complete_of_safe_two_pair_endpoint_pro
#print axioms Pro4AllShared.EightMaximum.complete_of_safe_two_pair_endpoint_pro


#print axioms Pro4AllShared.EightMaximum.complete_of_safe_two_pair_endpoint_graph
