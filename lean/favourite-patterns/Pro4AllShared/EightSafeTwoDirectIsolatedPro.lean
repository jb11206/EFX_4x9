import Pro4AllShared.EightSafeTwoProLabels
import Pro4AllShared.EightMovesSafeCircuits
import Pro4AllShared.EightSafeGeometry

/-!
# Direct safe zero/one circuit: isolated third source and actual Q refund veto

SOURCE-ONLY: authored for Lean 4.36.0 and Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842.  No compiler or kernel audit was
available in the authoring environment.  The #print axioms commands below
are replay requests, not a report that they have run.

Repository base: ed751d8c30a86b36077e87cc61cfd58cd191fbd1.
Owned module: Pro4AllShared.EightSafeTwoDirectIsolatedPro.

Exact scope: the `SafeZeroOneCompletion.two` wing with A=t, B the original
P holder, C=r the original bare-e holder, K=C, and a direct strict A -> C
edge.  The remaining Q holder D is a third source with no outgoing strict
whole-envy edge, hence e-funded.  The natural refund recut is
A:e, B:T-m+q, C:p+x, D:Q, with m free.  Its actual strict veto is at D,
and the named endpoint retains the strict x_B < q_B scope.  The other
refund holder and path/source topologies are not asserted here.

The source append/debt lemma supplies D's own actual marked-plus-x debt.
Its three possible recipients are handled separately:
* at A: the physical seven A:{d,m}, B:e, C:{p,x}, D:{q,a};
* at B or C: literal pair/triple cash tests for S=T+s, where Q={d,s},
  followed by the complete A:S, B:e, C:{p,x}, D:{q,d} allocation.
The existing own-safe refund, safe strict-path crop, pair-source reach
obstruction, and seven/eight cash portals are reused.  No unfinished
completion field or global complete-EFX endpoint is an assumption.

Hand-proof lineage: all-shared-proof/local-entry.md, chapter 1's physical
seven revival and four-objective maximum, chapter 2's safe actual crops
and quartet cash tests, and chapter 3's literal native seven/eight tests.
The external refund-head gap in chapter 2's opening circuit paragraph is
checked here rather than assumed.  Physical goods are only renamed by
bijections; no perturbation or positive-price deletion convention is used.
-/

set_option maxHeartbeats 0
set_option maxRecDepth 4096

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation


/-- The direct A=t to bare C=r subcase when the other pair's actual
marked-plus-x debt is at A. The strict q+a refund veto is paid at D.
The seven is A:{d,m}, B:{e}, C:{p,x}, D:{q,a}. Only actual old members
are used; a is an actual surviving T atom, so it differs from m.
This uses the existing seven-revival portal. -/
theorem EightMaximum.complete_of_safe_direct_debt_to_A
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B D : Agent} {x p q m a d : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e)
    (hf : IsLocalFloor v e f) (hm : EightMaximum v e f X r t x)
    (hBr : B ≠ r) (hBt : B ≠ t) (hDr : D ≠ r) (hDt : D ≠ t)
    (hBD : B ≠ D)
    (hmixed : ∀ i b, b ∈ X t → v i b + v i x ≤ value v i (X i))
    (hmT : m ∈ X t) (haT : a ∈ (X t).erase m)
    (hqB : q ∈ X B) (hpq : p ≠ q)
    (hpair : MarkDebt v X x B r p)
    (hpath : StrictWholeEnvy v X t r)
    (hDfund : v D e ≤ value v D (X D))
    (hveto : value v D (X D) < v D q + v D a)
    (hDA : MarkDebt v X x D t d) : HasCompleteEFX v := by
  classical
  have htr : t ≠ r := hm.state.triple_ne
  have cover := four_rows_cover t B r D hBt.symm htr hDt.symm
    hBr hBD hDr.symm
  have heR : e ∈ X r := by simp [hm.state.bare]
  have hpB : p ∈ X B := hpair.2.1
  have hdD : d ∈ X D := hDA.2.1
  have haT' : a ∈ X t := Finset.mem_of_mem_erase haT
  have hma : m ≠ a := (Finset.mem_erase.mp haT).1.symm
  have different {i j : Agent} {g h : Good}
      (hij : i ≠ j) (hg : g ∈ X i) (hh : h ∈ X j) : g ≠ h := by
    intro hgh
    subst h
    exact hij (hm.state.inventory.owner_unique hg hh)
  have notFree {i : Agent} {g : Good} (hg : g ∈ X i) : g ≠ x := by
    intro hgx
    exact hm.state.inventory.free x (Finset.mem_singleton_self x) i (hgx ▸ hg)
  have hdm : d ≠ m := different hDt hdD hmT
  have hde : d ≠ e := different hDr hdD heR
  have hdp : d ≠ p := different hBD.symm hdD hpB
  have hdx : d ≠ x := notFree hdD
  have hdq : d ≠ q := different hBD.symm hdD hqB
  have hda : d ≠ a := different hDt hdD haT'
  have hme : m ≠ e := different htr hmT heR
  have hmp : m ≠ p := different hBt.symm hmT hpB
  have hmx : m ≠ x := notFree hmT
  have hmq : m ≠ q := different hBt.symm hmT hqB
  have hep : e ≠ p := different hBr.symm heR hpB
  have hex : e ≠ x := notFree heR
  have heq : e ≠ q := different hBr.symm heR hqB
  have hea : e ≠ a := different htr.symm heR haT'
  have hpx : p ≠ x := notFree hpB
  have hpa : p ≠ a := different hBt hpB haT'
  have hxq : x ≠ q := (notFree hqB).symm
  have hxa : x ≠ a := (notFree haT').symm
  have hqa : q ≠ a := different hBt hqB haT'
  have hrefund : v t x ≤ v t m :=
    hm.triple_free_price_le_atom_of_safe hmT
      (triple_crop_heads_paid_of_mixed hm.state hmT hmixed)
  have hgainA : value v t (X t) < value v t ({d,m} : Finset Good) := by
    have hg := hDA.2.2.trans_le (show v t d + v t x ≤ v t d + v t m by linarith)
    simpa [value, hdm] using hg
  have hdefA : value v t (X t) < v t e := by
    simpa [StrictWholeEnvy, hm.state.bare, value] using hpath
  have hfundC : v r e ≤ value v r ({p,x} : Finset Good) := by
    have hg := hpair.2.2.le
    simpa [hm.state.bare, value, hpx] using hg
  have hfundD : v D e ≤ value v D ({q,a} : Finset Good) := by
    have hg := hDfund.trans hveto.le
    simpa [value, hqa] using hg
  let Y : Agent → Finset Good := fun i =>
    if i = t then {d,m} else if i = B then {e}
    else if i = r then {p,x} else {q,a}
  have hYt : Y t = {d,m} := by simp [Y]
  have hYB : Y B = {e} := by simp [Y, hBt]
  have hYr : Y r = {p,x} := by simp [Y, htr.symm, hBr.symm]
  have hYD : Y D = {q,a} := by simp [Y, hDt, hBD.symm, hDr]
  have hdis : ∀ i j, i ≠ j → Disjoint (Y i) (Y j) := by
    apply fourRoleAllocation_disjoint hBt.symm htr hDt.symm hBr hBD hDr.symm
    · simp [Ne.symm hde, Ne.symm hme]
    · simp [Finset.disjoint_left, hdp,hdx,hmp,hmx]
    · simp [Finset.disjoint_left, hdq,hda,hmq,hma]
    · simp [hep,hex]
    · simp [heq,hea]
    · simp [Finset.disjoint_left, hpq,hpa,hxq,hxa]
  have hsizes : ∀ i, i ≠ B → (Y i).card = 2 := by
    intro i hi
    rcases cover i with rfl | rfl | rfl | rfl
    · simp [hYt, hdm]
    · exact False.elim (hi rfl)
    · simp [hYr, hpx]
    · simp [hYD, hqa]
  have hother : ∀ i, i ≠ t → v i e ≤ value v i (Y i) := by
    intro i hi
    rcases cover i with rfl | rfl | rfl | rfl
    · exact False.elim (hi rfl)
    · simp [hYB, value]
    · simpa [hYr] using hfundC
    · simpa [hYD] using hfundD
  have hgain : value v t (X t) < value v t (Y t) := by
    simpa [hYt] using hgainA
  have hfloor : ∀ i, f i ≤ value v i (Y i) := by
    intro i
    by_cases hi : i = t
    · subst i
      exact (hm.state.floor t).trans hgain.le
    · exact (hf.le_favorite he i).trans (hother i hi)
  have h7 := seven_of_disjoint_pair_floors hn hf hdis hYB hsizes hfloor
  exact hm.complete_of_deficient_seven hn he hf h7 (d := t)
    hdefA hother hgain

/-- The actual D mark is 6 and its physical mate is 7.  The refund
invoice is the actual pair {5,1}; no order on any tied price is imposed. -/
theorem safe_two_direct_isolated_target_b_normalized
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f)
    (hm : EightMaximum v 0 f safeOld 2 0 8)
    (hT : SeedSource v safeOld 0) (hQ : SeedSource v safeOld 3)
    (hmix : SafeMixed v)
    (hAC : StrictWholeEnvy v safeOld 0 2)
    (hBF : v 1 0 ≤ value v 1 {4,5})
    (hDF : v 3 0 ≤ value v 3 {6,7})
    (hCP : MarkDebt v safeOld 8 1 2 4)
    (hDB : MarkDebt v safeOld 8 3 1 6)
    (hrefund : value v 3 {6,7} < v 3 5 + v 3 1) :
    HasCompleteEFX v := by
  classical
  by_contra hNo
  let S : Finset Good := {1,2,3,7}
  have hS : S.card = 4 := by decide
  have srcT (i : Agent) : value v i {1,2,3} ≤ value v i (safeOld i) := by
    simpa [StrictWholeEnvy, safeOld] using le_of_not_gt (hT i)
  have bQ : value v 1 {6,7} ≤ value v 1 {4,5} := by
    simpa [StrictWholeEnvy, safeOld] using le_of_not_gt (hQ 1)
  have bq : v 1 8 ≤ v 1 5 := hm.pair_free_price_le_atom hn hf
    (by decide) (by decide) (show (5 : Good) ∈ safeOld 1 by decide)
  have cp : v 2 0 < v 2 4 + v 2 8 := by
    simpa [safeOld, value] using hCP.2.2
  have bd : v 1 4 + v 1 5 < v 1 6 + v 1 8 := by
    simpa [safeOld, value] using hDB.2.2
  have bf : v 1 0 ≤ v 1 4 + v 1 5 := by simpa [value] using hBF
  have df : v 3 0 ≤ v 3 6 + v 3 7 := by simpa [value] using hDF
  have ref : v 3 6 + v 3 7 < v 3 5 + v 3 1 := by
    simpa [value] using hrefund
  have bbank : v 1 0 ≤ value v 1 {5,6} := by
    norm_num [value]
    linarith
  -- Spending the old Q mate at D either completes or pays q at that row.
  have d17 : v 3 1 + v 3 7 ≤ v 3 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f)
      (Y := (![{0},{5,6},{4,8},{1,7}] : Agent → Finset Good))
      (r := 0) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] at bbank ⊢ <;> linarith
  have dq7 : v 3 7 < v 3 5 := by linarith
  have dbank : v 3 0 ≤ value v 3 {5,6} := by
    norm_num [value]
    linarith
  -- At C, a failed physical p+7 payment can be spent with B's actual d+x.
  have c47 : v 2 4 + v 2 7 ≤ v 2 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f)
      (Y := (![{0},{6,8},{4,7},{5,1}] : Agent → Finset Good))
      (r := 0) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have c78 : v 2 7 < v 2 8 := by linarith
  have b78 : v 1 7 < v 1 8 := by
    norm_num [value] at bQ
    linarith
  have cbank : v 2 0 ≤ value v 2 {4,8} := by
    norm_num [value]
    exact cp.le
  have bT := srcT 1
  have cT := srcT 2
  have b1 := hmix 1 1 (by decide)
  have b2 := hmix 1 2 (by decide)
  have b3 := hmix 1 3 (by decide)
  have c1 := hmix 2 1 (by decide)
  have c2 := hmix 2 2 (by decide)
  have c3 := hmix 2 3 (by decide)
  have n11 := hn 1 1
  have n12 := hn 1 2
  have n13 := hn 1 3
  have n21 := hn 2 1
  have n22 := hn 2 2
  have n23 := hn 2 3
  norm_num [safeOld, value] at bT cT b1 b2 b3 c1 c2 c3
  have Sdis (U V : Finset Good) (hU : U ⊆ S) (hV : Disjoint S V) :
      Disjoint U V := by
    apply Finset.disjoint_left.mpr
    intro g hg hgV
    exact Finset.disjoint_left.mp hV (hU hg) hgV
  have headsB (U : Finset Good) (hU : U ⊆ S) (hc : U.card = 2) :
      value v 1 U ≤ value v 1 {4,5} := by
    obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hc
    have ha : a ∈ S := hU (by simp)
    have hb : b ∈ S := hU (by simp)
    fin_cases a <;> fin_cases b <;>
      norm_num [S] at ha <;> norm_num [S] at hb <;> norm_num at hab <;> norm_num [value] <;> linarith
  have headsC (U : Finset Good) (hU : U ⊆ S) (hc : U.card = 2) :
      value v 2 U ≤ v 2 0 := by
    obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hc
    have ha : a ∈ S := hU (by simp)
    have hb : b ∈ S := hU (by simp)
    fin_cases a <;> fin_cases b <;>
      norm_num [S] at ha <;> norm_num [S] at hb <;> norm_num at hab <;> norm_num [value] <;> linarith
  -- Every literal pair from S is tested at A in a native funded seven.
  have headsA (U : Finset Good) (hU : U ⊆ S) (hc : U.card = 2) :
      value v 0 U ≤ v 0 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f)
      (Y := (![U,{0},{4,8},{5,6}] : Agent → Finset Good)) (r := 1) hn he hf
    · exact safe_four_vector_disjoint
        (Sdis U {0} hU (by decide))
        (Sdis U {4,8} hU (by decide))
        (Sdis U {5,6} hU (by decide))
        (by decide) (by decide) (by decide)
    · rfl
    · intro i hi
      fin_cases i <;> norm_num at hi <;> norm_num <;> exact hc
    · intro i
      fin_cases i
      · exact hbad.le
      · simp [value]
      · exact cbank
      · exact dbank
  -- The same physical pair test at D spends the common bank at B.
  have headsD (U : Finset Good) (hU : U ⊆ S) (hc : U.card = 2) :
      value v 3 U ≤ v 3 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f)
      (Y := (![{0},{5,6},{4,8},U] : Agent → Finset Good)) (r := 0) hn he hf
    · exact safe_four_vector_disjoint (by decide) (by decide)
        (Sdis U {0} hU (by decide)).symm (by decide)
        (Sdis U {5,6} hU (by decide)).symm
        (Sdis U {4,8} hU (by decide)).symm
    · rfl
    · intro i hi
      fin_cases i <;> norm_num at hi <;> norm_num <;> exact hc
    · intro i
      fin_cases i
      · simp [value]
      · exact bbank
      · exact cbank
      · exact hbad.le
  have erase2 (U : Finset Good) (hc : U.card = 3) (g : Good) (hg : g ∈ U) :
      (U.erase g).card = 2 := by
    rw [Finset.card_erase_of_mem hg, hc]
  -- Actual triples, including all of their zero-price physical deletions.
  have widthsD (U : Finset Good) (hU : U ⊆ S) (hc : U.card = 3) :
      value v 3 U ≤ v 3 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f)
      (Y := (![{0},{5,6},{4,8},U] : Agent → Finset Good)) (r := 0) (t := 3)
      hn he hf
    · exact safe_four_vector_disjoint (by decide) (by decide)
        (Sdis U {0} hU (by decide)).symm (by decide)
        (Sdis U {5,6} hU (by decide)).symm
        (Sdis U {4,8} hU (by decide)).symm
    · rfl
    · decide
    · intro i hi
      fin_cases i <;> norm_num at hi <;> norm_num <;> exact hc
    · intro i
      fin_cases i
      · simp [value]
      · exact bbank
      · exact cbank
      · exact hbad.le
    · intro i hi g hg
      have hsub := (Finset.erase_subset g U).trans hU
      have hcard := erase2 U hc g hg
      fin_cases i
      · simpa [value] using headsA (U.erase g) hsub hcard
      · exact (headsB (U.erase g) hsub hcard).trans
          (by norm_num [value]; linarith)
      · exact (headsC (U.erase g) hsub hcard).trans cbank
      · exact False.elim (hi rfl)
  have widthsB (U : Finset Good) (hU : U ⊆ S) (hc : U.card = 3) :
      value v 1 U ≤ v 1 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f)
      (Y := (![{0},U,{4,8},{5,6}] : Agent → Finset Good)) (r := 0) (t := 1)
      hn he hf
    · exact safe_four_vector_disjoint
        (Sdis U {0} hU (by decide)).symm (by decide) (by decide)
        (Sdis U {4,8} hU (by decide))
        (Sdis U {5,6} hU (by decide)) (by decide)
    · rfl
    · decide
    · intro i hi
      fin_cases i <;> norm_num at hi <;> norm_num <;> exact hc
    · intro i
      fin_cases i
      · simp [value]
      · exact hbad.le
      · exact cbank
      · exact dbank
    · intro i hi g hg
      have hsub := (Finset.erase_subset g U).trans hU
      have hcard := erase2 U hc g hg
      fin_cases i
      · simpa [value] using headsA (U.erase g) hsub hcard
      · exact False.elim (hi rfl)
      · exact (headsC (U.erase g) hsub hcard).trans cbank
      · exact (headsD (U.erase g) hsub hcard).trans dbank
  have crop1 := hm.safe_triple_crop_lt_of_reach
    (show (1 : Good) ∈ safeOld 0 by decide)
    (fun i => safe_replacement_triple_heads hm hmix (m := 1) (by decide) i)
    (Relation.TransGen.single hAC)
  have crop2 := hm.safe_triple_crop_lt_of_reach
    (show (2 : Good) ∈ safeOld 0 by decide)
    (fun i => safe_replacement_triple_heads hm hmix (m := 2) (by decide) i)
    (Relation.TransGen.single hAC)
  have crop3 := hm.safe_triple_crop_lt_of_reach
    (show (3 : Good) ∈ safeOld 0 by decide)
    (fun i => safe_replacement_triple_heads hm hmix (m := 3) (by decide) i)
    (Relation.TransGen.single hAC)
  norm_num [safeOld, value] at crop1 crop2 crop3
  have widthsC : HeadBound v 2 S (v 2 0) := by
    intro g hg
    fin_cases g <;> norm_num [S] at hg <;> norm_num [S, value] <;> linarith
  let Y : Agent → Finset Good := ![S,{0},{4,8},{5,6}]
  have floors : ∀ i, f i ≤ value v i (Y i) := by
    intro i
    fin_cases i
    · exact (hm.state.floor 0).trans
        (value_mono_nonnegative hn 0 (show safeOld 0 ⊆ S by decide))
    · simpa [Y, value] using localFloor_below_common he hf 1
    · exact (localFloor_below_common he hf 2).trans cbank
    · exact (localFloor_below_common he hf 3).trans dbank
  apply hNo
  have hcomplete : Complete Y := by
    apply complete_of_disjoint_cover (by decide)
    intro g
    fin_cases g <;> first
    | exact ⟨0, by decide⟩
    | exact ⟨1, by decide⟩
    | exact ⟨2, by decide⟩
    | exact ⟨3, by decide⟩
  refine ⟨Y, hcomplete, ?_⟩
  apply literalEFX_of_external_heads hn
  intro i j hij
  fin_cases j
  · fin_cases i
    · exact False.elim (hij rfl)
    · intro g hg
      have hc : (S.erase g).card = 3 := by
        rw [Finset.card_erase_of_mem (show g ∈ S from hg), hS]
      simpa [Y, value] using widthsB (S.erase g) (Finset.erase_subset g S) hc
    · exact headBound_mono_budget widthsC cbank
    · intro g hg
      have hc : (S.erase g).card = 3 := by
        rw [Finset.card_erase_of_mem (show g ∈ S from hg), hS]
      exact (widthsD (S.erase g) (Finset.erase_subset g S) hc).trans dbank
  · intro g hg
    have hg0 : g = 0 := Finset.mem_singleton.mp hg
    subst g
    simpa [Y, value] using value_nonnegative v hn i (Y i)
  · exact headBound_mono_budget
      (pure_pair_head_le_local hn hf i ({4,8} : Finset Good) (by decide) (by decide))
      (floors i)
  · exact headBound_mono_budget
      (pure_pair_head_le_local hn hf i ({5,6} : Finset Good) (by decide) (by decide))
      (floors i)

/-- Normalized D-to-C debt branch.  Physical labels: e=0,
T={1,2,3}, P={4,5}, Q={6,7}, free x=8.  The marked Q atom is 6.
The actual strict refund veto uses the physical pair {5,1}.
This is a stand-alone sufficient branch, with no unfinished completion field. -/
theorem safe_two_direct_isolated_target_c_normalized
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f)
    (hm : EightMaximum v 0 f safeOld 2 0 8)
    (hT : SeedSource v safeOld 0) (hQ : SeedSource v safeOld 3)
    (hmix : SafeMixed v)
    (hAC : StrictWholeEnvy v safeOld 0 2)
    (hBF : v 1 0 ≤ value v 1 {4,5})
    (hDF : v 3 0 ≤ value v 3 {6,7})
    (hCP : v 2 0 < v 2 4 + v 2 8)
    (hCQ : v 2 0 < v 2 6 + v 2 8)
    (hrefund : value v 3 {6,7} < v 3 5 + v 3 1) :
    HasCompleteEFX v := by
  classical
  by_contra hNo
  have n00 := hn 0 0
  have n01 := hn 0 1
  have n02 := hn 0 2
  have n03 := hn 0 3
  have n04 := hn 0 4
  have n05 := hn 0 5
  have n06 := hn 0 6
  have n07 := hn 0 7
  have n08 := hn 0 8
  have efloor0 := localFloor_below_common he hf 0
  have n10 := hn 1 0
  have n11 := hn 1 1
  have n12 := hn 1 2
  have n13 := hn 1 3
  have n14 := hn 1 4
  have n15 := hn 1 5
  have n16 := hn 1 6
  have n17 := hn 1 7
  have n18 := hn 1 8
  have efloor1 := localFloor_below_common he hf 1
  have n20 := hn 2 0
  have n21 := hn 2 1
  have n22 := hn 2 2
  have n23 := hn 2 3
  have n24 := hn 2 4
  have n25 := hn 2 5
  have n26 := hn 2 6
  have n27 := hn 2 7
  have n28 := hn 2 8
  have efloor2 := localFloor_below_common he hf 2
  have n30 := hn 3 0
  have n31 := hn 3 1
  have n32 := hn 3 2
  have n33 := hn 3 3
  have n34 := hn 3 4
  have n35 := hn 3 5
  have n36 := hn 3 6
  have n37 := hn 3 7
  have n38 := hn 3 8
  have efloor3 := localFloor_below_common he hf 3
  have floor0 := hm.state.floor 0
  have t2 := le_of_not_gt (hT 2)
  have q2 := le_of_not_gt (hQ 2)
  have path : Relation.TransGen (StrictWholeEnvy v safeOld) 0 2 :=
    Relation.TransGen.single hAC
  have repl1 := hm.safe_triple_crop_lt_of_reach (a := (1 : Good))
    (by decide)
    (fun i => safe_replacement_triple_heads hm hmix (m := (1 : Good)) (by decide) i) path
  have repl2 := hm.safe_triple_crop_lt_of_reach (a := (2 : Good))
    (by decide)
    (fun i => safe_replacement_triple_heads hm hmix (m := (2 : Good)) (by decide) i) path
  have repl3 := hm.safe_triple_crop_lt_of_reach (a := (3 : Good))
    (by decide)
    (fun i => safe_replacement_triple_heads hm hmix (m := (3 : Good)) (by decide) i) path
  norm_num [safeOld, StrictWholeEnvy, value] at hBF hDF hrefund floor0 t2 q2 repl1 repl2 repl3
  have sCx : v 2 7 < v 2 8 := by linarith
  have c123 : v 2 1 + v 2 2 + v 2 3 ≤ v 2 0 := by linarith
  have c127 : v 2 1 + v 2 2 + v 2 7 ≤ v 2 0 := by linarith
  have c137 : v 2 1 + v 2 3 + v 2 7 ≤ v 2 0 := by linarith
  have c237 : v 2 2 + v 2 3 + v 2 7 ≤ v 2 0 := by linarith
  -- First cash family: D can spend any actual S-pair beside B:P and C:6+x.
  have cap3_12 : v 3 1 + v 3 2 ≤ v 3 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f)
      (Y := (![{0},{4,5},{6,8},{1,2}] : Agent → Finset Good))
      (r := 0) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap3_13 : v 3 1 + v 3 3 ≤ v 3 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f)
      (Y := (![{0},{4,5},{6,8},{1,3}] : Agent → Finset Good))
      (r := 0) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap3_17 : v 3 1 + v 3 7 ≤ v 3 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f)
      (Y := (![{0},{4,5},{6,8},{1,7}] : Agent → Finset Good))
      (r := 0) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap3_23 : v 3 2 + v 3 3 ≤ v 3 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f)
      (Y := (![{0},{4,5},{6,8},{2,3}] : Agent → Finset Good))
      (r := 0) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap3_27 : v 3 2 + v 3 7 ≤ v 3 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f)
      (Y := (![{0},{4,5},{6,8},{2,7}] : Agent → Finset Good))
      (r := 0) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap3_37 : v 3 3 + v 3 7 ≤ v 3 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f)
      (Y := (![{0},{4,5},{6,8},{3,7}] : Agent → Finset Good))
      (r := 0) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have qs : v 3 7 < v 3 5 := by linarith [cap3_17]
  have dq_funded : v 3 0 < v 3 5 + v 3 6 := by linarith
  -- Second cash family: C:p+x and D:q+6 are disjoint e-funded pairs.
  have cap0_12 : v 0 1 + v 0 2 ≤ v 0 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f)
      (Y := (![{1,2},{0},{4,8},{5,6}] : Agent → Finset Good))
      (r := 1) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap0_13 : v 0 1 + v 0 3 ≤ v 0 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f)
      (Y := (![{1,3},{0},{4,8},{5,6}] : Agent → Finset Good))
      (r := 1) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap0_17 : v 0 1 + v 0 7 ≤ v 0 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f)
      (Y := (![{1,7},{0},{4,8},{5,6}] : Agent → Finset Good))
      (r := 1) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap0_23 : v 0 2 + v 0 3 ≤ v 0 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f)
      (Y := (![{2,3},{0},{4,8},{5,6}] : Agent → Finset Good))
      (r := 1) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap0_27 : v 0 2 + v 0 7 ≤ v 0 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f)
      (Y := (![{2,7},{0},{4,8},{5,6}] : Agent → Finset Good))
      (r := 1) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap0_37 : v 0 3 + v 0 7 ≤ v 0 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f)
      (Y := (![{3,7},{0},{4,8},{5,6}] : Agent → Finset Good))
      (r := 1) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap1_12 : v 1 1 + v 1 2 ≤ v 1 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f)
      (Y := (![{0},{1,2},{4,8},{5,6}] : Agent → Finset Good))
      (r := 0) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap1_13 : v 1 1 + v 1 3 ≤ v 1 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f)
      (Y := (![{0},{1,3},{4,8},{5,6}] : Agent → Finset Good))
      (r := 0) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap1_17 : v 1 1 + v 1 7 ≤ v 1 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f)
      (Y := (![{0},{1,7},{4,8},{5,6}] : Agent → Finset Good))
      (r := 0) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap1_23 : v 1 2 + v 1 3 ≤ v 1 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f)
      (Y := (![{0},{2,3},{4,8},{5,6}] : Agent → Finset Good))
      (r := 0) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap1_27 : v 1 2 + v 1 7 ≤ v 1 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f)
      (Y := (![{0},{2,7},{4,8},{5,6}] : Agent → Finset Good))
      (r := 0) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap1_37 : v 1 3 + v 1 7 ≤ v 1 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f)
      (Y := (![{0},{3,7},{4,8},{5,6}] : Agent → Finset Good))
      (r := 0) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  -- Every S-three-head at B is a literal all-e eight spend.
  have head1_123 : v 1 1 + v 1 2 + v 1 3 ≤ v 1 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f)
      (Y := (![{0},{1,2,3},{4,8},{5,6}] : Agent → Finset Good))
      (r := 0) (t := 1) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · intro i hi g hg
      fin_cases i <;> fin_cases g <;>
        norm_num at hi <;> norm_num at hg <;> norm_num [value] <;> linarith
  have head1_127 : v 1 1 + v 1 2 + v 1 7 ≤ v 1 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f)
      (Y := (![{0},{1,2,7},{4,8},{5,6}] : Agent → Finset Good))
      (r := 0) (t := 1) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · intro i hi g hg
      fin_cases i <;> fin_cases g <;>
        norm_num at hi <;> norm_num at hg <;> norm_num [value] <;> linarith
  have head1_137 : v 1 1 + v 1 3 + v 1 7 ≤ v 1 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f)
      (Y := (![{0},{1,3,7},{4,8},{5,6}] : Agent → Finset Good))
      (r := 0) (t := 1) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · intro i hi g hg
      fin_cases i <;> fin_cases g <;>
        norm_num at hi <;> norm_num at hg <;> norm_num [value] <;> linarith
  have head1_237 : v 1 2 + v 1 3 + v 1 7 ≤ v 1 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f)
      (Y := (![{0},{2,3,7},{4,8},{5,6}] : Agent → Finset Good))
      (r := 0) (t := 1) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · intro i hi g hg
      fin_cases i <;> fin_cases g <;>
        norm_num at hi <;> norm_num at hg <;> norm_num [value] <;> linarith
  -- For a D-three-head, restore B:P and use the actual Q debt at C.
  have head3_123 : v 3 1 + v 3 2 + v 3 3 ≤ v 3 5 + v 3 6 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f)
      (Y := (![{0},{4,5},{6,8},{1,2,3}] : Agent → Finset Good))
      (r := 0) (t := 3) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · intro i hi g hg
      fin_cases i <;> fin_cases g <;>
        norm_num at hi <;> norm_num at hg <;> norm_num [value] <;> linarith
  have head3_127 : v 3 1 + v 3 2 + v 3 7 ≤ v 3 5 + v 3 6 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f)
      (Y := (![{0},{4,5},{6,8},{1,2,7}] : Agent → Finset Good))
      (r := 0) (t := 3) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · intro i hi g hg
      fin_cases i <;> fin_cases g <;>
        norm_num at hi <;> norm_num at hg <;> norm_num [value] <;> linarith
  have head3_137 : v 3 1 + v 3 3 + v 3 7 ≤ v 3 5 + v 3 6 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f)
      (Y := (![{0},{4,5},{6,8},{1,3,7}] : Agent → Finset Good))
      (r := 0) (t := 3) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · intro i hi g hg
      fin_cases i <;> fin_cases g <;>
        norm_num at hi <;> norm_num at hg <;> norm_num [value] <;> linarith
  have head3_237 : v 3 2 + v 3 3 + v 3 7 ≤ v 3 5 + v 3 6 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f)
      (Y := (![{0},{4,5},{6,8},{2,3,7}] : Agent → Finset Good))
      (r := 0) (t := 3) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · intro i hi g hg
      fin_cases i <;> fin_cases g <;>
        norm_num at hi <;> norm_num at hg <;> norm_num [value] <;> linarith
  have heads1 : HeadBound v 1 ({1,2,3,7} : Finset Good) (v 1 0) := by
    intro g hg
    fin_cases g <;> norm_num at hg <;> norm_num [value] <;> linarith
  have heads2 : HeadBound v 2 ({1,2,3,7} : Finset Good) (value v 2 {4,8}) := by
    intro g hg
    fin_cases g <;> norm_num at hg <;> norm_num [value] <;> linarith
  have heads3 : HeadBound v 3 ({1,2,3,7} : Finset Good) (value v 3 {5,6}) := by
    intro g hg
    fin_cases g <;> norm_num at hg <;> norm_num [value] <;> linarith
  -- Complete literal allocation: A receives old T plus the physical Q refund 7.
  apply hNo
  let Y : Agent → Finset Good := ![{1,2,3,7},{0},{4,8},{5,6}]
  have hfloor : ∀ i, f i ≤ value v i (Y i) := by
    intro i
    fin_cases i <;> norm_num [Y, value] <;> linarith
  have hcomplete : Complete Y := by
    apply complete_of_disjoint_cover (by decide)
    intro g
    fin_cases g <;> first
    | exact ⟨0, by decide⟩
    | exact ⟨1, by decide⟩
    | exact ⟨2, by decide⟩
    | exact ⟨3, by decide⟩
  refine ⟨Y, hcomplete, literalEFX_of_external_heads hn ?_⟩
  intro i j hij
  fin_cases j
  · fin_cases i
    · exact False.elim (hij rfl)
    · simpa [Y, value] using heads1
    · exact heads2
    · exact heads3
  · change HeadBound v i {0} (value v i (Y i))
    intro g hg
    have hg0 : g = 0 := Finset.mem_singleton.mp hg
    subst g
    simpa using value_nonnegative v hn i (Y i)
  · exact headBound_mono_budget
      (pure_pair_head_le_local hn hf i ({4,8} : Finset Good) (by decide) (by decide))
      (hfloor i)
  · exact headBound_mono_budget
      (pure_pair_head_le_local hn hf i ({5,6} : Finset Good) (by decide) (by decide))
      (hfloor i)

/-! Transport the two quartet branches through bijections of the original
physical labels.  The actual surviving refund atom is named 1; the omitted
T atom need not be renamed in these branches. -/

theorem EightMaximum.complete_of_safe_direct_q_atom_targets_BC
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B D : Agent} {x p q a d : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e)
    (hf : IsLocalFloor v e f) (hm : EightMaximum v e f X r t x)
    (hBr : B ≠ r) (hBt : B ≠ t) (hDr : D ≠ r) (hDt : D ≠ t)
    (hBD : B ≠ D) (hT : SeedSource v X t) (hD : SeedSource v X D)
    (hmixed : ∀ i b, b ∈ X t → v i b + v i x ≤ value v i (X i))
    (haT : a ∈ X t) (hP : X B = {p,q})
    (hpair : MarkDebt v X x B r p)
    (hpath : StrictWholeEnvy v X t r)
    (hBF : v B e ≤ value v B (X B))
    (hDF : v D e ≤ value v D (X D))
    (hveto : value v D (X D) < v D q + v D a)
    (hdebt : MarkDebt v X x D B d ∨ MarkDebt v X x D r d) :
    HasCompleteEFX v := by
  classical
  have hdD : d ∈ X D := by
    rcases hdebt with hd | hd <;> exact hd.2.1
  obtain ⟨ρ, γ, ρ0, ρ1, ρ2, ρ3, γ0, γ1, γ4, γ6, γ8, hAlloc0⟩ :=
    exists_safe_two_pro_labels hm.state hBr hBt hDr hDt hBD
      haT hpair.2.1 hdD
  have hAlloc : relabelAllocation ρ γ X = safeOld := by
    exact hAlloc0
  have γ5B : γ 5 ∈ X B := by
    have hh : (5 : Good) ∈ relabelAllocation ρ γ X 1 := by
      rw [hAlloc]
      decide
    have hh' := (mem_image_symm_iff γ (X (ρ 1)) 5).mp hh
    simpa only [ρ1] using hh'
  have γ5 : γ 5 = q := by
    have hmem : γ 5 = p ∨ γ 5 = q := by simpa [hP] using γ5B
    apply hmem.resolve_left
    intro hh
    have h54 : (5 : Good) = 4 := γ.injective (hh.trans γ4.symm)
    norm_num at h54
  have γe : γ.symm e = 0 := by rw [← γ0]; simp
  have γx : γ.symm x = 8 := by rw [← γ8]; simp
  have ρr : ρ.symm r = 2 := by rw [← ρ2]; simp
  have ρt : ρ.symm t = 0 := by rw [← ρ0]; simp
  let w := relabelValuation ρ γ v
  have receipt (i : Agent) :
      value w i (safeOld i) = value v (ρ i) (X (ρ i)) := by
    rw [← hAlloc]
    exact value_relabel_receipt ρ γ v X i
  have hn' : Nonnegative w := relabel_nonnegative ρ γ hn
  have he' : ∀ i, Favorite w i (0 : Good) := by
    simpa only [γe] using relabel_common_favorite ρ γ he
  have hf' : IsLocalFloor w 0 (fun i => f (ρ i)) := by
    simpa only [γe] using relabel_local_floor ρ γ hf
  have hm' : EightMaximum w 0 (fun i => f (ρ i)) safeOld 2 0 8 := by
    simpa only [γe, γx, ρr, ρt, hAlloc] using hm.relabel ρ γ
  have hT' : SeedSource w safeOld 0 := by
    have hh := (seedSource_relabel_iff ρ γ v X 0).mpr
      (by simpa only [ρ0] using hT)
    simpa only [hAlloc] using hh
  have hD' : SeedSource w safeOld 3 := by
    have hh := (seedSource_relabel_iff ρ γ v X 3).mpr
      (by simpa only [ρ3] using hD)
    simpa only [hAlloc] using hh
  have hAC' : StrictWholeEnvy w safeOld 0 2 := by
    have hh := (strictWholeEnvy_relabel_iff ρ γ v X 0 2).mpr
      (by simpa only [ρ0, ρ2] using hpath)
    simpa only [hAlloc] using hh
  have hmix' : SafeMixed w := by
    intro i g hg
    have hg' : g ∈ relabelAllocation ρ γ X 0 := by
      simpa [hAlloc, safeOld] using hg
    have hgT : γ g ∈ X t := by
      have hh := (mem_image_symm_iff γ (X (ρ 0)) g).mp hg'
      simpa only [ρ0] using hh
    rw [receipt]
    simpa only [w, relabelValuation, γ8] using hmixed (ρ i) (γ g) hgT
  have hBF' : w 1 0 ≤ value w 1 {4,5} := by
    change w 1 0 ≤ value w 1 (safeOld 1)
    rw [receipt]
    simpa only [w, relabelValuation, ρ1, γ0] using hBF
  have hDF' : w 3 0 ≤ value w 3 {6,7} := by
    change w 3 0 ≤ value w 3 (safeOld 3)
    rw [receipt]
    simpa only [w, relabelValuation, ρ3, γ0] using hDF
  have hpair' : MarkDebt w safeOld 8 1 2 4 := by
    have hh := (markDebt_relabel_iff ρ γ v X 8 1 2 4).mpr
      (by simpa only [ρ1, ρ2, γ4, γ8] using hpair)
    simpa only [hAlloc] using hh
  have hCP' : w 2 0 < w 2 4 + w 2 8 := by
    simpa [safeOld, value] using hpair'.2.2
  have hveto' : value w 3 {6,7} < w 3 5 + w 3 1 := by
    change value w 3 (safeOld 3) < w 3 5 + w 3 1
    rw [receipt]
    simpa only [w, relabelValuation, ρ3, γ5, γ1] using hveto
  apply unrelabel_complete_efx ρ γ
  rcases hdebt with hDB | hDC
  · have hDB' : MarkDebt w safeOld 8 3 1 6 := by
      have hh := (markDebt_relabel_iff ρ γ v X 8 3 1 6).mpr
        (by simpa only [ρ3, ρ1, γ6, γ8] using hDB)
      simpa only [hAlloc] using hh
    exact safe_two_direct_isolated_target_b_normalized hn' he' hf' hm'
      hT' hD' hmix' hAC' hBF' hDF' hpair' hDB' hveto'
  · have hDC' : MarkDebt w safeOld 8 3 2 6 := by
      have hh := (markDebt_relabel_iff ρ γ v X 8 3 2 6).mpr
        (by simpa only [ρ3, ρ2, γ6, γ8] using hDC)
      simpa only [hAlloc] using hh
    exact safe_two_direct_isolated_target_c_normalized hn' he' hf' hm'
      hT' hD' hmix' hAC' hBF' hDF' hCP'
      (by simpa [safeOld, value] using hDC'.2.2) hveto'

/-- Original-physical core of the isolated-Q refund wing.  The actual
surviving T atom is explicit.  D's required marked-plus-x debt is acquired
from the existing pair-source insertion lemma, then split by its actual
recipient A=t, B, or C=r.  No completion record is supplied. -/
theorem EightMaximum.complete_of_safe_direct_q_atom
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B D : Agent} {x p q m a : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e)
    (hf : IsLocalFloor v e f) (hm : EightMaximum v e f X r t x)
    (hT : SeedSource v X t)
    (hBr : B ≠ r) (hBt : B ≠ t) (hDr : D ≠ r) (hDt : D ≠ t)
    (hBD : B ≠ D) (hD : SeedSource v X D)
    (hmixed : ∀ i b, b ∈ X t → v i b + v i x ≤ value v i (X i))
    (hmT : m ∈ X t) (haT : a ∈ (X t).erase m)
    (hP : X B = {p,q}) (hpq : p ≠ q)
    (hpair : MarkDebt v X x B r p)
    (hpath : StrictWholeEnvy v X t r)
    (hDF : v D e ≤ value v D (X D))
    (hveto : value v D (X D) < v D q + v D a) :
    HasCompleteEFX v := by
  classical
  have hBF : v B e ≤ value v B (X B) := by
    by_contra! hbad
    have hBC : StrictWholeEnvy v X B r := by
      simpa [StrictWholeEnvy, hm.state.bare, value] using hbad
    exact hm.no_pair_debt_along_reach hn hf hBr hBt hpair
      (Relation.ReflTransGen.single hBC)
  rcases hm.pair_source_append_or_debt hn hDr hDt hD with hfull | ⟨J, d, hd⟩
  · exact hfull
  · have hroles := four_agent_roles_exhaust t B r D hBt.symm
      hm.state.triple_ne hDt.symm hBr hBD hDr.symm
    rcases hroles J with hJA | hJB | hJC | hJD
    · subst J
      exact hm.complete_of_safe_direct_debt_to_A hn he hf hBr hBt hDr hDt hBD
        hmixed hmT haT (by simp [hP]) hpq hpair hpath hDF hveto hd
    · subst J
      exact hm.complete_of_safe_direct_q_atom_targets_BC hn he hf
        hBr hBt hDr hDt hBD hT hD hmixed (Finset.mem_of_mem_erase haT)
        hP hpair hpath hBF hDF hveto (Or.inl hd)
    · subst J
      exact hm.complete_of_safe_direct_q_atom_targets_BC hn he hf
        hBr hBt hDr hDt hBD hT hD hmixed (Finset.mem_of_mem_erase haT)
        hP hpair hpath hBF hDF hveto (Or.inr hd)
    · subst J
      exact False.elim (hd.1 rfl)

/-- Exact exported wing of `SafeZeroOneCompletion.two`:

* A=t holds T, B holds the physical pair {p,q}, C=r holds bare e,
  and the remaining agent D holds Q.
* K=C and the strict T-to-K path is the direct edge A -> C.
* D is a third source and has no outgoing strict whole-envy edge; in
  particular it is e-funded.  The natural recut leaves Q at D.
* The q-versus-x comparison at B is strict.  The actual refund veto is
  at that new Q holder D, on an actual physical deletion from T-m+q.

Deleting q itself is impossible by old literal EFX.  Every other deletion
is exactly q plus the remaining T atom, even when its deleted atom is worth
zero.  The core above splits D's actual debt target into A, B, C.
This is not a proof of the other path, holder, or source topologies. -/
theorem EightMaximum.complete_of_safe_two_direct_isolated_refund_veto
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B D : Agent} {x p q m g : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e)
    (hf : IsLocalFloor v e f) (hm : EightMaximum v e f X r t x)
    (hT : SeedSource v X t)
    (hBr : B ≠ r) (hBt : B ≠ t) (hB : SeedSource v X B)
    (hmixed : ∀ i a, a ∈ X t → v i a + v i x ≤ value v i (X i))
    (hmT : m ∈ X t)
    (hcrop : value v B (X B) < value v B (insert x ((X t).erase m)))
    (hpair : MarkDebt v X x B r p)
    (hpath : StrictWholeEnvy v X t r)
    (hDr : D ≠ r) (hDt : D ≠ t) (hBD : B ≠ D)
    (hD : SeedSource v X D)
    (hDisolated : ∀ i, ¬ StrictWholeEnvy v X D i)
    (hP : X B = {p,q})
    (hRefundStrict : v B x < v B q)
    (hg : g ∈ insert q ((X t).erase m))
    (hveto : value v D (X D) <
      value v D ((insert q ((X t).erase m)).erase g)) :
    HasCompleteEFX v := by
  classical
  have hDF : v D e ≤ value v D (X D) := by
    have hh := le_of_not_gt (hDisolated r)
    simpa [StrictWholeEnvy, hm.state.bare, value] using hh
  have hpq : p ≠ q := by
    intro hh
    have hc : (X B).card = 2 := by simpa [hBt] using hm.state.sizes B hBr
    simp [hP, hh] at hc
  have hqB : q ∈ X B := by simp [hP]
  have hqT : q ∉ X t := by
    intro hh
    exact hBt (hm.state.inventory.owner_unique hqB hh)
  have hqrem : q ∉ (X t).erase m :=
    fun hh => hqT (Finset.mem_of_mem_erase hh)
  have hgq : g ≠ q := by
    intro hh
    subst g
    rw [Finset.erase_insert hqrem] at hveto
    exact (not_lt_of_ge (hm.state.efx D t m hmT)) hveto
  have hgrem : g ∈ (X t).erase m :=
    (Finset.mem_insert.mp hg).resolve_left hgq
  have hcard : (((X t).erase m).erase g).card = 1 := by
    rw [Finset.card_erase_of_mem hgrem, Finset.card_erase_of_mem hmT,
      hm.state.sizes t hm.state.triple_ne]
    simp
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
  have haT : a ∈ (X t).erase m := by
    have haa : a ∈ ((X t).erase m).erase g := by simp [ha]
    exact Finset.mem_of_mem_erase haa
  have hqa : q ≠ a := by
    intro hh
    exact hqT (hh.symm ▸ Finset.mem_of_mem_erase haT)
  have hactual : (insert q ((X t).erase m)).erase g = {q,a} := by
    rw [Finset.erase_insert_of_ne hgq.symm, ha]
  have hveto' : value v D (X D) < v D q + v D a := by
    rw [hactual] at hveto
    simpa [value, hqa] using hveto
  exact hm.complete_of_safe_direct_q_atom hn he hf hT
    hBr hBt hDr hDt hBD hD hmixed hmT haT hP hpq hpair hpath hDF hveto'

#print axioms EightMaximum.complete_of_safe_direct_debt_to_A
#print axioms safe_two_direct_isolated_target_b_normalized
#print axioms safe_two_direct_isolated_target_c_normalized
#print axioms EightMaximum.complete_of_safe_direct_q_atom
#print axioms EightMaximum.complete_of_safe_two_direct_isolated_refund_veto

end Pro4AllShared

