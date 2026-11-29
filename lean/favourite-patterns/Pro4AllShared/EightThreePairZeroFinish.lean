import Pro4AllShared.EightThreePairZeroTransport
import Pro4AllShared.EightThreePairArithmetic
import Pro4AllShared.EightThreePairClips
import Pro4AllShared.EightGraphSafeOne

/-!
The remaining zero/one-path circuit with the unique positive path from a
pair source. The recuts preserve literal physical labels, including zero
atoms. In the hard refund case the old bare holder may take a genuine
three-head of the released four-set while the D source keeps its original
pair; this is why no fictitious free-good refund budget is needed.
-/
set_option maxHeartbeats 4000000

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

private def tpT : Finset Good := {1,2,3}
private abbrev tpW : Finset Good := threePairReleased

private theorem tpWhole {v : Valuation} {j : Agent} (h : SeedSource v safeOld j)
    (i : Agent) : value v i (safeOld j) ≤ value v i (safeOld i) :=
  le_of_not_gt (h i)

private theorem tpPad {v : Valuation} {f : Agent → ℝ}
    (hm : EightMaximum v 0 f safeOld 2 0 8) (pr : ThreePairPathPrices v)
    {c : Good} (hc : c ∈ tpT) :
    value v 0 (safeOld 0) < value v 0 ({4,c} : Finset Good) := by
  have hc' : c ∈ safeOld 0 := hc
  have hle := hm.triple_free_price_le_atom_of_safe hc'
    (triple_crop_heads_paid_of_mixed hm.state hc' pr.mixed)
  have ht := pr.triple_owner_crop.2.2
  fin_cases c <;> norm_num [tpT] at hc
  all_goals norm_num [safeOld, value] at ht hle ⊢ <;> linarith

private theorem tpOmit {S : Finset Good} (h : ¬ tpT ⊆ S) :
    ∃ c ∈ tpT, c ∉ S := by
  by_contra! hc
  exact h (fun a ha => hc a ha)

private theorem tpDisjPad {S : Finset Good} {c : Good}
    (hS : S ⊆ tpW) (hc : c ∉ S) : Disjoint ({4,c} : Finset Good) S := by
  apply Finset.disjoint_left.mpr
  intro a ha haS
  rcases Finset.mem_insert.mp ha with he | he
  · subst a
    exact (show (4 : Good) ∉ tpW by decide) (hS haS)
  · have he' := Finset.mem_singleton.mp he
    subst a
    exact hc haS

private theorem tpDisjWith {S : Finset Good} {U : Finset Good}
    (hS : S ⊆ tpW) (hU : Disjoint tpW U) : Disjoint S U :=
  Finset.disjoint_left.mpr (fun a ha hU' => Finset.disjoint_left.mp hU (hS ha) hU')

private theorem tpB0 {v : Valuation} (pr : ThreePairPathPrices v) :
    value v 1 (safeOld 1) < v 1 0 := by
  simpa [StrictWholeEnvy, safeOld, value] using pr.first_pair_to_bare

private theorem tpRpair {v : Valuation} (pr : ThreePairPathPrices v) :
    v 2 0 < value v 2 ({6,8} : Finset Good) := by
  simpa [safeOld, value, add_comm] using pr.second_pair_crop.2.2

/-- A recut with old B holding the bare favorite, either through seven
or eight, has strict clipped progress as soon as T retains its old receipt
and both other rows reach the native floor. -/
private theorem tpClipB
    {v : Valuation} {Y : Agent → Finset Good} (pr : ThreePairPathPrices v)
    (hbare : Y 1 = {0}) (ht : value v 0 (safeOld 0) ≤ value v 0 (Y 0))
    (hr : v 2 0 ≤ value v 2 (Y 2)) (hd : v 3 0 ≤ value v 3 (Y 3)) :
    (∀ i, min (value v i (safeOld i)) (v i 0) ≤ min (value v i (Y i)) (v i 0)) ∧
    (∃ i, min (value v i (safeOld i)) (v i 0) < min (value v i (Y i)) (v i 0)) := by
  have hb : value v 1 (Y 1) = v 1 0 := by simp [hbare, value]
  constructor
  · intro i
    fin_cases i
    · exact min_le_min ht le_rfl
    · exact (min_le_right _ _).trans (le_min hb.symm.le le_rfl)
    · exact (min_le_right _ _).trans (le_min hr le_rfl)
    · exact (min_le_right _ _).trans (le_min hd le_rfl)
  · refine ⟨1, ?_⟩
    rw [hb, min_self, min_eq_left (tpB0 pr).le]
    exact tpB0 pr

private theorem tpEightB {v : Valuation} {f : Agent → ℝ} {Y : Agent → Finset Good} {j : Agent}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (hm : EightMaximum v 0 f safeOld 2 0 8)
    (pr : ThreePairPathPrices v)
    (hdis : ∀ i j, i ≠ j → Disjoint (Y i) (Y j))
    (hbare : Y 1 = {0}) (hj : j ≠ 1)
    (hs : ∀ i, i ≠ 1 → (Y i).card = if i = j then 3 else 2)
    (ht : value v 0 (safeOld 0) ≤ value v 0 (Y 0))
    (hr : v 2 0 ≤ value v 2 (Y 2)) (hd : v 3 0 ≤ value v 3 (Y 3))
    (hheads : ∀ i, i ≠ j → HeadBound v i (Y j) (value v i (Y i))) :
    HasCompleteEFX v := by
  have hfloor : ∀ i, f i ≤ value v i (Y i) := by
    intro i
    fin_cases i
    · exact (hm.state.floor 0).trans ht
    · simpa [hbare, value] using localFloor_below_common he hf 1
    · exact (localFloor_below_common he hf 2).trans hr
    · exact (localFloor_below_common he hf 3).trans hd
  obtain ⟨hmono, hstrict⟩ := tpClipB pr hbare ht hr hd
  obtain ⟨g,hY⟩ := safe_eight_of_receipt_heads hn hf hdis hbare hj hs hfloor hheads
  exact False.elim (hm.no_clipped_progress hY hmono hstrict)

/-- All physical pairs of the released four-set are paid by B's bare
budget, D's bare budget and the old bare holder's budget. The last claim
keeps D's ORIGINAL paid pair; it does not assume q+x is paid by D. -/
private theorem tpW2 {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (hm : EightMaximum v 0 f safeOld 2 0 8)
    (pr : ThreePairPathPrices v) (hNo : ¬ HasCompleteEFX v)
    {S : Finset Good} (hS : S ⊆ tpW) (h2 : S.card = 2) :
    value v 1 S ≤ v 1 0 ∧ value v 2 S ≤ v 2 0 ∧ value v 3 S ≤ v 3 0 := by
  exact threePair_prices_pair_caps hn he hf hm
    (fun c hc => (tpPad hm pr (c := c) hc).le)
    (tpB0 pr) (tpRpair pr).le (threePairPath_second_pair_funded hn hf hm pr)
    hNo hS h2

private theorem tpW3_at_T {v : Valuation} {f : Agent → ℝ}
    (hm : EightMaximum v 0 f safeOld 2 0 8) (pr : ThreePairPathPrices v)
    (hveto : value v 0 ({4,1} : Finset Good) < v 0 2 + v 0 7 ∨
      value v 0 ({4,1} : Finset Good) < v 0 3 + v 0 7) :
    value v 0 (safeOld 0) < value v 0 ({4,7} : Finset Good) ∧
    HeadBound v 0 tpW (value v 0 (safeOld 0)) := by
  have h2 := pr.mixed 0 2 (by decide)
  have h3 := pr.mixed 0 3 (by decide)
  have hh := pr.triple_owner_crop.2.2
  have hP := tpWhole pr.first_pair_source 0
  have ha1 := hm.triple_free_price_le_atom_of_safe (show (1 : Good) ∈ safeOld (0 : Agent) by decide)
    (triple_crop_heads_paid_of_mixed hm.state (show (1 : Good) ∈ safeOld (0 : Agent) by decide) pr.mixed)
  have ha2 := hm.triple_free_price_le_atom_of_safe (show (2 : Good) ∈ safeOld (0 : Agent) by decide)
    (triple_crop_heads_paid_of_mixed hm.state (show (2 : Good) ∈ safeOld (0 : Agent) by decide) pr.mixed)
  have ha3 := hm.triple_free_price_le_atom_of_safe (show (3 : Good) ∈ safeOld (0 : Agent) by decide)
    (triple_crop_heads_paid_of_mixed hm.state (show (3 : Good) ∈ safeOld (0 : Agent) by decide) pr.mixed)
  constructor
  · rcases hveto with hbad | hbad <;>
      norm_num [safeOld, value] at hbad hh h2 h3 ⊢ <;> linarith
  · exact threePair_released_head_at_triple hh hP ha1 ha2 ha3

private theorem tpTriplePaidAt
    {v : Valuation} {i : Agent} {F : Finset Good} {b : ℝ}
    (hF : F ⊆ tpW) (h3 : F.card = 3)
    (hW : ∀ S : Finset Good, S ⊆ tpW → S.card = 2 → value v i S ≤ b) :
    HeadBound v i F b := by
  intro g hg
  have hcard := Finset.card_erase_of_mem hg
  rw [h3] at hcard
  exact hW _ ((Finset.erase_subset _ _).trans hF) hcard

/-- T pays the whole three-head F through its exact W-head bound, hence
also every literal deletion from F. -/
private theorem tpSubhead {v : Valuation} (hn : Nonnegative v) {i : Agent}
    {F : Finset Good} {b : ℝ} (hF : F ⊆ tpW) (h3 : F.card = 3)
    (hW : HeadBound v i tpW b) : value v i F ≤ b := by
  obtain ⟨g,hg,hnot⟩ : ∃ g ∈ tpW, g ∉ F := by
    by_contra! h
    have hh := Finset.card_le_card (show tpW ⊆ F from fun a ha => h a ha)
    norm_num [tpW, threePairReleased, h3] at hh
  have hsub : F ⊆ tpW.erase g := by
    intro a ha
    apply Finset.mem_erase.mpr
    refine ⟨?_, hF ha⟩
    intro heq
    exact hnot (heq ▸ ha)
  exact (value_mono_nonnegative hn i hsub).trans (hW g hg)

/-- Hard refund: move the true old-bare three-head intact and preserve D's
original paid pair. -/
private theorem tpRwide {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (hm : EightMaximum v 0 f safeOld 2 0 8)
    (pr : ThreePairPathPrices v) (hNo : ¬ HasCompleteEFX v)
    (hTW : HeadBound v 0 tpW (value v 0 (safeOld 0)))
    {g : Good} (hg : g ∈ tpW) (hv : v 2 0 < value v 2 (tpW.erase g)) :
    HasCompleteEFX v := by
  let F := tpW.erase g
  have hF : F ⊆ tpW := Finset.erase_subset _ _
  have h3 : F.card = 3 := by
    rw [show F = tpW.erase g from rfl, Finset.card_erase_of_mem hg]
    decide
  obtain ⟨c,hc,hnot⟩ : ∃ c ∈ tpT, c ∉ F := by
    apply tpOmit
    intro hsub
    have hTF : tpT = F :=
      Finset.eq_of_subset_of_card_le hsub (by rw [h3]; decide)
    have hwhole : value v 2 F ≤ v 2 0 := by
      rw [← hTF]
      simpa [tpT, safeOld, value] using tpWhole pr.triple_source 2
    exact (not_lt_of_ge hwhole) hv
  have hc4 : c ≠ 4 := fun h => (show (4 : Good) ∉ tpT by decide) (h ▸ hc)
  have hpadF := tpDisjPad hF hnot
  have hpadT : ({4,c} : Finset Good) ⊆ ({1,2,3,4} : Finset Good) := by
    intro a ha
    rcases Finset.mem_insert.mp ha with h | h
    · subst a; decide
    · have h' := Finset.mem_singleton.mp h
      subst a
      exact (show tpT ⊆ ({1,2,3,4} : Finset Good) by decide) hc
  have hpad67 : Disjoint ({4,c} : Finset Good) {6,7} :=
    Finset.disjoint_left.mpr (fun a h => Finset.disjoint_left.mp
      (show Disjoint ({1,2,3,4} : Finset Good) {6,7} by decide) (hpadT h))
  have hpad0 : Disjoint ({4,c} : Finset Good) {0} :=
    Finset.disjoint_left.mpr (fun a h => Finset.disjoint_left.mp
      (show Disjoint ({1,2,3,4} : Finset Good) {0} by decide) (hpadT h))
  have hF67 : Disjoint F {6,7} := tpDisjWith hF (by decide)
  have hF0 : Disjoint F {0} := tpDisjWith hF (by decide)
  have hcardPad : ({4,c} : Finset Good).card = 2 := by
    simp [Finset.card_insert_of_notMem, hc4.symm]
  have ht := (tpPad hm pr hc).le
  have hd := threePairPath_second_pair_funded hn hf hm pr
  apply tpEightB hn he hf hm pr (Y := ![{4,c},{0},F,{6,7}]) (j := 2)
    (safe_four_vector_disjoint hpad0 hpadF hpad67 hF0.symm (by decide) hF67) rfl (by decide)
  · intro i hi
    fin_cases i
    · exact hcardPad
    · exact False.elim (hi rfl)
    · exact h3
    · exact (show ({6,7} : Finset Good).card = 2 from by decide)
  · exact ht
  · exact hv.le
  · exact hd
  · intro i hi
    fin_cases i
    · intro a ha
      exact ((value_erase_le v hn 0 F a ha).trans (tpSubhead hn hF h3 hTW)).trans ht
    · have hh := tpTriplePaidAt hF h3 (fun _ hS h2 => (tpW2 hn he hf hm pr hNo hS h2).1)
      simpa [value] using hh
    · exact False.elim (hi rfl)
    · exact headBound_mono_budget
        (tpTriplePaidAt hF h3 (fun _ hS h2 => (tpW2 hn he hf hm pr hNo hS h2).2.2)) hd

/-- Once R's actual three-head veto has been ruled out, spend B's own true
head with D on bare e; the two moving pair recipients keep their refunds. -/
private theorem tpBwide {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (hm : EightMaximum v 0 f safeOld 2 0 8)
    (pr : ThreePairPathPrices v) (hNo : ¬ HasCompleteEFX v)
    (ht : value v 0 (safeOld 0) < value v 0 ({4,7} : Finset Good))
    (hTW : HeadBound v 0 tpW (value v 0 (safeOld 0)))
    {g : Good} (hg : g ∈ tpW) (hv : v 1 0 < value v 1 (tpW.erase g)) :
    HasCompleteEFX v := by
  let F := tpW.erase g
  have hF : F ⊆ tpW := Finset.erase_subset _ _
  have h3 : F.card = 3 := by
    rw [show F = tpW.erase g from rfl, Finset.card_erase_of_mem hg]
    decide
  have hF47 : Disjoint F {4,7} := tpDisjWith hF (by decide)
  have hF68 : Disjoint F {6,8} := tpDisjWith hF (by decide)
  have hF0 : Disjoint F {0} := tpDisjWith hF (by decide)
  have hr := (tpRpair pr).le
  let Y : Agent → Finset Good := ![{4,7},F,{6,8},{0}]
  have hfloor : ∀ i, f i ≤ value v i (Y i) := by
    intro i
    fin_cases i
    · exact (hm.state.floor 0).trans ht.le
    · exact (localFloor_below_common he hf 1).trans hv.le
    · exact (localFloor_below_common he hf 2).trans hr
    · simpa [Y, value] using localFloor_below_common he hf 3
  have hheads : ∀ i, i ≠ 1 → HeadBound v i (Y 1) (value v i (Y i)) := by
    intro i hi
    fin_cases i
    · intro a ha
      exact ((value_erase_le v hn 0 F a ha).trans (tpSubhead hn hF h3 hTW)).trans ht.le
    · exact False.elim (hi rfl)
    · exact headBound_mono_budget
        (tpTriplePaidAt hF h3 (fun _ hS h2 => (tpW2 hn he hf hm pr hNo hS h2).2.1)) hr
    · have hh := tpTriplePaidAt hF h3 (fun _ hS h2 => (tpW2 hn he hf hm pr hNo hS h2).2.2)
      simpa [Y, value] using hh
  have hdis : ∀ i j, i ≠ j → Disjoint (Y i) (Y j) :=
    safe_four_vector_disjoint hF47.symm (by decide) (by decide) hF68 hF0 (by decide)
  have hs : ∀ i, i ≠ 3 → (Y i).card = if i = 1 then 3 else 2 := by
    intro i hi
    fin_cases i
    · exact (show ({4,7} : Finset Good).card = 2 from by decide)
    · exact h3
    · exact (show ({6,8} : Finset Good).card = 2 from by decide)
    · exact False.elim (hi rfl)
  obtain ⟨x,hY⟩ := safe_eight_of_receipt_heads hn hf hdis
    (show Y 3 = {0} from rfl) (by decide : (1 : Agent) ≠ 3) hs hfloor hheads
  apply False.elim
  apply hm.no_clipped_progress hY
  · intro i
    fin_cases i
    · exact min_le_min ht.le le_rfl
    · have h := hv.le
      change v 1 0 ≤ value v 1 (Y 1) at h
      exact (min_le_right _ _).trans (le_min h le_rfl)
    · have h := hr
      change v 2 0 ≤ value v 2 (Y 2) at h
      exact (min_le_right _ _).trans (le_min h le_rfl)
    · have h : value v 3 (Y 3) = v 3 0 := by simp [Y, value]
      exact (min_le_right _ _).trans (le_min h.symm.le le_rfl)
  · have h := hv.le
    change v 1 0 ≤ value v 1 (Y 1) at h
    exact ⟨1, by rw [min_eq_right h, min_eq_left (tpB0 pr).le]; exact tpB0 pr⟩

private theorem tpDpaidPq_veto {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (hm : EightMaximum v 0 f safeOld 2 0 8)
    (pr : ThreePairPathPrices v) (hNo : ¬ HasCompleteEFX v) :
    value v 3 ({4,7} : Finset Good) < v 3 0 := by
  by_contra! hd
  apply hNo
  apply tpEightB hn he hf hm pr (Y := ![tpT,{0},{6,8},{4,7}]) (j := 0)
    (by decide) rfl (by decide) (by decide)
  · exact le_rfl
  · exact (tpRpair pr).le
  · exact hd
  · intro i hi a ha
    have ha' : a ∈ tpT := ha
    have hh := hm.state.efx i 0 a ha'
    fin_cases i
    · exact False.elim (hi rfl)
    · exact hh.trans (by simpa [value] using (tpB0 pr).le)
    · exact hh.trans (by simpa [safeOld, value] using (tpRpair pr).le)
    · have hb := tpW2 hn he hf hm pr hNo
        (S := tpT.erase a)
        ((Finset.erase_subset _ _).trans (show tpT ⊆ tpW by decide))
        (by rw [Finset.card_erase_of_mem ha']; decide)
      exact hb.2.2.trans hd

private theorem tpFinal {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (hm : EightMaximum v 0 f safeOld 2 0 8)
    (pr : ThreePairPathPrices v) (hNo : ¬ HasCompleteEFX v)
    (ht : value v 0 (safeOld 0) < value v 0 ({4,7} : Finset Good))
    (hTW : HeadBound v 0 tpW (value v 0 (safeOld 0)))
    (hBW : HeadBound v 1 tpW (v 1 0)) (hRW : HeadBound v 2 tpW (v 2 0)) :
    HasCompleteEFX v := by
  have hD47 := tpDpaidPq_veto hn he hf hm pr hNo
  have hD0 := threePairPath_second_pair_funded hn hf hm pr
  have hD6 := hm.pair_free_price_le_atom hn hf (by decide : (3 : Agent) ≠ 2)
    (by decide : (3 : Agent) ≠ 0) (show (6 : Good) ∈ safeOld (3 : Agent) by decide)
  have hD7 := hm.pair_free_price_le_atom hn hf (by decide : (3 : Agent) ≠ 2)
    (by decide : (3 : Agent) ≠ 0) (show (7 : Good) ∈ safeOld (3 : Agent) by decide)
  have hD := threePair_released_buys_atoms hn hD47 hD0 hD6 hD7 pr.second_pair_owner_crop
  have h0At6 : v 0 6 ≤ value v 0 ({4,7} : Finset Good) := by
    have hh := (value_mono_nonnegative hn 0
      (show ({6} : Finset Good) ⊆ safeOld 3 by decide)).trans
      ((tpWhole pr.second_pair_source 0).trans ht.le)
    simpa [value] using hh
  have h0At8 : v 0 8 ≤ value v 0 ({4,7} : Finset Good) := by
    have hn' := hn 0 1
    have hh := pr.mixed 0 1 (by decide)
    linarith
  exact threePair_released_literal_completion hn he h0At6 h0At8 (tpRpair pr).le
    (headBound_mono_budget hTW ht.le) hBW hRW hD

/-- Exact normalized solution of the remaining three-source pair-path
orientation. -/
theorem threePairPath_normalized
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (hm : EightMaximum v 0 f safeOld 2 0 8)
    (pr : ThreePairPathPrices v) : HasCompleteEFX v := by
  by_cases ht2 : v 0 2 + v 0 7 ≤ value v 0 ({4,1} : Finset Good)
  · by_cases ht3 : v 0 3 + v 0 7 ≤ value v 0 ({4,1} : Finset Good)
    · exact threePairPath_complete_of_triple_refund_heads hn he hf hm pr ht2 ht3
    · exact normalizeHard (Or.inr (lt_of_not_ge ht3))
  · exact normalizeHard (Or.inl (lt_of_not_ge ht2))
where
  normalizeHard
      (hbad : value v 0 ({4,1} : Finset Good) < v 0 2 + v 0 7 ∨
        value v 0 ({4,1} : Finset Good) < v 0 3 + v 0 7) : HasCompleteEFX v := by
    by_contra hNo
    obtain ⟨ht, hTW⟩ := tpW3_at_T hm pr hbad
    have hRW : HeadBound v 2 tpW (v 2 0) := by
      intro g hg
      by_contra! hh
      exact hNo (tpRwide hn he hf hm pr hNo hTW hg hh)
    have hBW : HeadBound v 1 tpW (v 1 0) := by
      intro g hg
      by_contra! hh
      exact hNo (tpBwide hn he hf hm pr hNo ht hTW hg hh)
    exact hNo (tpFinal hn he hf hm pr hNo ht hTW hBW hRW)

/-- The actual and unconditional threePairPath field. -/
theorem threePairPath_complete :
    ∀ {v : Valuation} {e : Good} {f : Agent → ℝ}
      {X : Agent → Finset Good} {r t B D : Agent} {x p q m : Good},
    Nonnegative v → (∀ i, Favorite v i e) → IsLocalFloor v e f →
    EightMaximum v e f X r t x → SeedSource v X t →
    B ≠ r → B ≠ t → D ≠ r → D ≠ t → B ≠ D →
    SeedSource v X B → SeedSource v X D →
    (∀ i a, a ∈ X t → v i a + v i x ≤ value v i (X i)) →
    m ∈ X t → value v D (X D) < value v D (insert x ((X t).erase m)) →
    MarkDebt v X x D r q → MarkDebt v X x B t p →
    Relation.TransGen (StrictWholeEnvy v X) B r → HasCompleteEFX v :=
  threePairPath_of_normalized threePairPath_normalized

#print axioms Pro4AllShared.threePairPath_complete

end Pro4AllShared
