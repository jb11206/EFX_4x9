import Pro4AllShared.EightSafeGeometry
import Pro4AllShared.EightMoves

/-! Additional exact paid-bank cases for the complementary indirect
positive path. With the normalized old T/P/e/Q layout, the two strict
edges are A→D→C. The possible outside veto is then the original T holder
A pricing a real refund head above its new Q receipt. This note does not
assert that the necessary B-native bank always exists. -/
namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation
set_option maxHeartbeats 3000000

def indirectRefundBank (a : Good) : Finset Good :=
  (({1,2,3} : Finset Good).erase a) ∪ {6,7}

private theorem two_indirect_seven_advance
    {v : Valuation} {f : Agent → ℝ} {Y : Agent → Finset Good} {r : Agent}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (hm : EightMaximum v 0 f safeOld 2 0 8)
    (hdis : ∀ i j, i ≠ j → Disjoint (Y i) (Y j))
    (hbare : Y r = {0}) (hsize : ∀ i, i ≠ r → (Y i).card = 2)
    (hA : value v 0 (safeOld 0) ≤ value v 0 (Y 0))
    (hB : v 1 0 ≤ value v 1 (Y 1)) (hC : v 2 0 ≤ value v 2 (Y 2))
    (hD : v 3 0 ≤ value v 3 (Y 3))
    (hDlg : value v 3 (safeOld 3) < v 3 0) :
    HasCompleteEFX v := by
  have hfloor : ∀ i, f i ≤ value v i (Y i) := by
    intro i
    fin_cases i
    · exact (hm.state.floor 0).trans hA
    · exact (localFloor_below_common he hf 1).trans hB
    · exact (localFloor_below_common he hf 2).trans hC
    · exact (localFloor_below_common he hf 3).trans hD
  have h7 := seven_of_disjoint_pair_floors hn hf hdis hbare hsize hfloor
  apply hm.complete_of_clipped_seven hn he hf h7
  · intro i
    fin_cases i
    · exact min_le_min hA le_rfl
    · exact (min_le_right _ _).trans (le_min hB le_rfl)
    · exact (min_le_right _ _).trans (le_min hC le_rfl)
    · exact (min_le_right _ _).trans (le_min hD le_rfl)
  · exact ⟨3, lt_of_lt_of_le ((min_le_left _ _).trans_lt hDlg) (le_min hD le_rfl)⟩

private theorem two_indirect_bank_disj {S : Finset Good} {a : Good}
    (ha : a ∈ ({1,2,3} : Finset Good)) (hS : S ⊆ indirectRefundBank a) :
    Disjoint ({5,a} : Finset Good) S ∧ Disjoint S {4,8} ∧
      Disjoint S {0} ∧ Disjoint ({5,a} : Finset Good) {4,8} ∧
      Disjoint ({5,a} : Finset Good) {0} ∧ ({5,a} : Finset Good).card = 2 := by
  have h1 : Disjoint ({5,a} : Finset Good) (indirectRefundBank a) := by
    fin_cases a <;> norm_num at ha
    all_goals decide
  have h2 : Disjoint (indirectRefundBank a) ({4,8} : Finset Good) := by
    fin_cases a <;> norm_num at ha
    all_goals decide
  have h3 : Disjoint (indirectRefundBank a) ({0} : Finset Good) := by
    fin_cases a <;> norm_num at ha
    all_goals decide
  have h4 : Disjoint ({5,a} : Finset Good) {4,8} := by
    fin_cases a <;> norm_num at ha
    all_goals decide
  have h5 : Disjoint ({5,a} : Finset Good) {0} := by
    fin_cases a <;> norm_num at ha
    all_goals decide
  have h6 : ({5,a} : Finset Good).card = 2 := by
    fin_cases a <;> norm_num at ha
    all_goals decide
  exact ⟨Finset.disjoint_left.mpr (fun g hA hR => Finset.disjoint_left.mp h1 hA (hS hR)),
    Finset.disjoint_left.mpr (fun g hR hC => Finset.disjoint_left.mp h2 (hS hR) hC),
    Finset.disjoint_left.mpr (fun g hR hE => Finset.disjoint_left.mp h3 (hS hR) hE), h4,h5,h6⟩

/-- Either B or D can use any actual native pair of the remaining four
physical labels. The other takes bare e. This includes the original
raw Q_B test and all cross-pair C-side possibilities. -/
theorem complete_safe_two_indirect_paid_bank_pair
    {v : Valuation} {f : Agent → ℝ} {a : Good} {S : Finset Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (hm : EightMaximum v 0 f safeOld 2 0 8)
    (ha : a ∈ ({1,2,3} : Finset Good)) (hS : S ⊆ indirectRefundBank a)
    (hc : S.card = 2)
    (hA : value v 0 (safeOld 0) < value v 0 ({5,a} : Finset Good))
    (hC : v 2 0 ≤ value v 2 ({4,8} : Finset Good))
    (hDlow : value v 3 (safeOld 3) < v 3 0)
    (hbuy : v 1 0 ≤ value v 1 S ∨ v 3 0 ≤ value v 3 S) :
    HasCompleteEFX v := by
  obtain ⟨hAS,hSC,hSE,hAC,hAE,hAcard⟩ := two_indirect_bank_disj ha hS
  rcases hbuy with hB | hD
  · apply two_indirect_seven_advance hn he hf hm
      (Y := ![{5,a},S,{4,8},{0}]) (r := 3)
      (safe_four_vector_disjoint hAS hAC hAE hSC hSE (by decide)) rfl
    · intro i hi
      fin_cases i
      · exact hAcard
      · exact hc
      · exact (show ({4,8} : Finset Good).card = 2 by decide)
      · exact False.elim (hi rfl)
    · exact hA.le
    · exact hB
    · exact hC
    · simp [value]
    · exact hDlow
  · apply two_indirect_seven_advance hn he hf hm
      (Y := ![{5,a},{0},{4,8},S]) (r := 1)
      (safe_four_vector_disjoint hAE hAC hAS (by decide) hSE.symm hSC.symm) rfl
    · intro i hi
      fin_cases i
      · exact hAcard
      · exact False.elim (hi rfl)
      · exact (show ({4,8} : Finset Good).card = 2 by decide)
      · exact hc
    · exact hA.le
    · simp [value]
    · exact hC
    · exact hD
    · exact hDlow

/-- When B fits a native triple of the remaining four physical labels,
only A and C's two proper-head tests are additional. D's bound follows
from the exact paid-pair reduction, not from pure rank guessing. -/
theorem complete_safe_two_indirect_bank_triple
    {v : Valuation} {f : Agent → ℝ} {a : Good} {S : Finset Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (hm : EightMaximum v 0 f safeOld 2 0 8)
    (ha : a ∈ ({1,2,3} : Finset Good)) (hS : S ⊆ indirectRefundBank a)
    (hc : S.card = 3)
    (hA : value v 0 (safeOld 0) < value v 0 ({5,a} : Finset Good))
    (hC : v 2 0 ≤ value v 2 ({4,8} : Finset Good))
    (hDlow : value v 3 (safeOld 3) < v 3 0)
    (hB : v 1 0 ≤ value v 1 S)
    (hAheads : HeadBound v 0 S (value v 0 {5,a}))
    (hCheads : HeadBound v 2 S (value v 2 {4,8})) :
    HasCompleteEFX v := by
  by_contra hNo
  obtain ⟨hAS,hSC,hSE,hAC,hAE,hAcard⟩ := two_indirect_bank_disj ha hS
  let Y : Agent → Finset Good := ![{5,a},S,{4,8},{0}]
  have hD : v 3 0 ≤ value v 3 (Y 3) := by simp [Y,value]
  have hfloor : ∀ i, f i ≤ value v i (Y i) := by
    intro i
    fin_cases i
    · exact (hm.state.floor 0).trans hA.le
    · exact (localFloor_below_common he hf 1).trans hB
    · exact (localFloor_below_common he hf 2).trans hC
    · exact (localFloor_below_common he hf 3).trans hD
  have hsize : ∀ i, i ≠ 3 → (Y i).card = if i = 1 then 3 else 2 := by
    intro i hi
    fin_cases i
    · exact hAcard
    · exact hc
    · exact (show ({4,8} : Finset Good).card = 2 by decide)
    · exact False.elim (hi rfl)
  have hheads : ∀ i, i ≠ 1 → HeadBound v i (Y 1) (value v i (Y i)) := by
    intro i hi
    fin_cases i
    · exact hAheads
    · exact False.elim (hi rfl)
    · exact hCheads
    · intro g hg
      have hg' : g ∈ S := hg
      have hg2 : (S.erase g).card = 2 := by rw [Finset.card_erase_of_mem hg', hc]
      have hsub := (Finset.erase_subset g S).trans hS
      have hh : value v 3 (S.erase g) ≤ v 3 0 := by
        by_contra! hveto
        exact hNo (complete_safe_two_indirect_paid_bank_pair hn he hf hm ha hsub hg2
          hA hC hDlow (Or.inr hveto.le))
      exact hh.trans hD
  obtain ⟨y,hY⟩ := safe_eight_of_receipt_heads hn hf
    (safe_four_vector_disjoint hAS hAC hAE hSC hSE (by decide))
    (show Y 3 = {0} from rfl) (by decide : (1 : Agent) ≠ 3) hsize hfloor hheads
  apply hm.no_clipped_progress hY
  · intro i
    fin_cases i
    · exact min_le_min hA.le le_rfl
    · exact (min_le_right _ _).trans (le_min hB le_rfl)
    · exact (min_le_right _ _).trans (le_min hC le_rfl)
    · exact (min_le_right _ _).trans (le_min hD le_rfl)
  · exact ⟨3, lt_of_lt_of_le ((min_le_left _ _).trans_lt hDlow) (le_min hD le_rfl)⟩

/-- The same indirect recut can give B the full four-label bank, with no
assumption that B funds a shorter subset or its full favorite price. If D owes an actual three-head,
move THAT three-head to D, move bare e to B, and leave its erased atom free.
B then owes no pair head by the paid-bank-pair theorem. -/
theorem complete_safe_two_indirect_bank_four
    {v : Valuation} {f : Agent → ℝ} {a : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (hm : EightMaximum v 0 f safeOld 2 0 8)
    (ha : a ∈ ({1,2,3} : Finset Good))
    (hA : value v 0 (safeOld 0) < value v 0 ({5,a} : Finset Good))
    (hC : v 2 0 ≤ value v 2 ({4,8} : Finset Good))
    (hDlow : value v 3 (safeOld 3) < v 3 0)
    (hB : f 1 ≤ value v 1 (indirectRefundBank a))
    (hAheads : HeadBound v 0 (indirectRefundBank a) (value v 0 {5,a}))
    (hCheads : HeadBound v 2 (indirectRefundBank a) (value v 2 {4,8})) :
    HasCompleteEFX v := by
  by_contra hNo
  let W := indirectRefundBank a
  have hWcard : W.card = 4 := by
    fin_cases a <;> norm_num at ha
    all_goals decide
  have hDheads : HeadBound v 3 W (v 3 0) := by
    intro g hg
    by_contra! hD
    let S := W.erase g
    have hc : S.card = 3 := by rw [show S = W.erase g from rfl, Finset.card_erase_of_mem hg, hWcard]
    have hS : S ⊆ W := Finset.erase_subset _ _
    obtain ⟨hAS,hSC,hSE,hAC,hAE,hAcard⟩ := two_indirect_bank_disj ha hS
    let Y : Agent → Finset Good := ![{5,a},{0},{4,8},S]
    have hb : v 1 0 ≤ value v 1 (Y 1) := by simp [Y,value]
    have hfloor : ∀ i, f i ≤ value v i (Y i) := by
      intro i
      fin_cases i
      · exact (hm.state.floor 0).trans hA.le
      · exact (localFloor_below_common he hf 1).trans hb
      · exact (localFloor_below_common he hf 2).trans hC
      · exact (localFloor_below_common he hf 3).trans hD.le
    have hsize : ∀ i, i ≠ 1 → (Y i).card = if i = 3 then 3 else 2 := by
      intro i hi
      fin_cases i
      · exact hAcard
      · exact False.elim (hi rfl)
      · exact (show ({4,8} : Finset Good).card = 2 from by decide)
      · exact hc
    have hheads : ∀ i, i ≠ 3 → HeadBound v i (Y 3) (value v i (Y i)) := by
      intro i hi
      fin_cases i
      · exact headBound_of_whole hn 0 (hAheads g hg)
      · intro b hmem
        have hmem' : b ∈ S := hmem
        have hc' : (S.erase b).card = 2 := by rw [Finset.card_erase_of_mem hmem',hc]
        have hsub := (Finset.erase_subset b S).trans hS
        have hh : value v 1 (S.erase b) ≤ v 1 0 := by
          by_contra! hbad
          exact hNo (complete_safe_two_indirect_paid_bank_pair hn he hf hm ha hsub hc'
            hA hC hDlow (Or.inl hbad.le))
        exact hh.trans hb
      · exact headBound_of_whole hn 2 (hCheads g hg)
      · exact False.elim (hi rfl)
    obtain ⟨y,hY⟩ := safe_eight_of_receipt_heads hn hf
      (safe_four_vector_disjoint hAE hAC hAS (by decide) hSE.symm hSC.symm)
      (show Y 1 = {0} from rfl) (by decide : (3 : Agent) ≠ 1) hsize hfloor hheads
    apply hm.no_clipped_progress hY
    · intro i
      fin_cases i
      · exact min_le_min hA.le le_rfl
      · exact (min_le_right _ _).trans (le_min hb le_rfl)
      · exact (min_le_right _ _).trans (le_min hC le_rfl)
      · exact (min_le_right _ _).trans (le_min hD.le le_rfl)
    · exact ⟨3, lt_of_lt_of_le ((min_le_left _ _).trans_lt hDlow) (le_min hD.le le_rfl)⟩
  obtain ⟨hAW,hWC,hWE,hAC,hAE,hAcard⟩ :=
    two_indirect_bank_disj (S := W) ha (by intro g hg; exact hg)
  let Y : Agent → Finset Good := ![{5,a},W,{4,8},{0}]
  have hdis : ∀ i j, i ≠ j → Disjoint (Y i) (Y j) :=
    safe_four_vector_disjoint hAW hAC hAE hWC hWE (by decide)
  apply hNo
  refine ⟨Y, ?_, ?_⟩
  · have hcover : ∀ g : Good, ∃ i : Agent, g ∈ Y i := by
      fin_cases a <;> norm_num at ha
      all_goals decide
    intro g
    obtain ⟨i,hi⟩ := hcover g
    exact ⟨i,hi,fun j hj => by
      by_contra hji
      exact Finset.disjoint_left.mp (hdis j i hji) hj hi⟩
  · have hfloor : ∀ i, f i ≤ value v i (Y i) := by
      intro i
      fin_cases i
      · exact (hm.state.floor 0).trans hA.le
      · exact hB
      · exact (localFloor_below_common he hf 2).trans hC
      · simpa [Y,value] using localFloor_below_common he hf 3
    apply literalEFX_of_disjoint_pure_heads hn hf hdis (r := 3) rfl hfloor
    intro i j hij hj
    have hj' : j = 1 := by
      fin_cases j
      · change 2 < ({5,a} : Finset Good).card at hj
        omega
      · decide
      · change 2 < ({4,8} : Finset Good).card at hj
        exact False.elim ((show ¬ 2 < ({4,8} : Finset Good).card from by decide) hj)
      · change 2 < ({0} : Finset Good).card at hj
        exact False.elim ((show ¬ 2 < ({0} : Finset Good).card from by decide) hj)
    subst j
    fin_cases i
    · exact hAheads
    · exact False.elim (hij rfl)
    · exact hCheads
    · simpa [Y,value] using hDheads

/-- The old pair source can become bare without failing monotonicity
whenever its original pair is no more valuable than e. Here D retains its
original Q, even if Q does not reach D's native favourite price. -/
theorem complete_safe_two_indirect_bare_B
    {v : Valuation} {f : Agent → ℝ} {a : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (hm : EightMaximum v 0 f safeOld 2 0 8)
    (ha : a ∈ ({1,2,3} : Finset Good))
    (hA : value v 0 (safeOld 0) < value v 0 ({5,a} : Finset Good))
    (hC : v 2 0 ≤ value v 2 ({4,8} : Finset Good))
    (hB : value v 1 (safeOld 1) ≤ v 1 0) :
    HasCompleteEFX v := by
  let Q : Finset Good := {6,7}
  have hsub : Q ⊆ indirectRefundBank a :=
    fun g hg => Finset.mem_union.mpr (Or.inr hg)
  obtain ⟨hAQ,hQC,hQE,hAC,hAE,hAcard⟩ := two_indirect_bank_disj ha hsub
  let Y : Agent → Finset Good := ![{5,a},{0},{4,8},Q]
  have hmono : ∀ i, value v i (safeOld i) ≤ value v i (Y i) := by
    intro i
    fin_cases i
    · exact hA.le
    · simpa [Y, safeOld, value] using hB
    · simpa [Y, safeOld, value] using hC
    · exact le_rfl
  have hsize : ∀ i, i ≠ 1 → (Y i).card = 2 := by
    intro i hi
    fin_cases i
    · exact hAcard
    · exact False.elim (hi rfl)
    · exact (show ({4,8} : Finset Good).card = 2 from by decide)
    · exact (show Q.card = 2 from by decide)
  have h7 := seven_of_disjoint_pair_floors hn hf
    (safe_four_vector_disjoint hAE hAC hAQ (by decide) hQE.symm hQC.symm)
    (show Y 1 = {0} from rfl) hsize (fun i => (hm.state.floor i).trans (hmono i))
  exact hm.complete_of_monotone_seven hn he hf h7 hmono hA

/-- In the genuinely indirect case the old triple row has no direct
strict edge to bare C, so it is already favorite-funded. If A and C buy
all actual bank pairs, B does not need a bank at all: bare e moves to B,
and D pads its original Q. A zero-priced physical pad still strictly
increases the deficient width once earlier objectives tie. -/
theorem complete_safe_two_indirect_bank_head_cap
    {v : Valuation} {f : Agent → ℝ} {a u : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (hm : EightMaximum v 0 f safeOld 2 0 8)
    (ha : a ∈ ({1,2,3} : Finset Good))
    (hu : u ∈ ({1,2,3} : Finset Good).erase a)
    (hA0 : v 0 0 ≤ value v 0 (safeOld 0))
    (hA : value v 0 (safeOld 0) < value v 0 ({5,a} : Finset Good))
    (hC : v 2 0 ≤ value v 2 ({4,8} : Finset Good))
    (hDlow : value v 3 (safeOld 3) < v 3 0)
    (hW2 : ∀ F : Finset Good, F ⊆ indirectRefundBank a → F.card = 2 →
      value v 0 F ≤ value v 0 {5,a} ∧ value v 2 F ≤ value v 2 {4,8}) :
    HasCompleteEFX v := by
  by_contra hNo
  let Q : Finset Good := {6,7}
  let S := insert u Q
  have huT := Finset.mem_of_mem_erase hu
  have huQ : u ∉ Q := by
    fin_cases u <;> norm_num at huT
    all_goals decide
  have h3 : S.card = 3 := by
    rw [show S = insert u Q from rfl, Finset.card_insert_of_notMem huQ]
    decide
  have hS : S ⊆ indirectRefundBank a := by
    intro g hg
    rcases Finset.mem_insert.mp hg with h | h
    · subst g
      exact Finset.mem_union.mpr (Or.inl hu)
    · exact Finset.mem_union.mpr (Or.inr h)
  obtain ⟨hAS,hSC,hSE,hAC,hAE,hAcard⟩ := two_indirect_bank_disj ha hS
  let Y : Agent → Finset Good := ![{5,a},{0},{4,8},S]
  have hp0 : v 0 0 ≤ value v 0 (Y 0) := hA0.trans hA.le
  have hp1 : v 1 0 ≤ value v 1 (Y 1) := by simp [Y,value]
  have hp2 : v 2 0 ≤ value v 2 (Y 2) := hC
  have hD : value v 3 (safeOld 3) ≤ value v 3 (Y 3) :=
    value_mono_nonnegative hn 3 (Finset.subset_insert u Q)
  have hfloor : ∀ i, f i ≤ value v i (Y i) := by
    intro i
    fin_cases i
    · exact (localFloor_below_common he hf 0).trans hp0
    · exact (localFloor_below_common he hf 1).trans hp1
    · exact (localFloor_below_common he hf 2).trans hp2
    · exact (hm.state.floor 3).trans hD
  have hsz : ∀ i, i ≠ 1 → (Y i).card = if i = 3 then 3 else 2 := by
    intro i hi
    fin_cases i
    · exact hAcard
    · exact False.elim (hi rfl)
    · exact (show ({4,8} : Finset Good).card = 2 from by decide)
    · exact h3
  have hheads : ∀ i, i ≠ 3 → HeadBound v i (Y 3) (value v i (Y i)) := by
    intro i hi g hg
    have hg' : g ∈ S := hg
    have h2 : (S.erase g).card = 2 := by rw [Finset.card_erase_of_mem hg',h3]
    have hsub := (Finset.erase_subset g S).trans hS
    have hc := hW2 _ hsub h2
    have hb : value v 1 (S.erase g) ≤ v 1 0 := by
      by_contra! hbad
      exact hNo (complete_safe_two_indirect_paid_bank_pair hn he hf hm ha hsub h2
        hA hC hDlow (Or.inl hbad.le))
    fin_cases i
    · exact hc.1
    · exact hb.trans hp1
    · exact hc.2
    · exact False.elim (hi rfl)
  obtain ⟨y,hY⟩ := safe_eight_of_receipt_heads hn hf
    (safe_four_vector_disjoint hAE hAC hAS (by decide) hSE.symm hSC.symm)
    (show Y 1 = {0} from rfl) (by decide : (3 : Agent) ≠ 1) hsz hfloor hheads
  apply hm.no_deficient_pad_with_other_rows_funded hY hDlow hD
  · intro i hi
    fin_cases i
    · exact hp0
    · exact hp1
    · exact hp2
    · exact False.elim (hi rfl)
  · exact (show (safeOld (3 : Agent)).card < S.card by rw [h3]; decide)

theorem complete_safe_two_indirect_bank_pad_heads
    {v : Valuation} {f : Agent → ℝ} {a u : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (hm : EightMaximum v 0 f safeOld 2 0 8)
    (ha : a ∈ ({1,2,3} : Finset Good))
    (hu : u ∈ ({1,2,3} : Finset Good).erase a)
    (hA0 : v 0 0 ≤ value v 0 (safeOld 0))
    (hA : value v 0 (safeOld 0) < value v 0 ({5,a} : Finset Good))
    (hC : v 2 0 ≤ value v 2 ({4,8} : Finset Good))
    (hDlow : value v 3 (safeOld 3) < v 3 0)
    (hAc : HeadBound v 0 (insert u ({6,7} : Finset Good)) (value v 0 {5,a}))
    (hCc : HeadBound v 2 (insert u ({6,7} : Finset Good)) (value v 2 {4,8})) :
    HasCompleteEFX v := by
  by_contra hNo
  let Q : Finset Good := {6,7}
  let S := insert u Q
  have huT := Finset.mem_of_mem_erase hu
  have huQ : u ∉ Q := by
    fin_cases u <;> norm_num at huT
    all_goals decide
  have h3 : S.card = 3 := by
    rw [show S = insert u Q from rfl, Finset.card_insert_of_notMem huQ]
    decide
  have hS : S ⊆ indirectRefundBank a := by
    intro g hg
    rcases Finset.mem_insert.mp hg with h | h
    · subst g
      exact Finset.mem_union.mpr (Or.inl hu)
    · exact Finset.mem_union.mpr (Or.inr h)
  obtain ⟨hAS,hSC,hSE,hAC,hAE,hAcard⟩ := two_indirect_bank_disj ha hS
  let Y : Agent → Finset Good := ![{5,a},{0},{4,8},S]
  have hp0 : v 0 0 ≤ value v 0 (Y 0) := hA0.trans hA.le
  have hp1 : v 1 0 ≤ value v 1 (Y 1) := by simp [Y,value]
  have hp2 : v 2 0 ≤ value v 2 (Y 2) := hC
  have hD : value v 3 (safeOld 3) ≤ value v 3 (Y 3) :=
    value_mono_nonnegative hn 3 (Finset.subset_insert u Q)
  have hfloor : ∀ i, f i ≤ value v i (Y i) := by
    intro i
    fin_cases i
    · exact (localFloor_below_common he hf 0).trans hp0
    · exact (localFloor_below_common he hf 1).trans hp1
    · exact (localFloor_below_common he hf 2).trans hp2
    · exact (hm.state.floor 3).trans hD
  have hsz : ∀ i, i ≠ 1 → (Y i).card = if i = 3 then 3 else 2 := by
    intro i hi
    fin_cases i
    · exact hAcard
    · exact False.elim (hi rfl)
    · exact (show ({4,8} : Finset Good).card = 2 from by decide)
    · exact h3
  have hheads : ∀ i, i ≠ 3 → HeadBound v i (Y 3) (value v i (Y i)) := by
    intro i hi g hg
    have hg' : g ∈ S := hg
    have h2 : (S.erase g).card = 2 := by rw [Finset.card_erase_of_mem hg',h3]
    have hsub := (Finset.erase_subset g S).trans hS
    have hb : value v 1 (S.erase g) ≤ v 1 0 := by
      by_contra! hbad
      exact hNo (complete_safe_two_indirect_paid_bank_pair hn he hf hm ha hsub h2
        hA hC hDlow (Or.inl hbad.le))
    fin_cases i
    · exact hAc g hg'
    · exact hb.trans hp1
    · exact hCc g hg'
    · exact False.elim (hi rfl)
  obtain ⟨y,hY⟩ := safe_eight_of_receipt_heads hn hf
    (safe_four_vector_disjoint hAE hAC hAS (by decide) hSE.symm hSC.symm)
    (show Y 1 = {0} from rfl) (by decide : (3 : Agent) ≠ 1) hsz hfloor hheads
  apply hm.no_deficient_pad_with_other_rows_funded hY hDlow hD
  · intro i hi
    fin_cases i
    · exact hp0
    · exact hp1
    · exact hp2
    · exact False.elim (hi rfl)
  · exact (show (safeOld (3 : Agent)).card < S.card by rw [h3]; decide)

/-- Any actual D bank pair that raises the old deficient Q receipt
suffices; it need not pay D's native e. Thus no completion forces D's old
Q to cap every actual W pair in the genuine indirect case. -/
theorem complete_safe_two_indirect_D_pair_gain
    {v : Valuation} {f : Agent → ℝ} {a : Good} {S : Finset Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (hm : EightMaximum v 0 f safeOld 2 0 8)
    (ha : a ∈ ({1,2,3} : Finset Good))
    (hS : S ⊆ indirectRefundBank a) (h2 : S.card = 2)
    (hA0 : v 0 0 ≤ value v 0 (safeOld 0))
    (hA : value v 0 (safeOld 0) < value v 0 ({5,a} : Finset Good))
    (hC : v 2 0 ≤ value v 2 ({4,8} : Finset Good))
    (hDlow : value v 3 (safeOld 3) < v 3 0)
    (hD : value v 3 (safeOld 3) < value v 3 S) :
    HasCompleteEFX v := by
  obtain ⟨hAS,hSC,hSE,hAC,hAE,hAcard⟩ := two_indirect_bank_disj ha hS
  let Y : Agent → Finset Good := ![{5,a},{0},{4,8},S]
  have h0 : v 0 0 ≤ value v 0 (Y 0) := hA0.trans hA.le
  have h1 : v 1 0 ≤ value v 1 (Y 1) := by simp [Y,value]
  have h2' : v 2 0 ≤ value v 2 (Y 2) := hC
  have hfloor : ∀ i, f i ≤ value v i (Y i) := by
    intro i
    fin_cases i
    · exact (localFloor_below_common he hf 0).trans h0
    · exact (localFloor_below_common he hf 1).trans h1
    · exact (localFloor_below_common he hf 2).trans h2'
    · exact (hm.state.floor 3).trans hD.le
  have hsz : ∀ i, i ≠ 1 → (Y i).card = 2 := by
    intro i hi
    fin_cases i
    · exact hAcard
    · exact False.elim (hi rfl)
    · exact (show ({4,8} : Finset Good).card = 2 from by decide)
    · exact h2
  have h7 := seven_of_disjoint_pair_floors hn hf
    (safe_four_vector_disjoint hAE hAC hAS (by decide) hSE.symm hSC.symm)
    (show Y 1 = {0} from rfl) hsz hfloor
  apply hm.complete_of_clipped_seven hn he hf h7
  · intro i
    fin_cases i
    · exact (min_le_right _ _).trans (le_min h0 le_rfl)
    · exact (min_le_right _ _).trans (le_min h1 le_rfl)
    · exact (min_le_right _ _).trans (le_min h2' le_rfl)
    · exact min_le_min hD.le le_rfl
  · exact ⟨3, (min_le_left _ _).trans_lt (lt_min hD hDlow)⟩

#print axioms Pro4AllShared.complete_safe_two_indirect_paid_bank_pair
#print axioms Pro4AllShared.complete_safe_two_indirect_bank_triple
#print axioms Pro4AllShared.complete_safe_two_indirect_bank_four
#print axioms Pro4AllShared.complete_safe_two_indirect_bare_B
#print axioms Pro4AllShared.complete_safe_two_indirect_bank_head_cap
#print axioms Pro4AllShared.complete_safe_two_indirect_D_pair_gain
#print axioms Pro4AllShared.complete_safe_two_indirect_bank_pad_heads
end Pro4AllShared
