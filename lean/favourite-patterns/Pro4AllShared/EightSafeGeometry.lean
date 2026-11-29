import Pro4AllShared.EightNonsourceGeometry

/-!
# Physical recut geometry for globally safe triple-source crossings
The labels below are a transport of the old physical labels; they are not
a new preference tie order. Every head quantifies over physical deletion.
UNCHECKED SOURCE for the pinned Lean/Mathlib versions.
-/

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

def safeOld : Agent → Finset Good := ![{1,2,3},{4,5},{0},{6,7}]

def SafeMixed (v : Valuation) : Prop :=
  ∀ i, ∀ m ∈ ({1,2,3} : Finset Good), v i m + v i 8 ≤ value v i (safeOld i)

structure SafeSourcePrices (v : Valuation) : Prop where
  triple_source : ∀ i, value v i {1,2,3} ≤ value v i (safeOld i)
  pair_source : ∀ i, value v i {4,5} ≤ value v i (safeOld i)
  mixed : SafeMixed v

theorem safe_source_prices
    {v : Valuation}
    (hT : SeedSource v safeOld 0) (hP : SeedSource v safeOld 1)
    (hmix : SafeMixed v) : SafeSourcePrices v := by
  refine ⟨?_, ?_, hmix⟩
  · intro i
    have h := le_of_not_gt (hT i)
    simpa [StrictWholeEnvy, safeOld] using h
  · intro i
    have h := le_of_not_gt (hP i)
    simpa [StrictWholeEnvy, safeOld] using h

/-- A local eight can be checked using its actual triple-head receipts,
with no artificial requirement that a larger retained receipt equal e. -/
theorem safe_eight_of_receipt_heads
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {Y : Agent → Finset Good} {r t : Agent}
    (hn : Nonnegative v) (hf : IsLocalFloor v e f)
    (hdis : ∀ i j, i ≠ j → Disjoint (Y i) (Y j))
    (hbare : Y r = {e}) (htr : t ≠ r)
    (hsizes : ∀ i, i ≠ r → (Y i).card = if i = t then 3 else 2)
    (hfloor : ∀ i, f i ≤ value v i (Y i))
    (hheads : ∀ i, i ≠ t → HeadBound v i (Y t) (value v i (Y i))) :
    ∃ x, LocalEight v e f Y r t x := by
  have inv := PartialInventory.of_disjoint_complement hdis
  apply eight_of_disjoint_efx hdis hbare htr hsizes hfloor
  apply literalEFX_of_external_heads hn
  intro i j hij
  by_cases hjr : j = r
  · subst j
    rw [hbare]
    intro g hg
    have hge : g = e := Finset.mem_singleton.mp hg
    subst g
    simpa using value_nonnegative v hn i (Y i)
  by_cases hjt : j = t
  · subst j
    exact hheads i hij
  · have hcard : (Y j).card ≤ 2 := by simpa [hjt] using (hsizes j hjr).le
    exact headBound_mono_budget
      (pure_pair_head_le_local hn hf i (Y j) (pure_of_bare_inventory inv hbare hjr) hcard)
      (hfloor i)

theorem safe_all_e_eight_of_receipt_heads
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {Y : Agent → Finset Good} {r t : Agent}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e) (hf : IsLocalFloor v e f)
    (hdis : ∀ i j, i ≠ j → Disjoint (Y i) (Y j))
    (hbare : Y r = {e}) (htr : t ≠ r)
    (hsizes : ∀ i, i ≠ r → (Y i).card = if i = t then 3 else 2)
    (hpay : ∀ i, v i e ≤ value v i (Y i))
    (hheads : ∀ i, i ≠ t → HeadBound v i (Y t) (value v i (Y i))) :
    HasCompleteEFX v := by
  obtain ⟨x, hx⟩ := safe_eight_of_receipt_heads hn hf hdis hbare htr hsizes
    (fun i => (localFloor_below_common he hf i).trans (hpay i)) hheads
  exact all_e_eight_complete hn he hx hpay

theorem safe_all_e_seven_of_disjoint
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {Y : Agent → Finset Good} {r : Agent}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e) (hf : IsLocalFloor v e f)
    (hdis : ∀ i j, i ≠ j → Disjoint (Y i) (Y j))
    (hbare : Y r = {e}) (hsizes : ∀ i, i ≠ r → (Y i).card = 2)
    (hpay : ∀ i, v i e ≤ value v i (Y i)) : HasCompleteEFX v := by
  have sizes : ∀ i, (Y i).card = if i = r then 1 else 2 := by
    intro i
    by_cases hir : i = r
    · subst i
      simp [hbare]
    · simp [hir, hsizes i hir]
  have hsum : (∑ i : Agent, (Y i).card) = 7 := by
    simp_rw [sizes]
    fin_cases r <;> simp [Fin.sum_univ_succ]
  have hfree : (physicalFree Y).card = 2 := by rw [physicalFree_card hdis, hsum]
  exact all_e_seven_of_inventory hn he hf
    (PartialInventory.of_disjoint_complement hdis) hfree hbare hsizes hpay

/-- Every actual replacement triple has all old literal heads paid. The
old raw two-head comes from old EFX; the two mixed heads use global safety. -/
theorem safe_replacement_triple_heads
    {v : Valuation} {f : Agent → ℝ}
    (hm : EightMaximum v 0 f safeOld 2 0 8) (hmix : SafeMixed v)
    {m : Good} (hmT : m ∈ ({1,2,3} : Finset Good)) (i : Agent) :
    HeadBound v i (insert 8 (({1,2,3} : Finset Good).erase m))
      (value v i (safeOld i)) := by
  have s1 := hmix i 1 (by decide)
  have s2 := hmix i 2 (by decide)
  have s3 := hmix i 3 (by decide)
  have h1 := hm.state.efx i 0 1 (by decide)
  have h2 := hm.state.efx i 0 2 (by decide)
  have h3 := hm.state.efx i 0 3 (by decide)
  norm_num [safeOld, value] at h1 h2 h3 s1 s2 s3
  intro g hg
  fin_cases m <;> fin_cases g <;> norm_num at hmT <;>
    norm_num at hg <;> norm_num [safeOld, value] <;> linarith

/-- The fixed pair and replacement triple are disjoint from the residual
three-set used in the reverse terminal. -/
theorem safe_reverse_packet_partition :
    Disjoint ({6,7} : Finset Good) {4,5,1} ∧
    Disjoint ({6,7} : Finset Good) {2,3,8} ∧
    Disjoint ({4,5,1} : Finset Good) {2,3,8} := by decide


theorem safe_four_vector_disjoint {A B C D : Finset Good}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D) :
    ∀ i j : Agent, i ≠ j →
      Disjoint ((![A,B,C,D] : Agent → Finset Good) i)
        ((![A,B,C,D] : Agent → Finset Good) j) := by
  have hBA := hAB.symm
  have hCA := hAC.symm
  have hDA := hAD.symm
  have hCB := hBC.symm
  have hDB := hBD.symm
  have hDC := hCD.symm
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num <;> assumption

/-- Select an actual greatest physical pair head of either triple. The
selection compares six physical heads, never a positive-goods quotient. -/
theorem safe_greatest_actual_head
    {v : Valuation} (i : Agent) {Z T : Finset Good} {b : ℝ}
    (hZ : Z.card = 3) (hT : T.card = 3)
    (hbad : ¬ (HeadBound v i Z b ∧ HeadBound v i T b)) :
    ∃ U : Finset Good, U.card = 2 ∧ (U ⊆ Z ∨ U ⊆ T) ∧
      b < value v i U ∧ HeadBound v i Z (value v i U) ∧
      HeadBound v i T (value v i U) := by
  classical
  let E : Finset (Finset Good) := Finset.univ.filter
    (fun U => U.card = 2 ∧ (U ⊆ Z ∨ U ⊆ T))
  have memE (U : Finset Good) :
      U ∈ E ↔ U.card = 2 ∧ (U ⊆ Z ∨ U ⊆ T) := by simp [E]
  have hEn : E.Nonempty := by
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < Z.card by omega)
    refine ⟨Z.erase z, (memE _).mpr ⟨?_, Or.inl (Finset.erase_subset _ _)⟩⟩
    rw [Finset.card_erase_of_mem hz, hZ]
  obtain ⟨U, hUE, hmax⟩ := Finset.exists_max_image E (value v i) hEn
  have hc := (memE U).mp hUE
  have hzcap : HeadBound v i Z (value v i U) := by
    intro z hz
    apply hmax
    apply (memE _).mpr
    refine ⟨?_, Or.inl (Finset.erase_subset _ _)⟩
    rw [Finset.card_erase_of_mem hz, hZ]
  have htcap : HeadBound v i T (value v i U) := by
    intro z hz
    apply hmax
    apply (memE _).mpr
    refine ⟨?_, Or.inr (Finset.erase_subset _ _)⟩
    rw [Finset.card_erase_of_mem hz, hT]
  have hpaid : b < value v i U := by
    by_contra! hle
    exact hbad ⟨headBound_mono_budget hzcap hle, headBound_mono_budget htcap hle⟩
  exact ⟨U, hc.1, hc.2, hpaid, hzcap, htcap⟩

end Pro4AllShared

