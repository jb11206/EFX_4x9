import Pro4AllShared.EightGraph

/-! Price-independent, physical released-pair recuts for the three-source
safe circuit. The passage from seven to eight is exactly the existing
same-method augmentation; this file isolates its clipped-receipt use. -/
namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation
set_option maxHeartbeats 3000000

private def tpOld : Agent → Finset Good := ![{1,2,3},{4,5},{0},{6,7}]
private def tpT : Finset Good := {1,2,3}
private def tpW : Finset Good := {1,2,3,5}

private theorem tpFloor {v : Valuation} {e : Good} {f : Agent → ℝ}
    (he : ∀ i, Favorite v i e) (hf : IsLocalFloor v e f) (i : Agent) :
    f i ≤ v i e := by
  obtain ⟨p,_,hp⟩ := (hf i).1
  rw [← hp]
  exact he i p

private theorem tpVectorDisjoint {A B C D : Finset Good}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D) :
    ∀ i j : Agent, i ≠ j → Disjoint ((![A,B,C,D] : Agent → Finset Good) i)
      ((![A,B,C,D] : Agent → Finset Good) j) := by
  have hBA := hAB.symm
  have hCA := hAC.symm
  have hDA := hAD.symm
  have hCB := hBC.symm
  have hDB := hBD.symm
  have hDC := hCD.symm
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num at hij
  all_goals assumption

private theorem tpNoClip
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X Y : Agent → Finset Good} {r t a b : Agent} {x y : Good}
    (hm : EightMaximum v e f X r t x) (hY : LocalEight v e f Y a b y)
    (hmono : ∀ i, min (value v i (X i)) (v i e) ≤
      min (value v i (Y i)) (v i e))
    (hstrict : ∃ i, min (value v i (X i)) (v i e) <
      min (value v i (Y i)) (v i e)) : False := by
  classical
  have hsub : fundedRows v e X ⊆ fundedRows v e Y := by
    intro i hi
    have hx : v i e ≤ value v i (X i) := by simpa [fundedRows] using hi
    have hclip := hmono i
    rw [min_eq_right hx] at hclip
    have hy : v i e ≤ value v i (Y i) := hclip.trans (min_le_left _ _)
    simpa [fundedRows] using hy
  have hfund : fundedCount v e Y = fundedCount v e X :=
    le_antisymm (hm.funded Y a b y hY) (Finset.card_le_card hsub)
  obtain ⟨i, hi⟩ := hstrict
  have hsum : clippedTotal v e X < clippedTotal v e Y :=
    Finset.sum_lt_sum (fun j _ => hmono j) ⟨i, Finset.mem_univ i, hi⟩
  exact (not_lt_of_ge (hm.clipped Y a b y hY hfund)) hsum

/-- A genuine seven with strict clipped progress either already completes
or revives to an eight contradicting the old four-objective maximum. -/
private theorem tpCompleteClipSeven
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X Y : Agent → Finset Good} {r t s : Agent} {x : Good} {F : Finset Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e)
    (hf : IsLocalFloor v e f) (hm : EightMaximum v e f X r t x)
    (h7 : LocalSeven v e f Y s F)
    (hmono : ∀ i, min (value v i (X i)) (v i e) ≤
      min (value v i (Y i)) (v i e))
    (hstrict : ∃ i, min (value v i (X i)) (v i e) <
      min (value v i (Y i)) (v i e)) : HasCompleteEFX v := by
  rcases seven_augmentation hn he hf h7 with hfull | ⟨Z, a, b, y, hZ, hYZ⟩
  · exact hfull
  · apply False.elim
    apply tpNoClip hm hZ
    · intro i
      exact (hmono i).trans (min_le_min (hYZ i) le_rfl)
    · obtain ⟨i, hi⟩ := hstrict
      exact ⟨i, hi.trans_le (min_le_min (hYZ i) le_rfl)⟩

private theorem tpSevenPairs
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {Y : Agent → Finset Good} {s : Agent}
    (hn : Nonnegative v) (hf : IsLocalFloor v e f)
    (hdis : ∀ i j, i ≠ j → Disjoint (Y i) (Y j))
    (hbare : Y s = {e}) (hsizes : ∀ i, i ≠ s → (Y i).card = 2)
    (hfloor : ∀ i, f i ≤ value v i (Y i)) :
    LocalSeven v e f Y s (physicalFree Y) := by
  have hs : ∀ i, (Y i).card = if i = s then 1 else 2 := by
    intro i
    by_cases his : i = s
    · subst i
      simp [hbare]
    · simp [his, hsizes i his]
  have hsum : (∑ i : Agent, (Y i).card) = 7 := by
    simp_rw [hs]
    fin_cases s <;> norm_num [Fin.sum_univ_succ]
  have hfree : (physicalFree Y).card = 2 := by
    rw [physicalFree_card hdis, hsum]
  exact local_seven_of_pairs hn hf (PartialInventory.of_disjoint_complement hdis)
    hfree hbare hsizes hfloor

private theorem tpOmit {S : Finset Good} (h : ¬ tpT ⊆ S) :
    ∃ c ∈ tpT, c ∉ S := by
  by_contra! hc
  exact h (fun a ha => hc a ha)

private theorem tpOmitPair {S : Finset Good} (hS : S.card = 2) :
    ∃ c ∈ tpT, c ∉ S := by
  apply tpOmit
  intro h
  have hc := Finset.card_le_card h
  norm_num [tpT, hS] at hc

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


private theorem tpSevenClip {v : Valuation} {f : Agent → ℝ} {Y : Agent → Finset Good}
    {s : Agent}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (hm : EightMaximum v 0 f tpOld 2 0 8)
    (hb : value v 1 (tpOld 1) < v 1 0)
    (hdis : ∀ i j, i ≠ j → Disjoint (Y i) (Y j))
    (hbare : Y s = {0}) (hs : ∀ i, i ≠ s → (Y i).card = 2)
    (ht : value v 0 (tpOld 0) ≤ value v 0 (Y 0))
    (hp1 : v 1 0 ≤ value v 1 (Y 1)) (hp2 : v 2 0 ≤ value v 2 (Y 2))
    (hp3 : v 3 0 ≤ value v 3 (Y 3)) :
    HasCompleteEFX v := by
  have hfloor : ∀ i, f i ≤ value v i (Y i) := by
    intro i
    fin_cases i
    · exact (hm.state.floor 0).trans ht
    · exact (tpFloor he hf 1).trans hp1
    · exact (tpFloor he hf 2).trans hp2
    · exact (tpFloor he hf 3).trans hp3
  have h7 := tpSevenPairs hn hf hdis hbare hs hfloor
  apply tpCompleteClipSeven hn he hf hm h7
  · intro i
    fin_cases i
    · exact min_le_min ht le_rfl
    · exact (min_le_right _ _).trans (le_min hp1 le_rfl)
    · exact (min_le_right _ _).trans (le_min hp2 le_rfl)
    · exact (min_le_right _ _).trans (le_min hp3 le_rfl)
  · refine ⟨1,?_⟩
    rw [min_eq_right hp1, min_eq_left hb.le]
    exact hb

theorem threePair_prices_pair_caps {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (hm : EightMaximum v 0 f tpOld 2 0 8)
    (htpad : ∀ c : Good, c ∈ tpT → value v 0 (tpOld 0) ≤ value v 0 {4,c})
    (hb : value v 1 (tpOld 1) < v 1 0) (hr : v 2 0 ≤ value v 2 {6,8})
    (hd : v 3 0 ≤ value v 3 (tpOld 3)) (hNo : ¬ HasCompleteEFX v)
    {S : Finset Good} (hS : S ⊆ tpW) (h2 : S.card = 2) :
    value v 1 S ≤ v 1 0 ∧ value v 2 S ≤ v 2 0 ∧ value v 3 S ≤ v 3 0 := by
  obtain ⟨c,hc,hcNot⟩ := tpOmitPair h2
  have hc4 : c ≠ 4 := fun h => (show (4 : Good) ∉ tpT by decide) (h ▸ hc)
  have hpadWS : Disjoint ({4,c} : Finset Good) S := tpDisjPad hS hcNot
  have hpadT : ({4,c} : Finset Good) ⊆ ({1,2,3,4} : Finset Good) := by
    intro g hg
    rcases Finset.mem_insert.mp hg with h | h
    · subst g; decide
    · have h' := Finset.mem_singleton.mp h
      subst g
      exact (show tpT ⊆ ({1,2,3,4} : Finset Good) by decide) hc
  have hpad68 : Disjoint ({4,c} : Finset Good) {6,8} :=
    Finset.disjoint_left.mpr (fun g h => Finset.disjoint_left.mp
      (show Disjoint ({1,2,3,4} : Finset Good) {6,8} by decide) (hpadT h))
  have hpad67 : Disjoint ({4,c} : Finset Good) {6,7} :=
    Finset.disjoint_left.mpr (fun g h => Finset.disjoint_left.mp
      (show Disjoint ({1,2,3,4} : Finset Good) {6,7} by decide) (hpadT h))
  have hpad0 : Disjoint ({4,c} : Finset Good) {0} :=
    Finset.disjoint_left.mpr (fun g h => Finset.disjoint_left.mp
      (show Disjoint ({1,2,3,4} : Finset Good) {0} by decide) (hpadT h))
  have hS68 : Disjoint S {6,8} := tpDisjWith hS (by decide)
  have hS67 : Disjoint S {6,7} := tpDisjWith hS (by decide)
  have hS0 : Disjoint S {0} := tpDisjWith hS (by decide)
  have hcardPad : ({4,c} : Finset Good).card = 2 := by
    simp [Finset.card_insert_of_notMem, hc4.symm]
  have ht := htpad c hc
  refine ⟨?_,?_,?_⟩
  · by_contra! hh
    apply hNo
    apply tpSevenClip hn he hf hm hb
      (Y := ![{4,c},S,{6,8},{0}]) (s := 3)
      (tpVectorDisjoint hpadWS hpad68 hpad0 hS68 hS0 (by decide)) rfl
    · intro i hi
      fin_cases i
      · exact hcardPad
      · exact h2
      · exact (show ({6,8} : Finset Good).card = 2 from by decide)
      · exact False.elim (hi rfl)
    · exact ht
    · exact hh.le
    · exact hr
    · simp [value]
  · by_contra! hh
    apply hNo
    apply tpSevenClip hn he hf hm hb (Y := ![{4,c},{0},S,{6,7}]) (s := 1)
      (tpVectorDisjoint hpad0 hpadWS hpad67 hS0.symm (by decide) hS67) rfl
    · intro i hi
      fin_cases i
      · exact hcardPad
      · exact False.elim (hi rfl)
      · exact h2
      · exact (show ({6,7} : Finset Good).card = 2 from by decide)
    · exact ht
    · simp [value]
    · exact hh.le
    · exact hd
  · by_contra! hh
    apply hNo
    apply tpSevenClip hn he hf hm hb (Y := ![{4,c},{0},{6,8},S]) (s := 1)
      (tpVectorDisjoint hpad0 hpad68 hpadWS (by decide) hS0.symm hS68.symm) rfl
    · intro i hi
      fin_cases i
      · exact hcardPad
      · exact False.elim (hi rfl)
      · exact (show ({6,8} : Finset Good).card = 2 from by decide)
      · exact h2
    · exact ht
    · simp [value]
    · exact hr
    · exact hh.le


#print axioms Pro4AllShared.threePair_prices_pair_caps
end Pro4AllShared
