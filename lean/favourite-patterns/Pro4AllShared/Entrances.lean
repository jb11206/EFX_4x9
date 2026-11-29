import Pro4AllShared.Bridges

/-!
# Physical second-favourite entrances
UNCHECKED SOURCE for Lean 4.36.0 and Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
All constructions use actual disjoint physical bundles and literal deletions.
-/

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

def physicalUsed (X : Agent → Finset Good) : Finset Good :=
  Finset.univ.biUnion X

def physicalFree (X : Agent → Finset Good) : Finset Good :=
  Finset.univ \ physicalUsed X

theorem PartialInventory.of_disjoint_complement
    {X : Agent → Finset Good}
    (hdis : ∀ i j, i ≠ j → Disjoint (X i) (X j)) :
    PartialInventory X (physicalFree X) := by
  constructor
  · intro g hg i hi
    have hnot := (Finset.mem_sdiff.mp hg).2
    exact hnot (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩)
  · intro g hg
    have hused : g ∈ physicalUsed X := by simpa [physicalFree] using hg
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hused
    refine ⟨i, hi, ?_⟩
    intro j hj
    by_contra hji
    exact Finset.disjoint_left.mp (hdis j i hji) hj hi

theorem physicalFree_card
    {X : Agent → Finset Good}
    (hdis : ∀ i j, i ≠ j → Disjoint (X i) (X j)) :
    (physicalFree X).card = 9 - ∑ i : Agent, (X i).card := by
  have hused : (physicalUsed X).card = ∑ i : Agent, (X i).card := by
    apply Finset.card_biUnion
    intro i _ j _ hij
    exact hdis i j hij
  unfold physicalFree
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), hused]
  simp

theorem local_seven_of_disjoint_pairs
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r : Agent}
    (hn : Nonnegative v) (hf : IsLocalFloor v e f)
    (hdis : ∀ i j, i ≠ j → Disjoint (X i) (X j))
    (hbare : X r = {e})
    (hsizes : ∀ i, i ≠ r → (X i).card = 2)
    (hfloor : ∀ i, f i ≤ value v i (X i)) :
    LocalEntry v e f := by
  have hs : ∀ i, (X i).card = if i = r then 1 else 2 := by
    intro i
    by_cases hir : i = r
    · subst i
      simp [hbare]
    · simp [hir, hsizes i hir]
  have hsum : (∑ i : Agent, (X i).card) = 7 := by
    simp_rw [hs]
    fin_cases r <;> norm_num [Fin.sum_univ_succ]
  have hfree : (physicalFree X).card = 2 := by
    rw [physicalFree_card hdis, hsum]
  exact Or.inl ⟨X, r, physicalFree X,
    local_seven_of_pairs hn hf (PartialInventory.of_disjoint_complement hdis)
      hfree hbare hsizes hfloor⟩

theorem local_eight_of_disjoint_head_bills
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t : Agent}
    (hn : Nonnegative v) (hf : IsLocalFloor v e f)
    (hdis : ∀ i j, i ≠ j → Disjoint (X i) (X j))
    (hbare : X r = {e}) (htr : t ≠ r)
    (hsizes : ∀ i, i ≠ r → (X i).card = if i = t then 3 else 2)
    (hfloor : ∀ i, f i ≤ value v i (X i))
    (hheads : ∀ i, i ≠ t → ∀ a, a ∈ X t →
      value v i ((X t).erase a) ≤ f i) :
    LocalEntry v e f := by
  have hs : ∀ i, (X i).card = if i = r then 1 else if i = t then 3 else 2 := by
    intro i
    by_cases hir : i = r
    · subst i
      simp [hbare]
    · simp [hir, hsizes i hir]
  have hsum : (∑ i : Agent, (X i).card) = 8 := by
    simp_rw [hs]
    fin_cases r <;> fin_cases t <;> simp_all [Fin.sum_univ_succ]
  have hfree : (physicalFree X).card = 1 := by
    rw [physicalFree_card hdis, hsum]
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hfree
  have hInv : PartialInventory X {x} := by
    simpa [hx] using PartialInventory.of_disjoint_complement hdis
  exact Or.inr ⟨X, r, t, x,
    local_eight_of_external_head_bills hn hf hInv hbare htr hsizes hfloor hheads⟩


/-- Four named physical packets, in three specified rows and the unique
remaining row. -/
def fourRoleAllocation (a b c : Agent) (P Q R S : Finset Good) :
    Agent → Finset Good :=
  fun i => if i = a then P else if i = b then Q else if i = c then R else S

theorem fourRoleAllocation_disjoint
    {a b c r : Agent} {P Q R S : Finset Good}
    (hab : a ≠ b) (hac : a ≠ c) (har : a ≠ r)
    (hbc : b ≠ c) (hbr : b ≠ r) (hcr : c ≠ r)
    (hPQ : Disjoint P Q) (hPR : Disjoint P R) (hPS : Disjoint P S)
    (hQR : Disjoint Q R) (hQS : Disjoint Q S) (hRS : Disjoint R S) :
    ∀ i j, i ≠ j →
      Disjoint (fourRoleAllocation a b c P Q R S i)
        (fourRoleAllocation a b c P Q R S j) := by
  have cover := four_rows_cover a b c r hab hac har hbc hbr hcr
  have hQP := hPQ.symm
  have hRP := hPR.symm
  have hSP := hPS.symm
  have hRQ := hQR.symm
  have hSQ := hQS.symm
  have hSR := hRS.symm
  intro i j hij
  rcases cover i with hi | hi | hi | hi <;>
    rcases cover j with hj | hj | hj | hj <;>
    subst i <;> subst j <;>
    simp_all [fourRoleAllocation, Ne.symm hab, Ne.symm hac, Ne.symm har,
      Ne.symm hbc, Ne.symm hbr, Ne.symm hcr]

/-- Actual disjoint paid packets of sizes 2/2 or 3/2, a third row's physical
second favourite with an unused pad, and a bare common favourite give the
local entrance. Only the other observers must floor-pay the first packet's
heads; its own holder uses nonnegative self-deletion. -/
theorem local_entry_of_two_paid_packets
    {v : Valuation} {e h : Good} {a b c : Agent} {P Q : Finset Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hP : P ⊆ thresholdResidue e h) (hQ : Q ⊆ thresholdResidue e h)
    (hdis : Disjoint P Q)
    (hsizeP : P.card = 2 ∨ P.card = 3) (hsizeQ : Q.card = 2)
    (hpayP : localFloor v e a ≤ value v a P)
    (hpayQ : localFloor v e b ≤ value v b Q)
    (hsecond : SecondFavorite v e c h)
    (headsP : ∀ i, i ≠ a → HeadBound v i P (localFloor v e i)) :
    LocalEntry v e (localFloor v e) := by
  classical
  let rows : Finset Agent := Finset.univ \ {a, b, c}
  have hrows : rows.card = 1 := by
    unfold rows
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp [hab, hac, hbc]
  obtain ⟨r, hr⟩ := Finset.card_pos.mp (show 0 < rows.card by omega)
  have hrA : r ≠ a := by
    intro h
    exact (Finset.mem_sdiff.mp hr).2 (by simp [h])
  have hrB : r ≠ b := by
    intro h
    exact (Finset.mem_sdiff.mp hr).2 (by simp [h])
  have hrC : r ≠ c := by
    intro h
    exact (Finset.mem_sdiff.mp hr).2 (by simp [h])
  have cover := four_rows_cover a b c r hab hac hrA.symm hbc hrB.symm hrC.symm
  let U := thresholdResidue e h \ (P ∪ Q)
  have hsub : P ∪ Q ⊆ thresholdResidue e h := Finset.union_subset hP hQ
  have hU : 0 < U.card := by
    unfold U
    rw [Finset.card_sdiff_of_subset hsub,
      thresholdResidue_card hsecond.1.symm, Finset.card_union_of_disjoint hdis, hsizeQ]
    rcases hsizeP with h2 | h3 <;> omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hU
  have huR : u ∈ thresholdResidue e h := (Finset.mem_sdiff.mp hu).1
  have hue : u ≠ e := ((mem_thresholdResidue e h u).mp huR).1
  have huh : u ≠ h := ((mem_thresholdResidue e h u).mp huR).2
  have huP : u ∉ P := fun hp =>
    (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_left Q hp)
  have huQ : u ∉ Q := fun hq =>
    (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_right P hq)
  have heP : e ∉ P := fun hp =>
    ((mem_thresholdResidue e h e).mp (hP hp)).1 rfl
  have hhP : h ∉ P := fun hp =>
    ((mem_thresholdResidue e h h).mp (hP hp)).2 rfl
  have heQ : e ∉ Q := fun hq =>
    ((mem_thresholdResidue e h e).mp (hQ hq)).1 rfl
  have hhQ : h ∉ Q := fun hq =>
    ((mem_thresholdResidue e h h).mp (hQ hq)).2 rfl
  have hPM : Disjoint P ({h, u} : Finset Good) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    rcases Finset.mem_insert.mp hz' with hh | hu
    · exact hhP (hh ▸ hz)
    · exact huP ((Finset.mem_singleton.mp hu) ▸ hz)
  have hQM : Disjoint Q ({h, u} : Finset Good) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    rcases Finset.mem_insert.mp hz' with hh | hu
    · exact hhQ (hh ▸ hz)
    · exact huQ ((Finset.mem_singleton.mp hu) ▸ hz)
  have hPE : Disjoint P ({e} : Finset Good) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    exact heP ((Finset.mem_singleton.mp hz') ▸ hz)
  have hQE : Disjoint Q ({e} : Finset Good) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    exact heQ ((Finset.mem_singleton.mp hz') ▸ hz)
  have hME : Disjoint ({h, u} : Finset Good) {e} := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    have hze := Finset.mem_singleton.mp hz'
    subst z
    simp [hsecond.1.symm, hue.symm] at hz
  let X := fourRoleAllocation a b c P Q {h, u} {e}
  have hXa : X a = P := by simp [X, fourRoleAllocation]
  have hXb : X b = Q := by simp [X, fourRoleAllocation, hab.symm]
  have hXc : X c = {h, u} := by simp [X, fourRoleAllocation, hac.symm, hbc.symm]
  have hXr : X r = {e} := by simp [X, fourRoleAllocation, hrA, hrB, hrC]
  have hXd : ∀ i j, i ≠ j → Disjoint (X i) (X j) :=
    fourRoleAllocation_disjoint hab hac hrA.symm hbc hrB.symm hrC.symm
      hdis hPM hPE hQM hQE hME
  have hfloor : ∀ i, localFloor v e i ≤ value v i (X i) := by
    intro i
    rcases cover i with hi | hi | hi | hi
    · subst i
      simpa [hXa] using hpayP
    · subst i
      simpa [hXb] using hpayQ
    · subst i
      rw [hXc, second_price hsecond]
      have hcu : v c h ≤ v c h + v c u := le_add_of_nonneg_right (hn c u)
      simpa [value, huh.symm] using hcu
    · subst i
      simpa [hXr, value] using localFloor_le_favorite he r
  rcases hsizeP with h2 | h3
  · apply local_seven_of_disjoint_pairs hn (isLocalFloor_localFloor v e)
      hXd hXr ?_ hfloor
    intro i hir
    rcases cover i with rfl | rfl | rfl | rfl
    · simpa [hXa] using h2
    · simpa [hXb] using hsizeQ
    · simp [hXc, huh.symm]
    · exact False.elim (hir rfl)
  · apply local_eight_of_disjoint_head_bills hn (isLocalFloor_localFloor v e)
      hXd hXr hrA.symm ?_ hfloor ?_
    · intro i hir
      rcases cover i with rfl | rfl | rfl | rfl
      · simp [hXa, h3]
      · simp [hXb, hsizeQ, hab.symm]
      · simp [hXc, hac.symm, huh.symm]
      · exact False.elim (hir rfl)
    · intro i hia z hz
      rw [hXa] at hz ⊢
      exact headsP i hia z hz

/-- Three physically distinct selected residual favourites can be padded
with three different actual unused goods, leaving the common favourite
bare at the remaining row. -/
theorem local_entry_of_three_distinct_seconds
    {v : Valuation} {e : Good} (hn : Nonnegative v)
    (he : ∀ i, Favorite v i e) (p : Agent → Good)
    (hp : ∀ i, SecondFavorite v e i (p i)) (r : Agent)
    (hDistinct : ∀ j k, j ≠ r → k ≠ r → p j = p k → j = k) :
    LocalEntry v e (localFloor v e) := by
  classical
  let A := (Finset.univ : Finset Agent).erase r
  let B := A.image p
  let R := (Finset.univ : Finset Good) \ insert e B
  have hA : A.card = 3 := by simp [A]
  have hB : B.card ≤ 3 := by
    exact (Finset.card_image_le (s := A) (f := p)).trans_eq hA
  have hR : 3 ≤ R.card := by
    have hc := Finset.card_insert_le e B
    unfold R
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ (insert e B))]
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨pad⟩ : Nonempty (↥A ↪ ↥R) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_coe, Fintype.card_coe, hA]
    exact hR
  have memA (j : Agent) (hj : j ≠ r) : j ∈ A :=
    Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
  let q (j : Agent) (hj : j ≠ r) : Good := (pad ⟨j, memA j hj⟩).1
  have qmem (j : Agent) (hj : j ≠ r) : q j hj ∈ R := (pad ⟨j, memA j hj⟩).2
  have qne (j : Agent) (hj : j ≠ r) : q j hj ≠ e := by
    intro h
    exact (Finset.mem_sdiff.mp (qmem j hj)).2 (by simp [h])
  have qanchor (j : Agent) (hj : j ≠ r) (k : Agent) (hk : k ≠ r) :
      q j hj ≠ p k := by
    intro h
    have hpB : p k ∈ B := Finset.mem_image.mpr ⟨k, memA k hk, rfl⟩
    apply (Finset.mem_sdiff.mp (qmem j hj)).2
    rw [h]
    exact Finset.mem_insert_of_mem hpB
  let X : Agent → Finset Good := fun j => if hj : j ≠ r then {p j, q j hj} else {e}
  have hrX : X r = {e} := by simp [X]
  have hjX (j : Agent) (hj : j ≠ r) : X j = {p j, q j hj} := by simp [X, hj]
  have hsizes (j : Agent) (hj : j ≠ r) : (X j).card = 2 := by
    rw [hjX j hj, Finset.card_insert_of_notMem]
    · simp
    · simpa only [Finset.mem_singleton] using (qanchor j hj j hj).symm
  have hdis (j k : Agent) (hjk : j ≠ k) : Disjoint (X j) (X k) := by
    by_cases hj : j = r
    · subst j
      rw [hrX, hjX k hjk.symm]
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      have hze := Finset.mem_singleton.mp hz
      subst z
      rcases Finset.mem_insert.mp hz' with h | h
      · exact (hp k).1 h.symm
      · exact qne k hjk.symm (Finset.mem_singleton.mp h).symm
    by_cases hk : k = r
    · subst k
      rw [hjX j hj, hrX]
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      have hze := Finset.mem_singleton.mp hz'
      subst z
      rcases Finset.mem_insert.mp hz with h | h
      · exact (hp j).1 h.symm
      · exact qne j hj (Finset.mem_singleton.mp h).symm
    rw [hjX j hj, hjX k hk]
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    rw [Finset.mem_insert, Finset.mem_singleton] at hz hz'
    rcases hz with hz | hz <;> rcases hz' with hz' | hz'
    · exact hjk (hDistinct j k hj hk (hz.symm.trans hz'))
    · exact qanchor k hk j hj (hz'.symm.trans hz)
    · exact qanchor j hj k hk (hz.symm.trans hz')
    · have hEq : pad ⟨j, memA j hj⟩ = pad ⟨k, memA k hk⟩ :=
        Subtype.ext (hz.symm.trans hz')
      exact hjk (congrArg Subtype.val (pad.injective hEq))
  have hfloor (j : Agent) : localFloor v e j ≤ value v j (X j) := by
    by_cases hj : j = r
    · subst j
      simpa [hrX, value] using localFloor_le_favorite he r
    · rw [hjX j hj, second_price (hp j), value_insert]
      · simp only [value, Finset.sum_singleton]
        exact le_add_of_nonneg_right (hn j (q j hj))
      · simpa only [Finset.mem_singleton] using (qanchor j hj j hj).symm
  exact local_seven_of_disjoint_pairs hn (isLocalFloor_localFloor v e)
    hdis hrX hsizes hfloor


end Pro4AllShared
