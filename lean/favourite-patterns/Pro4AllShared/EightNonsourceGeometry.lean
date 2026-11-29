import Pro4AllShared.EightPackets

/-! Physical and lexicographic checks used by the triple-nonsource cash recuts.
No positive-price assumption is made on the pad or on any deleted good. -/

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

theorem eight_of_disjoint_efx
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {Y : Agent → Finset Good} {s u : Agent}
    (hdis : ∀ i j, i ≠ j → Disjoint (Y i) (Y j))
    (hbare : Y s = {e}) (hus : u ≠ s)
    (hsizes : ∀ i, i ≠ s → (Y i).card = if i = u then 3 else 2)
    (hfloor : ∀ i, f i ≤ value v i (Y i))
    (hEFX : LiteralEFX v Y) : ∃ y, LocalEight v e f Y s u y := by
  have hs : ∀ i, (Y i).card = if i = s then 1 else if i = u then 3 else 2 := by
    intro i
    by_cases his : i = s
    · subst i
      simp [hbare]
    · simp [his, hsizes i his]
  have hsum : (∑ i : Agent, (Y i).card) = 8 := by
    simp_rw [hs]
    fin_cases s <;> fin_cases u <;> simp_all [Fin.sum_univ_succ]
  have hfree : (physicalFree Y).card = 1 := by
    rw [physicalFree_card hdis, hsum]
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hfree
  have hInv : PartialInventory Y {y} := by
    simpa [hy] using PartialInventory.of_disjoint_complement hdis
  exact ⟨y, hInv, hbare, hus, hsizes, hfloor, hEFX⟩

/-- Moving the old triple intact preserves all its literal heads once every
observer's whole receipt weakly increases. All other new packets are pure
pairs or the bare common favourite. -/
theorem eight_recut_keeps_triple
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X Y : Agent → Finset Good} {r t s u : Agent} {x : Good}
    (hn : Nonnegative v) (hf : IsLocalFloor v e f)
    (h8 : LocalEight v e f X r t x)
    (hdis : ∀ i j, i ≠ j → Disjoint (Y i) (Y j))
    (hbare : Y s = {e}) (hus : u ≠ s)
    (hsizes : ∀ i, i ≠ s → (Y i).card = if i = u then 3 else 2)
    (htriple : Y u = X t)
    (hmono : ∀ i, value v i (X i) ≤ value v i (Y i)) :
    ∃ y, LocalEight v e f Y s u y := by
  have hInv := PartialInventory.of_disjoint_complement hdis
  apply eight_of_disjoint_efx hdis hbare hus hsizes
    (fun i => (h8.floor i).trans (hmono i))
  intro i j a ha
  by_cases hij : i = j
  · subst j
    exact value_erase_le v hn i (Y i) a ha
  by_cases hjs : j = s
  · subst j
    have hae : a = e := by simpa [hbare] using ha
    subst a
    simpa [hbare, value] using value_nonnegative v hn i (Y i)
  by_cases hju : j = u
  · subst j
    rw [htriple] at ha ⊢
    exact (h8.efx i t a ha).trans (hmono i)
  · have hc : (Y j).card ≤ 2 := by simp [hsizes j hjs, hju]
    have hpure : e ∉ Y j := pure_of_bare_inventory hInv hbare hjs
    exact (pure_pair_head_le_local hn hf i (Y j) hpure hc a ha).trans
      ((h8.floor i).trans (hmono i))

/-- If every new row except s reaches e, padding an old deficient s to a
physically wider packet contradicts the exact four-objective maximum even
when the pad is worth zero. No old surplus outside s needs preserving. -/
theorem EightMaximum.no_deficient_pad_with_other_rows_funded
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X Y : Agent → Finset Good} {r t a b s : Agent} {x y : Good}
    (hm : EightMaximum v e f X r t x) (hY : LocalEight v e f Y a b y)
    (hs : value v s (X s) < v s e)
    (hgain : value v s (X s) ≤ value v s (Y s))
    (hothers : ∀ i, i ≠ s → v i e ≤ value v i (Y i))
    (hcard : (X s).card < (Y s).card) : False := by
  classical
  have hsub : fundedRows v e X ⊆ fundedRows v e Y := by
    intro i hi
    have hix : v i e ≤ value v i (X i) := by simpa [fundedRows] using hi
    have his : i ≠ s := by intro hh; subst i; exact (not_lt_of_ge hix) hs
    simpa [fundedRows] using hothers i his
  have hsets : fundedRows v e X = fundedRows v e Y :=
    Finset.eq_of_subset_of_card_le hsub (hm.funded Y a b y hY)
  have hfund : fundedCount v e Y = fundedCount v e X := by
    unfold fundedCount
    rw [hsets]
  have hsY : value v s (Y s) < v s e := by
    have hnot : s ∉ fundedRows v e X := by simpa [fundedRows, not_le] using hs
    rw [hsets] at hnot
    simpa [fundedRows, not_le] using hnot
  have hold : ∀ i, i ≠ s → v i e ≤ value v i (X i) := by
    intro i hi
    have hmem : i ∈ fundedRows v e Y := by simpa [fundedRows] using hothers i hi
    rw [← hsets] at hmem
    simpa [fundedRows] using hmem
  have hclipLe : clippedTotal v e X ≤ clippedTotal v e Y := by
    apply Finset.sum_le_sum
    intro i _
    by_cases his : i = s
    · subst i
      exact min_le_min hgain le_rfl
    · rw [min_eq_right (hothers i his)]
      exact min_le_right _ _
  have hclip : clippedTotal v e Y = clippedTotal v e X :=
    le_antisymm (hm.clipped Y a b y hY hfund) hclipLe
  have htermX : ∀ i : Agent,
      (if value v i (X i) < v i e then (X i).card else 0) =
        if i = s then (X s).card else 0 := by
    intro i
    by_cases his : i = s
    · subst i
      simp [hs]
    · simp [his, not_lt_of_ge (hold i his)]
  have htermY : ∀ i : Agent,
      (if value v i (Y i) < v i e then (Y i).card else 0) =
        if i = s then (Y s).card else 0 := by
    intro i
    by_cases his : i = s
    · subst i
      simp [hsY]
    · simp [his, not_lt_of_ge (hothers i his)]
  have hwidthX : deficientWidth v e X = (X s).card := by
    unfold deficientWidth
    simp_rw [htermX]
    simp
  have hwidthY : deficientWidth v e Y = (Y s).card := by
    unfold deficientWidth
    simp_rw [htermY]
    simp
  have hbound := hm.width Y a b y hY hfund hclip
  rw [hwidthX, hwidthY] at hbound
  exact (not_lt_of_ge hbound) hcard


theorem EightMaximum.no_funded_gain
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X Y : Agent → Finset Good} {r t a b s : Agent} {x y : Good}
    (hm : EightMaximum v e f X r t x) (hY : LocalEight v e f Y a b y)
    (hkeep : ∀ i, v i e ≤ value v i (X i) → v i e ≤ value v i (Y i))
    (hs : value v s (X s) < v s e)
    (hsY : v s e ≤ value v s (Y s)) : False := by
  classical
  have hsub : fundedRows v e X ⊆ fundedRows v e Y := by
    intro i hi
    have hx : v i e ≤ value v i (X i) := by simpa [fundedRows] using hi
    simpa [fundedRows] using hkeep i hx
  have heq : fundedRows v e X = fundedRows v e Y :=
    Finset.eq_of_subset_of_card_le hsub (hm.funded Y a b y hY)
  have hx : s ∉ fundedRows v e X := by simpa [fundedRows, not_le] using hs
  have hy : s ∈ fundedRows v e Y := by simpa [fundedRows] using hsY
  apply hx
  rw [heq]
  exact hy

/-- A disjoint seven with all receipts at e is an immediate four-pair portal. -/
theorem all_e_seven_of_disjoint
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {Y : Agent → Finset Good} {r : Agent}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e) (hf : IsLocalFloor v e f)
    (hdis : ∀ i j, i ≠ j → Disjoint (Y i) (Y j))
    (hbare : Y r = {e}) (hsizes : ∀ i, i ≠ r → (Y i).card = 2)
    (hpay : ∀ i, v i e ≤ value v i (Y i)) : HasCompleteEFX v := by
  have hs : ∀ i, (Y i).card = if i = r then 1 else 2 := by
    intro i
    by_cases hir : i = r
    · subst i
      simp [hbare]
    · simp [hir, hsizes i hir]
  have hsum : (∑ i : Agent, (Y i).card) = 7 := by
    simp_rw [hs]
    fin_cases r <;> norm_num [Fin.sum_univ_succ]
  have hfree : (physicalFree Y).card = 2 := by
    rw [physicalFree_card hdis, hsum]
  exact all_e_seven_of_inventory hn he hf
    (PartialInventory.of_disjoint_complement hdis) hfree hbare hsizes hpay

/-! A receipt-valued head interface for a physical recut. Pair packets use
only the given local floors; only packets wider than two need invoices. -/
theorem literalEFX_of_disjoint_pure_heads
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {Y : Agent → Finset Good} {r : Agent}
    (hn : Nonnegative v) (hf : IsLocalFloor v e f)
    (hdis : ∀ i j, i ≠ j → Disjoint (Y i) (Y j))
    (hbare : Y r = {e}) (hfloor : ∀ i, f i ≤ value v i (Y i))
    (hlarge : ∀ i j, i ≠ j → 2 < (Y j).card →
      HeadBound v i (Y j) (value v i (Y i))) : LiteralEFX v Y := by
  have hInv := PartialInventory.of_disjoint_complement hdis
  apply literalEFX_of_external_heads hn
  intro i j hij
  by_cases hjr : j = r
  · subst j
    rw [hbare]
    intro a ha
    have hae : a = e := Finset.mem_singleton.mp ha
    subst a
    simpa using value_nonnegative v hn i (Y i)
  by_cases hbig : 2 < (Y j).card
  · exact hlarge i j hij hbig
  · exact headBound_mono_budget
      (pure_pair_head_le_local hn hf i (Y j)
        (pure_of_bare_inventory hInv hbare hjr) (Nat.le_of_not_gt hbig))
      (hfloor i)

theorem eight_of_disjoint_triple_heads
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {Y : Agent → Finset Good} {r t : Agent}
    (hn : Nonnegative v) (hf : IsLocalFloor v e f)
    (hdis : ∀ i j, i ≠ j → Disjoint (Y i) (Y j))
    (hbare : Y r = {e}) (htr : t ≠ r)
    (hsizes : ∀ i, i ≠ r → (Y i).card = if i = t then 3 else 2)
    (hfloor : ∀ i, f i ≤ value v i (Y i))
    (hheads : ∀ i, i ≠ t → HeadBound v i (Y t) (value v i (Y i))) :
    ∃ y, LocalEight v e f Y r t y := by
  apply eight_of_disjoint_efx hdis hbare htr hsizes hfloor
  apply literalEFX_of_disjoint_pure_heads hn hf hdis hbare hfloor
  intro i j hij hbig
  have hjr : j ≠ r := by
    intro hj
    subst j
    simp [hbare] at hbig
  have hjt : j = t := by
    by_contra hne
    simp [hsizes j hjr, hne] at hbig
  subst j
  exact hheads i hij

theorem disjoint_recut_subsets
    {X Y : Agent → Finset Good}
    (hdis : ∀ i j, i ≠ j → Disjoint (X i) (X j))
    (σ : Equiv.Perm Agent) (hsub : ∀ i, Y i ⊆ X (σ i)) :
    ∀ i j, i ≠ j → Disjoint (Y i) (Y j) := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro g hgi hgj
  exact Finset.disjoint_left.mp
    (hdis (σ i) (σ j) (fun heq => hij (σ.injective heq)))
    (hsub i hgi) (hsub j hgj)


/-- Clipped receipt improvement is sufficient even when old surplus is
discarded. A monotone clipped coordinate also preserves every old e-status. -/
theorem EightMaximum.no_clipped_progress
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
theorem EightMaximum.complete_of_clipped_seven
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
    apply hm.no_clipped_progress hZ
    · intro i
      exact (hmono i).trans (min_le_min (hYZ i) le_rfl)
    · obtain ⟨i, hi⟩ := hstrict
      exact ⟨i, hi.trans_le (min_le_min (hYZ i) le_rfl)⟩

theorem seven_of_disjoint_pair_floors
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

/-- The common case in the indirect cash route: all new rows except the
old deficient row reach e, and that row strictly increases its receipt. -/
theorem EightMaximum.complete_of_deficient_seven
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X Y : Agent → Finset Good} {r t s d : Agent} {x : Good} {F : Finset Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e)
    (hf : IsLocalFloor v e f) (hm : EightMaximum v e f X r t x)
    (h7 : LocalSeven v e f Y s F)
    (hd : value v d (X d) < v d e)
    (hother : ∀ i, i ≠ d → v i e ≤ value v i (Y i))
    (hgain : value v d (X d) < value v d (Y d)) : HasCompleteEFX v := by
  apply hm.complete_of_clipped_seven hn he hf h7
  · intro i
    by_cases hid : i = d
    · subst i
      rw [min_eq_left hd.le]
      exact le_min hgain.le hd.le
    · rw [min_eq_right (hother i hid)]
      exact min_le_right _ _
  · refine ⟨d, ?_⟩
    rw [min_eq_left hd.le]
    exact lt_min hgain hd

theorem EightMaximum.no_deficient_receipt_gain
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X Y : Agent → Finset Good} {r t a b d : Agent} {x y : Good}
    (hm : EightMaximum v e f X r t x) (hY : LocalEight v e f Y a b y)
    (hd : value v d (X d) < v d e)
    (hother : ∀ i, i ≠ d → v i e ≤ value v i (Y i))
    (hgain : value v d (X d) < value v d (Y d)) : False := by
  apply hm.no_clipped_progress hY
  · intro i
    by_cases hid : i = d
    · subst i
      rw [min_eq_left hd.le]
      exact le_min hgain.le hd.le
    · rw [min_eq_right (hother i hid)]
      exact min_le_right _ _
  · refine ⟨d, ?_⟩
    rw [min_eq_left hd.le]
    exact lt_min hgain hd

end Pro4AllShared
