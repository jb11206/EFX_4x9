import Pro4AllShared.Entrances

/-!
# Four-objective physical maximum for the local eight-state

The third objective counts physical goods held below the common favourite.
It is required for a zero-valued pad: a monetary tie can still be a strict
physical improvement. All definitions and proofs use the pinned route.
-/

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

noncomputable def fundedRows (v : Valuation) (e : Good)
    (X : Agent → Finset Good) : Finset Agent := by
  classical
  exact Finset.univ.filter (fun i => v i e ≤ value v i (X i))

noncomputable def fundedCount (v : Valuation) (e : Good)
    (X : Agent → Finset Good) : ℕ := (fundedRows v e X).card

def clippedTotal (v : Valuation) (e : Good) (X : Agent → Finset Good) : ℝ :=
  ∑ i : Agent, min (value v i (X i)) (v i e)

noncomputable def deficientWidth (v : Valuation) (e : Good)
    (X : Agent → Finset Good) : ℕ := by
  classical
  exact ∑ i : Agent, if value v i (X i) < v i e then (X i).card else 0

structure EightMaximum (v : Valuation) (e : Good) (f : Agent → ℝ)
    (X : Agent → Finset Good) (r t : Agent) (x : Good) : Prop where
  state : LocalEight v e f X r t x
  funded : ∀ Y s u y, LocalEight v e f Y s u y →
    fundedCount v e Y ≤ fundedCount v e X
  clipped : ∀ Y s u y, LocalEight v e f Y s u y →
    fundedCount v e Y = fundedCount v e X →
    clippedTotal v e Y ≤ clippedTotal v e X
  width : ∀ Y s u y, LocalEight v e f Y s u y →
    fundedCount v e Y = fundedCount v e X →
    clippedTotal v e Y = clippedTotal v e X →
    deficientWidth v e Y ≤ deficientWidth v e X
  raw : ∀ Y s u y, LocalEight v e f Y s u y →
    fundedCount v e Y = fundedCount v e X →
    clippedTotal v e Y = clippedTotal v e X →
    deficientWidth v e Y = deficientWidth v e X →
    totalReceipt v Y ≤ totalReceipt v X

theorem exists_eight_maximum
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X0 : Agent → Finset Good} {r0 t0 : Agent} {x0 : Good}
    (h0 : LocalEight v e f X0 r0 t0 x0) :
    ∃ X r t x, EightMaximum v e f X r t x := by
  classical
  let T := (Agent → Finset Good) × Agent × Agent × Good
  letI : Fintype T := Fintype.ofFinite _
  let valid (z : T) := LocalEight v e f z.1 z.2.1 z.2.2.1 z.2.2.2
  let C : Finset T := Finset.univ.filter valid
  have hC : C.Nonempty := ⟨(X0,r0,t0,x0), by simp [C, valid, h0]⟩
  obtain ⟨a, ha, haMax⟩ := Finset.exists_max_image C
    (fun z => fundedCount v e z.1) hC
  let C1 := C.filter (fun z => fundedCount v e z.1 = fundedCount v e a.1)
  have hC1 : C1.Nonempty := ⟨a, by simp [C1, ha]⟩
  obtain ⟨b, hb, hbMax⟩ := Finset.exists_max_image C1
    (fun z => clippedTotal v e z.1) hC1
  let C2 := C1.filter (fun z => clippedTotal v e z.1 = clippedTotal v e b.1)
  have hC2 : C2.Nonempty := ⟨b, by simp [C2, hb]⟩
  obtain ⟨c, hc, hcMax⟩ := Finset.exists_max_image C2
    (fun z => deficientWidth v e z.1) hC2
  let C3 := C2.filter (fun z => deficientWidth v e z.1 = deficientWidth v e c.1)
  have hC3 : C3.Nonempty := ⟨c, by simp [C3, hc]⟩
  obtain ⟨d, hd, hdMax⟩ := Finset.exists_max_image C3
    (fun z => totalReceipt v z.1) hC3
  have hd2 : d ∈ C2 := (Finset.mem_filter.mp hd).1
  have hd1 : d ∈ C1 := (Finset.mem_filter.mp hd2).1
  have hd0 : d ∈ C := (Finset.mem_filter.mp hd1).1
  have hdf : fundedCount v e d.1 = fundedCount v e a.1 :=
    (Finset.mem_filter.mp hd1).2
  have hdc : clippedTotal v e d.1 = clippedTotal v e b.1 :=
    (Finset.mem_filter.mp hd2).2
  have hdw : deficientWidth v e d.1 = deficientWidth v e c.1 :=
    (Finset.mem_filter.mp hd).2
  refine ⟨d.1,d.2.1,d.2.2.1,d.2.2.2,?_,?_,?_,?_,?_⟩
  · exact (Finset.mem_filter.mp hd0).2
  · intro Y s u y hY
    rw [hdf]
    exact haMax (Y,s,u,y) (by simp [C, valid, hY])
  · intro Y s u y hY hF
    rw [hdc]
    apply hbMax (Y,s,u,y)
    simp only [C1, Finset.mem_filter]
    exact ⟨by simp [C, valid, hY], hF.trans hdf⟩
  · intro Y s u y hY hF hCl
    rw [hdw]
    apply hcMax (Y,s,u,y)
    simp only [C2, C1, Finset.mem_filter]
    exact ⟨⟨by simp [C, valid, hY], hF.trans hdf⟩, hCl.trans hdc⟩
  · intro Y s u y hY hF hCl hW
    apply hdMax (Y,s,u,y)
    simp only [C3, C2, C1, Finset.mem_filter]
    exact ⟨⟨⟨by simp [C, valid, hY], hF.trans hdf⟩, hCl.trans hdc⟩, hW.trans hdw⟩

theorem fundedRows_mono
    {v : Valuation} {e : Good} {X Y : Agent → Finset Good}
    (hmono : ∀ i, value v i (X i) ≤ value v i (Y i)) :
    fundedRows v e X ⊆ fundedRows v e Y := by
  classical
  intro i hi
  have hf : v i e ≤ value v i (X i) := by simpa [fundedRows] using hi
  have hfy := hf.trans (hmono i)
  simpa [fundedRows] using hfy

theorem clippedTotal_mono
    {v : Valuation} {e : Good} {X Y : Agent → Finset Good}
    (hmono : ∀ i, value v i (X i) ≤ value v i (Y i)) :
    clippedTotal v e X ≤ clippedTotal v e Y := by
  exact Finset.sum_le_sum (fun i _ => min_le_min (hmono i) le_rfl)

theorem clipped_coordinate_eq_of_total_eq
    {v : Valuation} {e : Good} {X Y : Agent → Finset Good}
    (hmono : ∀ i, value v i (X i) ≤ value v i (Y i))
    (heq : clippedTotal v e X = clippedTotal v e Y) (i : Agent) :
    min (value v i (X i)) (v i e) = min (value v i (Y i)) (v i e) := by
  have hle : ∀ j, min (value v j (X j)) (v j e) ≤
      min (value v j (Y j)) (v j e) := fun j => min_le_min (hmono j) le_rfl
  by_contra hne
  have hlt := lt_of_le_of_ne (hle i) hne
  have hsum : clippedTotal v e X < clippedTotal v e Y := by
    exact Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hlt⟩
  exact (ne_of_lt hsum) heq

/-- At the maximum, receipt monotonicity forces both early objectives and
the exact set of e-funded rows to tie. -/
theorem EightMaximum.monetary_ties
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X Y : Agent → Finset Good} {r t s u : Agent} {x y : Good}
    (hm : EightMaximum v e f X r t x) (hY : LocalEight v e f Y s u y)
    (hmono : ∀ i, value v i (X i) ≤ value v i (Y i)) :
    fundedRows v e X = fundedRows v e Y ∧
    fundedCount v e Y = fundedCount v e X ∧
    clippedTotal v e Y = clippedTotal v e X := by
  have hsets : fundedRows v e X = fundedRows v e Y :=
    Finset.eq_of_subset_of_card_le (fundedRows_mono hmono) (hm.funded Y s u y hY)
  have hfund : fundedCount v e Y = fundedCount v e X := by
    unfold fundedCount
    rw [hsets]
  exact ⟨hsets,hfund,le_antisymm (hm.clipped Y s u y hY hfund)
    (clippedTotal_mono hmono)⟩

/-- The exact weak-move condition needed for the physical tie-break. -/
def WeakMovePreservesSize (v : Valuation) (X Y : Agent → Finset Good) : Prop :=
  ∀ i, value v i (X i) = value v i (Y i) → (X i).card ≤ (Y i).card

theorem EightMaximum.deficient_coordinate
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X Y : Agent → Finset Good} {r t s u : Agent} {x y : Good}
    (hm : EightMaximum v e f X r t x) (hY : LocalEight v e f Y s u y)
    (hmono : ∀ i, value v i (X i) ≤ value v i (Y i))
    (i : Agent) (hi : value v i (X i) < v i e) :
    value v i (Y i) < v i e ∧ value v i (X i) = value v i (Y i) := by
  classical
  obtain ⟨hsets,_,hclips⟩ := hm.monetary_ties hY hmono
  have hnX : i ∉ fundedRows v e X := by simpa [fundedRows, not_le] using hi
  have hnY : i ∉ fundedRows v e Y := by rw [← hsets]; exact hnX
  have hiY : value v i (Y i) < v i e := by
    simpa [fundedRows, not_le] using hnY
  have hclip := clipped_coordinate_eq_of_total_eq hmono hclips.symm i
  rw [min_eq_left hi.le, min_eq_left hiY.le] at hclip
  exact ⟨hiY,hclip⟩

theorem EightMaximum.width_mono
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X Y : Agent → Finset Good} {r t s u : Agent} {x y : Good}
    (hm : EightMaximum v e f X r t x) (hY : LocalEight v e f Y s u y)
    (hmono : ∀ i, value v i (X i) ≤ value v i (Y i))
    (hsize : WeakMovePreservesSize v X Y) :
    deficientWidth v e X ≤ deficientWidth v e Y := by
  classical
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : value v i (X i) < v i e
  · obtain ⟨hiY,heq⟩ := hm.deficient_coordinate hY hmono i hi
    simpa [if_pos hi, if_pos hiY] using hsize i heq
  · simp [hi]

theorem EightMaximum.no_strict_receipt_improvement
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X Y : Agent → Finset Good} {r t s u : Agent} {x y : Good}
    (hm : EightMaximum v e f X r t x) (hY : LocalEight v e f Y s u y)
    (hmono : ∀ i, value v i (X i) ≤ value v i (Y i))
    (hsize : WeakMovePreservesSize v X Y)
    (hstrict : ∃ i, value v i (X i) < value v i (Y i)) : False := by
  obtain ⟨_,hfund,hclip⟩ := hm.monetary_ties hY hmono
  have hwidth : deficientWidth v e Y = deficientWidth v e X :=
    le_antisymm (hm.width Y s u y hY hfund hclip) (hm.width_mono hY hmono hsize)
  have hraw := hm.raw Y s u y hY hfund hclip hwidth
  obtain ⟨i,hi⟩ := hstrict
  have hgt : totalReceipt v X < totalReceipt v Y := by
    exact Finset.sum_lt_sum (fun j _ => hmono j) ⟨i, Finset.mem_univ i, hi⟩
  exact (not_lt_of_ge hraw) hgt

/-- A zero-valued pad at a still-deficient row is a strict physical
improvement even when every monetary comparison ties. -/
theorem EightMaximum.no_deficient_physical_growth
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X Y : Agent → Finset Good} {r t s u : Agent} {x y : Good}
    (hm : EightMaximum v e f X r t x) (hY : LocalEight v e f Y s u y)
    (hmono : ∀ i, value v i (X i) ≤ value v i (Y i))
    (hsize : WeakMovePreservesSize v X Y)
    (hstrict : ∃ i, value v i (X i) < v i e ∧ (X i).card < (Y i).card) :
    False := by
  classical
  obtain ⟨_,hfund,hclip⟩ := hm.monetary_ties hY hmono
  have hwidth := hm.width Y s u y hY hfund hclip
  obtain ⟨i,hi,hcard⟩ := hstrict
  have hle : ∀ j,
      (if value v j (X j) < v j e then (X j).card else 0) ≤
      (if value v j (Y j) < v j e then (Y j).card else 0) := by
    intro j
    by_cases hj : value v j (X j) < v j e
    · obtain ⟨hjY,heq⟩ := hm.deficient_coordinate hY hmono j hj
      simpa [hj,hjY] using hsize j heq
    · simp [hj]
  have hiY := (hm.deficient_coordinate hY hmono i hi).1
  have hgt : deficientWidth v e X < deficientWidth v e Y := by
    apply Finset.sum_lt_sum (fun j _ => hle j)
    exact ⟨i,Finset.mem_univ i,by simpa [hi,hiY] using hcard⟩
  exact (not_lt_of_ge hwidth) hgt

end Pro4AllShared
