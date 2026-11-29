import Pro4AllShared.EightMaximum
import Pro4AllShared.SevenAugmentation

/-!
# Physical moves at the four-objective eight-state maximum

The receipt comparison uses the physical tie-break only for rows below e.
This is essential when seven-state revival sends an e-funded pair row to
the bare favourite at the same receipt. Every inventory and deletion here
is literal, including zero-priced labels. Source awaits pinned replay.
-/

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

/-- Only originally deficient rows enter the physical-width objective. -/
def DeficientWeakMovePreservesSize (v : Valuation) (e : Good)
    (X Y : Agent → Finset Good) : Prop :=
  ∀ i, value v i (X i) < v i e →
    value v i (X i) = value v i (Y i) → (X i).card ≤ (Y i).card

theorem EightMaximum.width_mono_deficient
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X Y : Agent → Finset Good} {r t s u : Agent} {x y : Good}
    (hm : EightMaximum v e f X r t x) (hY : LocalEight v e f Y s u y)
    (hmono : ∀ i, value v i (X i) ≤ value v i (Y i))
    (hsize : DeficientWeakMovePreservesSize v e X Y) :
    deficientWidth v e X ≤ deficientWidth v e Y := by
  classical
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : value v i (X i) < v i e
  · obtain ⟨hiY, heq⟩ := hm.deficient_coordinate hY hmono i hi
    simpa [hi, hiY] using hsize i hi heq
  · simp [hi]

theorem EightMaximum.no_strict_receipt_improvement_deficient
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X Y : Agent → Finset Good} {r t s u : Agent} {x y : Good}
    (hm : EightMaximum v e f X r t x) (hY : LocalEight v e f Y s u y)
    (hmono : ∀ i, value v i (X i) ≤ value v i (Y i))
    (hsize : DeficientWeakMovePreservesSize v e X Y)
    (hstrict : ∃ i, value v i (X i) < value v i (Y i)) : False := by
  obtain ⟨_, hfund, hclip⟩ := hm.monetary_ties hY hmono
  have hwidth : deficientWidth v e Y = deficientWidth v e X :=
    le_antisymm (hm.width Y s u y hY hfund hclip)
      (hm.width_mono_deficient hY hmono hsize)
  have hraw := hm.raw Y s u y hY hfund hclip hwidth
  obtain ⟨i, hi⟩ := hstrict
  have hgt : totalReceipt v X < totalReceipt v Y := by
    exact Finset.sum_lt_sum (fun j _ => hmono j) ⟨i, Finset.mem_univ i, hi⟩
  exact (not_lt_of_ge hraw) hgt

theorem EightMaximum.no_deficient_physical_growth_deficient
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X Y : Agent → Finset Good} {r t s u : Agent} {x y : Good}
    (hm : EightMaximum v e f X r t x) (hY : LocalEight v e f Y s u y)
    (hmono : ∀ i, value v i (X i) ≤ value v i (Y i))
    (hsize : DeficientWeakMovePreservesSize v e X Y)
    (hstrict : ∃ i, value v i (X i) < v i e ∧ (X i).card < (Y i).card) :
    False := by
  classical
  obtain ⟨_, hfund, hclip⟩ := hm.monetary_ties hY hmono
  have hwidth := hm.width Y s u y hY hfund hclip
  obtain ⟨i, hi, hcard⟩ := hstrict
  have hle : ∀ j,
      (if value v j (X j) < v j e then (X j).card else 0) ≤
      (if value v j (Y j) < v j e then (Y j).card else 0) := by
    intro j
    by_cases hj : value v j (X j) < v j e
    · obtain ⟨hjY, heq⟩ := hm.deficient_coordinate hY hmono j hj
      simpa [hj, hjY] using hsize j hj heq
    · simp [hj]
  have hiY := (hm.deficient_coordinate hY hmono i hi).1
  have hgt : deficientWidth v e X < deficientWidth v e Y := by
    apply Finset.sum_lt_sum (fun j _ => hle j)
    exact ⟨i, Finset.mem_univ i, by simpa [hi, hiY] using hcard⟩
  exact (not_lt_of_ge hwidth) hgt

/-- A monotone seven-state recut strictly improving the old triple holder
already completes the instance: revival otherwise contradicts maximality. -/
theorem EightMaximum.complete_of_monotone_seven
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X Y : Agent → Finset Good} {r t s : Agent} {x : Good} {F : Finset Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e)
    (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x) (h7 : LocalSeven v e f Y s F)
    (hmono : ∀ i, value v i (X i) ≤ value v i (Y i))
    (htripleGain : value v t (X t) < value v t (Y t)) :
    HasCompleteEFX v := by
  rcases seven_augmentation hn he hf h7 with hfull | ⟨Z, a, b, z, hZ, hYZ⟩
  · exact hfull
  · have hXZ : ∀ i, value v i (X i) ≤ value v i (Z i) :=
      fun i => (hmono i).trans (hYZ i)
    have hgain : value v t (X t) < value v t (Z t) :=
      htripleGain.trans_le (hYZ t)
    have hsize : DeficientWeakMovePreservesSize v e X Z := by
      intro i hi heq
      have hir : i ≠ r := by
        intro hir
        subst i
        simpa [hm.state.bare, value] using hi
      have hit : i ≠ t := by
        intro hit
        subst i
        exact (ne_of_lt hgain) heq
      have hia : i ≠ a := by
        intro hia
        subst i
        have hZval : value v a (Z a) = v a e := by simp [hZ.bare, value]
        exact (not_lt_of_ge (le_of_eq (heq.trans hZval).symm)) hi
      have hXcard : (X i).card = 2 := by
        simpa [hit] using hm.state.sizes i hir
      rw [hXcard, hZ.sizes i hia]
      split <;> omega
    exact False.elim
      (hm.no_strict_receipt_improvement_deficient hZ hXZ hsize ⟨t, hgain⟩)

/-- Permuting physical packets keeps the exact free set. -/
theorem PartialInventory.reindex
    {X : Agent → Finset Good} {F : Finset Good}
    (hX : PartialInventory X F) (σ : Equiv.Perm Agent) :
    PartialInventory (fun i => X (σ i)) F := by
  constructor
  · intro g hg i
    exact hX.free g hg (σ i)
  · intro g hg
    obtain ⟨i, hi, hu⟩ := hX.owned g hg
    refine ⟨σ.symm i, by simpa using hi, ?_⟩
    intro j hj
    apply σ.injective
    simpa using hu (σ j) hj

/-- Whole-packet permutations preserve every old literal head whenever
all observers' actual receipts weakly increase. -/
theorem LocalEight.reindex
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t : Agent} {x : Good}
    (h8 : LocalEight v e f X r t x) (σ : Equiv.Perm Agent)
    (hmono : ∀ i, value v i (X i) ≤ value v i (X (σ i))) :
    LocalEight v e f (fun i => X (σ i)) (σ.symm r) (σ.symm t) x := by
  refine ⟨h8.inventory.reindex σ, by simpa using h8.bare, ?_, ?_, ?_, ?_⟩
  · exact fun h => h8.triple_ne (σ.symm.injective h)
  · intro i hir
    have hir' : σ i ≠ r := by
      intro h
      exact hir (by simpa using congrArg σ.symm h)
    have hit : σ i = t ↔ i = σ.symm t := by
      constructor
      · intro h
        simpa using congrArg σ.symm h
      · intro h
        simp [h]
    simpa [hit] using h8.sizes (σ i) hir'
  · exact fun i => (h8.floor i).trans (hmono i)
  · intro i j a ha
    exact (h8.efx i (σ j) a ha).trans (hmono i)

/-- Replace one whole packet by one of its actual marks and the free good.
All its other physical goods become free. -/
def takeMarkWithFree (X : Agent → Finset Good) (i : Agent) (a x : Good) :
    Agent → Finset Good := fun j => if j = i then {a, x} else X j

theorem PartialInventory.takeMarkWithFree
    {X : Agent → Finset Good} {x a : Good} {i : Agent}
    (hX : PartialInventory X {x}) (ha : a ∈ X i) :
    PartialInventory (Pro4AllShared.takeMarkWithFree X i a x) ((X i).erase a) := by
  classical
  have hxFree : ∀ j, x ∉ X j :=
    fun j => hX.free x (Finset.mem_singleton_self x) j
  have hax : a ≠ x := by intro h; subst a; exact hxFree i ha
  constructor
  · intro g hg j
    obtain ⟨hga, hgX⟩ := Finset.mem_erase.mp hg
    have hgx : g ≠ x := by intro h; subst g; exact hxFree i hgX
    by_cases hji : j = i
    · subst j
      simp [Pro4AllShared.takeMarkWithFree, hga, hgx]
    · intro hj
      have hgJ : g ∈ X j := by simpa [Pro4AllShared.takeMarkWithFree, hji] using hj
      exact hji (hX.owner_unique hgJ hgX)
  · intro g hg
    by_cases hgx : g = x
    · subst g
      refine ⟨i, by simp [Pro4AllShared.takeMarkWithFree], ?_⟩
      intro j hj
      by_contra hji
      exact hxFree j (by simpa [Pro4AllShared.takeMarkWithFree, hji] using hj)
    · have hmem : ∀ j, g ∈ Pro4AllShared.takeMarkWithFree X i a x j ↔ g ∈ X j := by
        intro j
        by_cases hji : j = i
        · subst j
          constructor
          · intro hj
            have hga : g = a := by simpa [Pro4AllShared.takeMarkWithFree, hgx] using hj
            simpa [hga] using ha
          · intro hj
            have hga : g = a := by
              by_contra hga
              exact hg (Finset.mem_erase.mpr ⟨hga, hj⟩)
            simp [Pro4AllShared.takeMarkWithFree, hga]
        · simp [Pro4AllShared.takeMarkWithFree, hji]
      obtain ⟨j, hj, hu⟩ := hX.owned g (by simpa using hgx)
      exact ⟨j, (hmem j).mpr hj, fun k hk => hu k ((hmem k).mp hk)⟩

/-- A monotone crop of a pure pair after a whole-packet permutation leaves
an eight-state. The old triple is retained as an actual packet. -/
theorem local_eight_pair_mark_move
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t s i : Agent} {x a : Good}
    (hn : Nonnegative v) (hf : IsLocalFloor v e f)
    (h8 : LocalEight v e f X r t x)
    (hsr : s ≠ r) (hst : s ≠ t) (ha : a ∈ X s)
    (σ : Equiv.Perm Agent) (hreturn : σ i = s)
    (hmono : ∀ j, value v j (X j) ≤
      value v j (takeMarkWithFree (fun k => X (σ k)) i a x j)) :
    ∃ y, LocalEight v e f
      (takeMarkWithFree (fun k => X (σ k)) i a x) (σ.symm r) (σ.symm t) y := by
  classical
  let R : Agent → Finset Good := fun j => X (σ j)
  let Y := takeMarkWithFree R i a x
  have hiR : a ∈ R i := by simpa [R, hreturn] using ha
  have hInv := (h8.inventory.reindex σ).takeMarkWithFree hiR
  have hcard : ((R i).erase a).card = 1 := by
    rw [Finset.card_erase_of_mem hiR]
    have hc : (R i).card = 2 := by
      simpa [R, hreturn, hst] using h8.sizes s hsr
    rw [hc]
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard
  have hYInv : PartialInventory Y {y} := by
    change PartialInventory Y ((R i).erase a) at hInv
    rw [hy] at hInv
    exact hInv
  have hir : i ≠ σ.symm r := by
    intro h
    exact hsr (by rw [← hreturn, h, Equiv.apply_symm_apply])
  have hit : i ≠ σ.symm t := by
    intro h
    exact hst (by rw [← hreturn, h, Equiv.apply_symm_apply])
  have hax : a ≠ x := by
    intro h
    subst a
    exact h8.inventory.free x (Finset.mem_singleton_self x) s ha
  have hbare : Y (σ.symm r) = {e} := by
    simpa [Y, takeMarkWithFree, Ne.symm hir, R] using h8.bare
  have htr : σ.symm t ≠ σ.symm r :=
    fun h => h8.triple_ne (σ.symm.injective h)
  have hsize : ∀ j, j ≠ σ.symm r →
      (Y j).card = if j = σ.symm t then 3 else 2 := by
    intro j hjr
    by_cases hji : j = i
    · subst j
      simp [Y, takeMarkWithFree, hax, hit]
    · have hjr' : σ j ≠ r := by
        intro h
        exact hjr (by simpa using congrArg σ.symm h)
      have hjt : σ j = t ↔ j = σ.symm t := by
        constructor
        · intro h
          simpa using congrArg σ.symm h
        · intro h
          simp [h]
      simpa [Y, takeMarkWithFree, hji, R, hjt] using h8.sizes (σ j) hjr'
  have hfloor : ∀ j, f j ≤ value v j (Y j) :=
    fun j => (h8.floor j).trans (hmono j)
  refine ⟨y, hYInv, hbare, htr, hsize, hfloor, ?_⟩
  intro j k b hb
  by_cases hki : k = i
  · subst k
    have hpure : e ∉ Y i := pure_of_bare_inventory hYInv hbare hir
    have hsmall : (Y i).card ≤ 2 := by simp [Y, takeMarkWithFree, hax]
    exact (pure_pair_head_le_local hn hf j (Y i) hpure hsmall b hb).trans (hfloor j)
  · have hk : Y k = X (σ k) := by simp [Y, takeMarkWithFree, hki, R]
    change b ∈ Y k at hb
    change value v j ((Y k).erase b) ≤ value v j (Y j)
    rw [hk] at hb ⊢
    exact (h8.efx j (σ k) b hb).trans (hmono j)

/-- Cropping the actual old triple to a marked mixed pair leaves exactly
two free labels and hence a literal seven-state. -/
theorem local_seven_triple_mark_move
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t i : Agent} {x a : Good}
    (hn : Nonnegative v) (hf : IsLocalFloor v e f)
    (h8 : LocalEight v e f X r t x) (ha : a ∈ X t)
    (σ : Equiv.Perm Agent) (hreturn : σ i = t)
    (hmono : ∀ j, value v j (X j) ≤
      value v j (takeMarkWithFree (fun k => X (σ k)) i a x j)) :
    LocalSeven v e f (takeMarkWithFree (fun k => X (σ k)) i a x)
      (σ.symm r) ((X t).erase a) := by
  classical
  let R : Agent → Finset Good := fun j => X (σ j)
  let Y := takeMarkWithFree R i a x
  have hiR : a ∈ R i := by simpa [R, hreturn] using ha
  have hInv : PartialInventory Y ((X t).erase a) := by
    simpa [Y, R, hreturn] using (h8.inventory.reindex σ).takeMarkWithFree hiR
  have hF : ((X t).erase a).card = 2 := by
    rw [Finset.card_erase_of_mem ha, h8.sizes t h8.triple_ne]
    simp
  have hir : i ≠ σ.symm r := by
    intro h
    exact h8.triple_ne (by rw [← hreturn, h, Equiv.apply_symm_apply])
  have hax : a ≠ x := by
    intro h
    subst a
    exact h8.inventory.free x (Finset.mem_singleton_self x) t ha
  have hbare : Y (σ.symm r) = {e} := by
    simpa [Y, takeMarkWithFree, Ne.symm hir, R] using h8.bare
  have hpairs : ∀ j, j ≠ σ.symm r → (Y j).card = 2 := by
    intro j hjr
    by_cases hji : j = i
    · subst j
      simp [Y, takeMarkWithFree, hax]
    · have hjr' : σ j ≠ r := by
        intro h
        exact hjr (by simpa using congrArg σ.symm h)
      have hjt : σ j ≠ t := by
        intro h
        exact hji (σ.injective (h.trans hreturn.symm))
      simpa [Y, takeMarkWithFree, hji, R, hjt] using h8.sizes (σ j) hjr'
  exact local_seven_of_pairs hn hf hInv hF hbare hpairs
    (fun j => (h8.floor j).trans (hmono j))

end Pro4AllShared
