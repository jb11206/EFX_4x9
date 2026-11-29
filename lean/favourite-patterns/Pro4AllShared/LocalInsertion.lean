import EFXFourThird.PairCompletion

/-!
# All-shared local insertion: physical inventory and the direct source exits

Source: all-shared-proof/local-entry.md and its numbered chapters at
21ec19824fc1bc2f7b8c2d1597c4aaee30ecfc24.

STATUS: UNCHECKED SOURCE. The direct insertion and bare-favourite-source
arguments below have proof terms. The full seven-to-eight revival and the
remaining eight-state recuts are separately named propositions, passed as
explicit theorem parameters. No completion of those obligations is claimed.
-/

namespace Pro4AllShared

open EFXFourThird EFXThirdMethod.Foundation

/-- The exact attained greatest non-e price, without a tie perturbation. -/
def IsLocalFloor (v : Valuation) (e : Good) (f : Agent → ℝ) : Prop :=
  ∀ i, (∃ p : Good, p ≠ e ∧ v i p = f i) ∧
    (∀ g : Good, g ≠ e → v i g ≤ f i)

theorem IsLocalFloor.nonnegative
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    (hf : IsLocalFloor v e f) (hn : Nonnegative v) (i : Agent) :
    0 ≤ f i := by
  obtain ⟨p, _, hp⟩ := (hf i).1
  rw [← hp]
  exact hn i p

theorem IsLocalFloor.le_favorite
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    (hf : IsLocalFloor v e f) (he : ∀ i, Favorite v i e) (i : Agent) :
    f i ≤ v i e := by
  obtain ⟨p, _, hp⟩ := (hf i).1
  rw [← hp]
  exact he i p

/-- The free set is exact: its members are unassigned, and every other
physical label has exactly one owner. -/
structure PartialInventory (X : Agent → Finset Good) (F : Finset Good) : Prop where
  free : ∀ g, g ∈ F → ∀ i, g ∉ X i
  owned : ∀ g, g ∉ F → ∃! i, g ∈ X i

theorem PartialInventory.not_free_of_mem
    {X : Agent → Finset Good} {F : Finset Good}
    (hX : PartialInventory X F) {i : Agent} {g : Good} (hg : g ∈ X i) :
    g ∉ F := by
  intro h
  exact hX.free g h i hg

theorem PartialInventory.owner_unique
    {X : Agent → Finset Good} {F : Finset Good}
    (hX : PartialInventory X F) {i j : Agent} {g : Good}
    (hi : g ∈ X i) (hj : g ∈ X j) : i = j :=
  (hX.owned g (hX.not_free_of_mem hi)).unique hi hj

theorem PartialInventory.complete
    {X : Agent → Finset Good} (hX : PartialInventory X ∅) : Complete X := by
  intro g
  exact hX.owned g (by simp)

/-- Appending a free physical label removes exactly that label from the
unassigned set and preserves unique ownership. -/
theorem PartialInventory.append
    {X : Agent → Finset Good} {F : Finset Good}
    (hX : PartialInventory X F) (r : Agent) {x : Good} (hx : x ∈ F) :
    PartialInventory (appendFree X r x) (F.erase x) := by
  constructor
  · intro g hg i
    have hgne : g ≠ x := (Finset.mem_erase.mp hg).1
    have hgF : g ∈ F := (Finset.mem_erase.mp hg).2
    by_cases hir : i = r
    · subst i
      simpa [appendFree, hgne] using hX.free g hgF r
    · simpa [appendFree, hir] using hX.free g hgF i
  · intro g hg
    by_cases hgx : g = x
    · subst g
      refine ⟨r, by simp [appendFree], ?_⟩
      intro j hj
      by_contra hjr
      exact hX.free x hx j (by simpa [appendFree, hjr] using hj)
    · have hgF : g ∉ F := by
        intro h
        exact hg (Finset.mem_erase.mpr ⟨hgx, h⟩)
      have hmem : ∀ j, g ∈ appendFree X r x j ↔ g ∈ X j := by
        intro j
        by_cases hjr : j = r
        · subst j
          simp [appendFree, hgx]
        · simp [appendFree, hjr]
      obtain ⟨i, hi, hu⟩ := hX.owned g hgF
      exact ⟨i, (hmem i).mpr hi, fun j hj => hu j ((hmem j).mp hj)⟩

theorem partial_append_complete
    {X : Agent → Finset Good} {x : Good}
    (hX : PartialInventory X {x}) (r : Agent) :
    Complete (appendFree X r x) := by
  have h := hX.append r (Finset.mem_singleton_self x)
  have h' : PartialInventory (appendFree X r x) ∅ := by simpa using h
  exact h'.complete

theorem append_receipt_mono
    {v : Valuation} {X : Agent → Finset Good} {r : Agent} {x : Good}
    (hn : Nonnegative v) (hx : x ∉ X r) (i : Agent) :
    value v i (X i) ≤ value v i (appendFree X r x i) := by
  by_cases hir : i = r
  · subst i
    simp only [appendFree, ite_true]
    rw [value_insert v r x (X r) hx]
    linarith [hn r x]
  · simp [appendFree, hir]

/-- Exact literal safe insertion. The only new bills are the actual
deletions from the recipient's enlarged bundle. The recipient's self-tests
are covered by nonnegativity, also for deletion of a zero-priced good. -/
theorem append_literalEFX_of_head_bills
    {v : Valuation} {X : Agent → Finset Good} {r : Agent} {x : Good}
    (hn : Nonnegative v) (hE : LiteralEFX v X) (hx : x ∉ X r)
    (hBills : ∀ i, i ≠ r → ∀ a, a ∈ insert x (X r) →
      value v i ((insert x (X r)).erase a) ≤ value v i (X i)) :
    LiteralEFX v (appendFree X r x) := by
  intro i j a ha
  have hmono := append_receipt_mono hn hx i
  by_cases hjr : j = r
  · subst j
    by_cases hir : i = r
    · subst i
      exact value_erase_le v hn r (appendFree X r x r) a ha
    · have ha' : a ∈ insert x (X r) := by simpa [appendFree] using ha
      have hpay := hBills i hir a ha'
      simpa [appendFree] using hpay.trans hmono
  · have hsame : appendFree X r x j = X j := by simp [appendFree, hjr]
    rw [hsame] at ha ⊢
    exact (hE i j a ha).trans hmono

/-- At a strict-envy source, deletion of the new good is already paid by
the old whole-source inequality. Only the physical old-good deletions
need separate mixed-head bills. -/
theorem source_append_literalEFX
    {v : Valuation} {X : Agent → Finset Good} {r : Agent} {x : Good}
    (hn : Nonnegative v) (hE : LiteralEFX v X) (hx : x ∉ X r)
    (hs : SeedSource v X r)
    (hMixed : ∀ i, i ≠ r → ∀ a, a ∈ X r →
      value v i (insert x ((X r).erase a)) ≤ value v i (X i)) :
    LiteralEFX v (appendFree X r x) := by
  apply append_literalEFX_of_head_bills hn hE hx
  intro i hir a ha
  by_cases hax : a = x
  · subst a
    simpa [Finset.erase_insert hx] using
      (le_of_not_gt (hs i) : value v i (X r) ≤ value v i (X i))
  · have haX : a ∈ X r := (Finset.mem_insert.mp ha).resolve_left hax
    rw [Finset.erase_insert_of_ne (Ne.symm hax)]
    exact hMixed i hir a haX

/-- A bare common-favourite source accepts any actual free good. This is
the direct eight-state source exit in the hand proof. -/
theorem bare_source_append_literalEFX
    {v : Valuation} {X : Agent → Finset Good} {r : Agent} {x e : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e)
    (hE : LiteralEFX v X) (hx : x ∉ X r)
    (hbare : X r = {e}) (hs : SeedSource v X r) :
    LiteralEFX v (appendFree X r x) := by
  apply source_append_literalEFX hn hE hx hs
  intro i _ a ha
  have hae : a = e := by simpa [hbare] using ha
  subst a
  have hpay : v i e ≤ value v i (X i) := by
    simpa [hbare, value] using
      (le_of_not_gt (hs i) : value v i (X r) ≤ value v i (X i))
  simpa [hbare, value] using (he i x).trans hpay

/-- Every physical deletion from a pure pair is an atom, including when
the deleted physical atom has observer price zero. -/
theorem pure_pair_head_le_local
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    (hn : Nonnegative v) (hf : IsLocalFloor v e f)
    (i : Agent) (S : Finset Good) (heS : e ∉ S) (hS : S.card ≤ 2)
    (a : Good) (ha : a ∈ S) :
    value v i (S.erase a) ≤ f i := by
  have hcard := Finset.card_erase_of_mem ha
  have hsmall : (S.erase a).card ≤ 1 := by omega
  have hreal : ((S.erase a).card : ℝ) ≤ 1 := by exact_mod_cast hsmall
  calc
    value v i (S.erase a) ≤ ∑ _b ∈ S.erase a, f i := by
      apply Finset.sum_le_sum
      intro b hb
      apply (hf i).2 b
      intro hbe
      subst b
      exact heS (Finset.mem_of_mem_erase hb)
    _ = ((S.erase a).card : ℝ) * f i := by simp [nsmul_eq_mul]
    _ ≤ f i := by
      simpa using mul_le_mul_of_nonneg_right hreal (hf.nonnegative hn i)

/-- The exact seven-assigned local entrance. -/
structure LocalSeven (v : Valuation) (e : Good) (f : Agent → ℝ)
    (X : Agent → Finset Good) (r : Agent) (F : Finset Good) : Prop where
  inventory : PartialInventory X F
  free_card : F.card = 2
  bare : X r = {e}
  pairs : ∀ i, i ≠ r → (X i).card = 2
  floor : ∀ i, f i ≤ value v i (X i)
  efx : LiteralEFX v X

/-- The exact eight-assigned local entrance, with an actual distinguished
triple holder and exactly one actual free label. -/
structure LocalEight (v : Valuation) (e : Good) (f : Agent → ℝ)
    (X : Agent → Finset Good) (r t : Agent) (x : Good) : Prop where
  inventory : PartialInventory X {x}
  bare : X r = {e}
  triple_ne : t ≠ r
  sizes : ∀ i, i ≠ r → (X i).card = if i = t then 3 else 2
  floor : ∀ i, f i ≤ value v i (X i)
  efx : LiteralEFX v X

def LocalEntry (v : Valuation) (e : Good) (f : Agent → ℝ) : Prop :=
  (∃ X r F, LocalSeven v e f X r F) ∨
    (∃ X r t x, LocalEight v e f X r t x)

/-- Physical purity follows from unique ownership of the bare favourite. -/
theorem pure_of_bare_inventory
    {X : Agent → Finset Good} {F : Finset Good} {r i : Agent} {e : Good}
    (hX : PartialInventory X F) (hbare : X r = {e}) (hir : i ≠ r) :
    e ∉ X i := by
  intro hi
  have hr : e ∈ X r := by simp [hbare]
  exact hir (hX.owner_unique hi hr)

/-- Constructor for a seven-state: the local floor automatically pays
every pure-pair head, so only inventory, sizes and full receipts are needed. -/
theorem local_seven_of_pairs
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r : Agent} {F : Finset Good}
    (hn : Nonnegative v) (hf : IsLocalFloor v e f)
    (hX : PartialInventory X F) (hF : F.card = 2)
    (hbare : X r = {e}) (hsizes : ∀ i, i ≠ r → (X i).card = 2)
    (hfloor : ∀ i, f i ≤ value v i (X i)) :
    LocalSeven v e f X r F := by
  refine ⟨hX, hF, hbare, hsizes, hfloor, ?_⟩
  intro i j a ha
  by_cases hjr : j = r
  · subst j
    have hae : a = e := by simpa [hbare] using ha
    subst a
    simpa [hbare, value] using value_nonnegative v hn i (X i)
  · exact (pure_pair_head_le_local hn hf i (X j)
      (pure_of_bare_inventory hX hbare hjr) (by rw [hsizes j hjr]) a ha).trans
      (hfloor i)

/-- Constructor for an eight-state: supply all literal triple-head bills.
The pair and singleton cases are then automatic. -/
theorem local_eight_of_head_bills
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t : Agent} {x : Good}
    (hn : Nonnegative v) (hf : IsLocalFloor v e f)
    (hX : PartialInventory X {x}) (hbare : X r = {e}) (htr : t ≠ r)
    (hsizes : ∀ i, i ≠ r → (X i).card = if i = t then 3 else 2)
    (hfloor : ∀ i, f i ≤ value v i (X i))
    (hheads : ∀ i a, a ∈ X t → value v i ((X t).erase a) ≤ f i) :
    LocalEight v e f X r t x := by
  refine ⟨hX, hbare, htr, hsizes, hfloor, ?_⟩
  intro i j a ha
  by_cases hjr : j = r
  · subst j
    have hae : a = e := by simpa [hbare] using ha
    subst a
    simpa [hbare, value] using value_nonnegative v hn i (X i)
  · by_cases hjt : j = t
    · subst j
      exact (hheads i a ha).trans (hfloor i)
    · have hc : (X j).card ≤ 2 := by simp [hsizes j hjr, hjt]
      exact (pure_pair_head_le_local hn hf i (X j)
        (pure_of_bare_inventory hX hbare hjr) hc a ha).trans (hfloor i)

/-- The seven-state bare-source exit uses only the checkpoint's same-route
four-paid-pair completion. It makes no claim to preserve all old receipts. -/
theorem local_seven_bare_source_complete
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r : Agent} {F : Finset Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e)
    (h7 : LocalSeven v e f X r F) (hs : SeedSource v X r) :
    HasCompleteEFX v := by
  classical
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < F.card by rw [h7.free_card]; omega)
  have hrest : (F.erase x).card = 1 := by
    rw [Finset.card_erase_of_mem hx, h7.free_card]
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hrest
  have hInv := h7.inventory.append r hx
  have hInv' : PartialInventory (appendFree X r x) {y} := by
    simpa [hy] using hInv
  have hxFree : x ∉ X r := h7.inventory.free x hx r
  have hxne : x ≠ e := by
    intro h
    subst x
    exact hxFree (by simp [h7.bare])
  have hseed : PairSeed v (fun _ => e) (appendFree X r x) y := by
    constructor
    · intro i
      by_cases hir : i = r
      · subst i
        simp [appendFree, h7.bare, hxne]
      · simpa [appendFree, hir] using h7.pairs i hir
    · intro i
      exact hInv'.free y (Finset.mem_singleton_self y) i
    · intro a hay
      exact hInv'.owned a (by simpa using hay)
    · intro i
      have hpaid : v i e ≤ value v i (X i) := by
        simpa [h7.bare, value] using
          (le_of_not_gt (hs i) : value v i (X r) ≤ value v i (X i))
      exact hpaid.trans (append_receipt_mono hn hxFree i)
  exact complete_four_paid_pairs hn he hseed

/-- The eight-state bare-source exit is a literal complete assignment. -/
theorem local_eight_bare_source_complete
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t : Agent} {x : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e)
    (h8 : LocalEight v e f X r t x) (hs : SeedSource v X r) :
    HasCompleteEFX v := by
  refine ⟨appendFree X r x, partial_append_complete h8.inventory r, ?_⟩
  exact bare_source_append_literalEFX hn he h8.efx
    (h8.inventory.free x (Finset.mem_singleton_self x) r) h8.bare hs

/-- The exact complete local-entry contract from local-entry.md.
This is a proposition to be supplied, not an axiom or proved endpoint. -/
def LocalCompletion : Prop :=
  ∀ {v : Valuation} {e : Good} {f : Agent → ℝ},
    Nonnegative v → (∀ i, Favorite v i e) → IsLocalFloor v e f →
    LocalEntry v e f → HasCompleteEFX v

/-- Unfinished same-route obligation: Chapter 1's seven-to-eight revival.
The returned eight-state weakly preserves every original whole receipt. -/
def SevenAugmentation : Prop :=
  ∀ {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r : Agent} {F : Finset Good},
    Nonnegative v → (∀ i, Favorite v i e) → IsLocalFloor v e f →
    LocalSeven v e f X r F →
    HasCompleteEFX v ∨ ∃ Y s t x, LocalEight v e f Y s t x ∧
      ∀ i, value v i (X i) ≤ value v i (Y i)

/-- Unfinished same-route obligation: the max-eight graph and recut
chapters when the bare favourite is not a strict-envy source. -/
def HardEightCompletion : Prop :=
  ∀ {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t : Agent} {x : Good},
    Nonnegative v → (∀ i, Favorite v i e) → IsLocalFloor v e f →
    LocalEight v e f X r t x → ¬ SeedSource v X r → HasCompleteEFX v

/-- Conditional composition of the exact two unfinished local obligations
with the proved direct source exits. -/
theorem local_completion_of_augmentation_and_hard_eight
    (augment : SevenAugmentation) (hard : HardEightCompletion) :
    LocalCompletion := by
  intro v e f hn he hf hentry
  have finish8 : ∀ {Y : Agent → Finset Good} {s t : Agent} {x : Good},
      LocalEight v e f Y s t x → HasCompleteEFX v := by
    intro Y s t x h8
    by_cases hs : SeedSource v Y s
    · exact local_eight_bare_source_complete hn he h8 hs
    · exact hard hn he hf h8 hs
  rcases hentry with ⟨X, r, F, h7⟩ | ⟨X, r, t, x, h8⟩
  · by_cases hs : SeedSource v X r
    · exact local_seven_bare_source_complete hn he h7 hs
    · rcases augment hn he hf h7 with hfull | ⟨Y, s, t, x, h8, _⟩
      · exact hfull
      · exact finish8 h8
  · exact finish8 h8


/-- The triple owner's own deletion bills are paid by its full receipt;
only the other observers need floor bounds on its actual physical heads. -/
theorem local_eight_of_external_head_bills
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t : Agent} {x : Good}
    (hn : Nonnegative v) (hf : IsLocalFloor v e f)
    (hX : PartialInventory X {x}) (hbare : X r = {e}) (htr : t ≠ r)
    (hsizes : ∀ i, i ≠ r → (X i).card = if i = t then 3 else 2)
    (hfloor : ∀ i, f i ≤ value v i (X i))
    (hheads : ∀ i, i ≠ t → ∀ a, a ∈ X t →
      value v i ((X t).erase a) ≤ f i) :
    LocalEight v e f X r t x := by
  refine ⟨hX, hbare, htr, hsizes, hfloor, ?_⟩
  intro i j a ha
  by_cases hij : i = j
  · subst j
    exact value_erase_le v hn i (X i) a ha
  by_cases hjr : j = r
  · subst j
    have hae : a = e := by simpa [hbare] using ha
    subst a
    simpa [hbare, value] using value_nonnegative v hn i (X i)
  · by_cases hjt : j = t
    · subst j
      exact (hheads i hij a ha).trans (hfloor i)
    · have hc : (X j).card ≤ 2 := by simp [hsizes j hjr, hjt]
      exact (pure_pair_head_le_local hn hf i (X j)
        (pure_of_bare_inventory hX hbare hjr) hc a ha).trans (hfloor i)

end Pro4AllShared
