import Pro22TwoClans.ScalarRestoration

/-!
# Exact-four-used scalar maxima and the fixed priority selector

The finite selector used in the pinned dominant-two-mark proof.  The
four-used restoration theorem is proved in `ScalarRestoration`, rather
than supplied as an unfinished existence parameter.  The priority order
is a physical permutation of the four rows; the caller can put genuine
low-price peaks first as required by the hard-root branch.

                                                            
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

theorem PartialCoreState.core_card
    {B : Finset Good} {X : Agent → Finset Good} (hX : PartialCoreState B X) :
    B.card = 4 := by
  classical
  choose b hb using fun i => (hX.cores i).exists
  have hinj : Function.Injective b := hX.cores_injective b (fun i => (hb i).2)
  have hcover := hX.cores_cover b (fun i => (hb i).1) (fun i => (hb i).2)
  have hB : B = (Finset.univ : Finset Agent).image b := by
    ext g
    constructor
    · intro hg
      obtain ⟨i,hi⟩ := hcover g hg
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ i,hi⟩
    · intro hg
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hg
      exact (hb i).1
  rw [hB,Finset.card_image_of_injective _ hinj]
  simp

/-- Physical low count in a partial one-core state.  There are exactly
four distinct retained cores, independent of any observer's prices. -/
theorem PartialCoreState.used_low_card
    {B : Finset Good} {X : Agent → Finset Good} (hX : PartialCoreState B X) :
    (((Finset.univ : Finset Agent).biUnion X) \ B).card = physicalLoad X - 4 := by
  have hsub : B ⊆ (Finset.univ : Finset Agent).biUnion X := by
    intro g hg
    obtain ⟨i,hi⟩ := hX.coreOwned g hg
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,hi⟩
  rw [Finset.card_sdiff_of_subset hsub,hX.union_card,hX.core_card]

theorem CoreBoundedMaximum.exact_four
    {w : Valuation} {B : Finset Good} {lower : Agent → ℝ}
    {X : Agent → Finset Good}
    (hm : CoreBoundedMaximum w B lower 8 X) (hn : Nonnegative w)
    (hpremium : ∀ i c, c ∈ B → ∀ q, q ∉ B → w i q ≤ w i c) :
    physicalLoad X = 8 := by
  have hle := hm.eligible.2.2.1
  by_contra hne
  have hseven : physicalLoad X ≤ 7 := by omega
  obtain ⟨Y,hY,hE,hload,hgains⟩ := restore_four_from_at_most_three_lows
    w hn B hpremium X hm.eligible.1 hm.eligible.2.1 hseven
  exact hm.no_more_labels hY hE (by omega) hgains (by omega)

theorem bare_core_seed
    (w : Valuation) (hn : Nonnegative w) (B : Finset Good)
    (b : Agent → Good) (hb : ∀ i, b i ∈ B) (hinj : Function.Injective b)
    (hcover : ∀ g ∈ B, ∃ i, b i = g) :
    PartialCoreState B (fun i => {b i}) ∧
      LiteralEFX w (fun i => {b i}) ∧ physicalLoad (fun i => {b i}) = 4 := by
  have hstate : PartialCoreState B (fun i => insert (b i) ∅) :=
    assemble_partial_core_state B b (fun _ => ∅) hb hinj hcover
      (by simp) (by simp)
  refine ⟨by simpa using hstate,?_,by simp [physicalLoad]⟩
  intro i j g hg
  have hg' : g = b j := by simpa using hg
  subst g
  simpa [value] using hn i (b i)

/-- Existence of the exact-four-used state from four bare physical cores. -/
theorem exists_exact_four_scalar_state
    (w : Valuation) (hn : Nonnegative w) (B : Finset Good)
    (hpremium : ∀ i c, c ∈ B → ∀ q, q ∉ B → w i q ≤ w i c)
    (b : Agent → Good) (hb : ∀ i, b i ∈ B) (hinj : Function.Injective b)
    (hcover : ∀ g ∈ B, ∃ i, b i = g) :
    ∃ X, PartialCoreState B X ∧ LiteralEFX w X ∧ physicalLoad X = 8 := by
  obtain ⟨hstate,he,hload⟩ := bare_core_seed w hn B b hb hinj hcover
  obtain ⟨X,hX,hE,hsize,_⟩ := restore_four_from_at_most_three_lows
    w hn B hpremium (fun i => {b i}) hstate he (by omega)
  exact ⟨X,hX,hE,hsize⟩

/-- A fixed physical row priority.  If all earlier rows retain their
receipts, the next row cannot strictly gain at another exact-four-used
state.  This form also excludes changes improving an earlier row. -/
structure ScalarLexMaximum (w : Valuation) (B : Finset Good)
    (priority : Equiv.Perm Agent) (X : Agent → Finset Good) : Prop where
  state : PartialCoreState B X
  efx : LiteralEFX w X
  load : physicalLoad X = 8
  prefixBudget : ∀ Y, PartialCoreState B Y → LiteralEFX w Y → physicalLoad Y = 8 →
    ∀ k : Agent,
      (∀ l : Agent, l < k →
        value w (priority l) (X (priority l)) ≤ value w (priority l) (Y (priority l))) →
      value w (priority k) (Y (priority k)) ≤ value w (priority k) (X (priority k))

/-- Finite lexicographic selection, performed in the fixed physical order
0,1,2,3 after applying `priority`. -/
theorem exists_scalar_lex_maximum
    (w : Valuation) (B : Finset Good) (priority : Equiv.Perm Agent)
    (seed : ∃ X, PartialCoreState B X ∧ LiteralEFX w X ∧ physicalLoad X = 8) :
    ∃ X, ScalarLexMaximum w B priority X := by
  classical
  letI : Fintype (Agent → Finset Good) := Fintype.ofFinite _
  let E := (Finset.univ : Finset (Agent → Finset Good)).filter
    (fun X => PartialCoreState B X ∧ LiteralEFX w X ∧ physicalLoad X = 8)
  have hE (X : Agent → Finset Good) : X ∈ E ↔
      PartialCoreState B X ∧ LiteralEFX w X ∧ physicalLoad X = 8 := by simp [E]
  have hnonempty : E.Nonempty := by
    obtain ⟨X,hX⟩ := seed
    exact ⟨X,(hE X).mpr hX⟩
  let receipt (k : Agent) (X : Agent → Finset Good) :=
    value w (priority k) (X (priority k))
  obtain ⟨X0,hX0,hmax0⟩ := Finset.exists_max_image E (receipt 0) hnonempty
  let E0 := E.filter (fun X => receipt 0 X = receipt 0 X0)
  have hE0 : E0.Nonempty := ⟨X0,by simp [E0,hX0]⟩
  obtain ⟨X1,hX1,hmax1⟩ := Finset.exists_max_image E0 (receipt 1) hE0
  let E1 := E0.filter (fun X => receipt 1 X = receipt 1 X1)
  have hE1 : E1.Nonempty := ⟨X1,by simp [E1,hX1]⟩
  obtain ⟨X2,hX2,hmax2⟩ := Finset.exists_max_image E1 (receipt 2) hE1
  let E2 := E1.filter (fun X => receipt 2 X = receipt 2 X2)
  have hE2 : E2.Nonempty := ⟨X2,by simp [E2,hX2]⟩
  obtain ⟨X,hX,hmax3⟩ := Finset.exists_max_image E2 (receipt 3) hE2
  have hx2 : X ∈ E1 ∧ receipt 2 X = receipt 2 X2 := Finset.mem_filter.mp hX
  have hx1 : X ∈ E0 ∧ receipt 1 X = receipt 1 X1 := Finset.mem_filter.mp hx2.1
  have hx0 : X ∈ E ∧ receipt 0 X = receipt 0 X0 := Finset.mem_filter.mp hx1.1
  obtain ⟨hstate,hefx,hload⟩ := (hE X).mp hx0.1
  refine ⟨X,hstate,hefx,hload,?_⟩
  intro Y hY heY hsize k hprefix
  have hyE : Y ∈ E := (hE Y).mpr ⟨hY,heY,hsize⟩
  have at0 : receipt 0 Y ≤ receipt 0 X := by
    rw [hx0.2]
    exact hmax0 Y hyE
  have at1 (hg : receipt 0 X ≤ receipt 0 Y) : receipt 1 Y ≤ receipt 1 X := by
    have hy0 : Y ∈ E0 := Finset.mem_filter.mpr
      ⟨hyE,(le_antisymm at0 hg).trans hx0.2⟩
    rw [hx1.2]
    exact hmax1 Y hy0
  have at2 (hg0 : receipt 0 X ≤ receipt 0 Y) (hg1 : receipt 1 X ≤ receipt 1 Y) :
      receipt 2 Y ≤ receipt 2 X := by
    have hy0 : Y ∈ E0 := Finset.mem_filter.mpr
      ⟨hyE,(le_antisymm at0 hg0).trans hx0.2⟩
    have hy1 : Y ∈ E1 := Finset.mem_filter.mpr
      ⟨hy0,(le_antisymm (at1 hg0) hg1).trans hx1.2⟩
    rw [hx2.2]
    exact hmax2 Y hy1
  have at3 (hg0 : receipt 0 X ≤ receipt 0 Y) (hg1 : receipt 1 X ≤ receipt 1 Y)
      (hg2 : receipt 2 X ≤ receipt 2 Y) : receipt 3 Y ≤ receipt 3 X := by
    have hy0 : Y ∈ E0 := Finset.mem_filter.mpr
      ⟨hyE,(le_antisymm at0 hg0).trans hx0.2⟩
    have hy1 : Y ∈ E1 := Finset.mem_filter.mpr
      ⟨hy0,(le_antisymm (at1 hg0) hg1).trans hx1.2⟩
    have hy2 : Y ∈ E2 := Finset.mem_filter.mpr
      ⟨hy1,(le_antisymm (at2 hg0 hg1) hg2).trans hx2.2⟩
    exact hmax3 Y hy2
  fin_cases k
  · exact at0
  · exact at1 (hprefix 0 (by decide))
  · exact at2 (hprefix 0 (by decide)) (hprefix 1 (by decide))
  · exact at3 (hprefix 0 (by decide)) (hprefix 1 (by decide)) (hprefix 2 (by decide))

theorem ScalarLexMaximum.partial_prefix
    {w : Valuation} {B : Finset Good} {priority : Equiv.Perm Agent}
    {X : Agent → Finset Good} (hm : ScalarLexMaximum w B priority X)
    (hn : Nonnegative w)
    (hpremium : ∀ i c, c ∈ B → ∀ q, q ∉ B → w i q ≤ w i c)
    (Y : Agent → Finset Good) (hY : PartialCoreState B Y) (hE : LiteralEFX w Y)
    (hload : physicalLoad Y ≤ 8) (k : Agent)
    (hprefix : ∀ l : Agent, l < k →
      value w (priority l) (X (priority l)) ≤ value w (priority l) (Y (priority l))) :
    value w (priority k) (Y (priority k)) ≤ value w (priority k) (X (priority k)) := by
  by_cases h8 : physicalLoad Y = 8
  · exact hm.prefixBudget Y hY hE h8 k hprefix
  have h7 : physicalLoad Y ≤ 7 := by omega
  obtain ⟨Z,hZ,heZ,hsize,hgains⟩ :=
    restore_four_from_at_most_three_lows w hn B hpremium Y hY hE h7
  exact (hgains (priority k)).trans
    (hm.prefixBudget Z hZ heZ hsize k (fun l hl => (hprefix l hl).trans (hgains (priority l))))

/-- The exact-four-used priority maximum is also the receipt-and-width
maximum above its own receipt vector.  All earlier reset/path lemmas are
therefore available at this same physical state. -/
theorem ScalarLexMaximum.toCoreBoundedMaximum
    {w : Valuation} {B : Finset Good} {priority : Equiv.Perm Agent}
    {X : Agent → Finset Good} (hm : ScalarLexMaximum w B priority X)
    (hn : Nonnegative w)
    (hpremium : ∀ i c, c ∈ B → ∀ q, q ∉ B → w i q ≤ w i c) :
    CoreBoundedMaximum w B (fun i => value w i (X i)) 8 X := by
  refine ⟨⟨hm.state,hm.efx,hm.load.le,fun _ => le_rfl⟩,?_,?_⟩
  · intro Y hY
    have hle (i : Agent) : value w i (Y i) ≤ value w i (X i) := by
      have hh := hm.partial_prefix hn hpremium Y hY.1 hY.2.1 hY.2.2.1
        (priority.symm i) (fun l _ => hY.2.2.2 (priority l))
      simpa using hh
    unfold totalReceipt
    exact Finset.sum_le_sum (fun i _ => hle i)
  · intro Y hY _
    rw [hm.load]
    exact hY.2.2.1

/-- A physical partial repair with a strict gain at the first changed
priority row contradicts the selector, even if it released an old low. -/
theorem ScalarLexMaximum.no_partial_prefix_gain
    {w : Valuation} {B : Finset Good} {priority : Equiv.Perm Agent}
    {X : Agent → Finset Good} (hm : ScalarLexMaximum w B priority X)
    (hn : Nonnegative w)
    (hpremium : ∀ i c, c ∈ B → ∀ q, q ∉ B → w i q ≤ w i c)
    (Y : Agent → Finset Good) (hY : PartialCoreState B Y) (hE : LiteralEFX w Y)
    (hload : physicalLoad Y ≤ 8) (k : Agent)
    (hprefix : ∀ l : Agent, l < k →
      value w (priority l) (X (priority l)) ≤ value w (priority l) (Y (priority l)))
    (hstrict : value w (priority k) (X (priority k)) <
      value w (priority k) (Y (priority k))) : False :=
  (not_lt_of_ge (hm.partial_prefix hn hpremium Y hY hE hload k hprefix)) hstrict

/-- A strict quote for a singly padded physical core cannot occur in
that core owner's old whole-envy reachable set.  The same-mark quote
replaces one actual low and preserves every old literal head budget. -/
theorem CoreBoundedMaximum.no_reachable_single_quote
    {w : Valuation} {B : Finset Good} {lower : Agent → ℝ}
    {bound : ℕ} {X : Agent → Finset Good}
    (hm : CoreBoundedMaximum w B lower bound X)
    (hpremium : ∀ i c, c ∈ B → ∀ q, q ∉ B → w i q ≤ w i c)
    (r i : Agent) (c p q : Good) (hcB : c ∈ B) (hpB : p ∉ B)
    (hpacket : X r = {c,p}) (hq : ∀ j, q ∉ X j)
    (hdesire : value w i (X i) < value w i ({c,q} : Finset Good)) :
    ¬ Relation.ReflTransGen (StrictWholeEnvy w X) r i := by
  have hqB := hm.eligible.1.free_not_core hq
  have hcp : c ≠ p := fun he => hpB (he ▸ hcB)
  have hcq : c ≠ q := fun he => hqB (he ▸ hcB)
  have hheads : OldPaidHeads w X (insert c (insert q ∅)) := by
    simpa using scalar_pair_quote_heads w X hm.eligible.2.1 r c p q hcp hcq hpacket
      (fun j => hpremium j c hcB q hqB)
  intro hreach
  exact hm.no_reachable_reset r i c q {p} ∅ hpacket
    (by simpa using hcp) hcq.symm hcB hq hqB (by simp) (by simp)
    (by simpa using hdesire) hheads hreach

end Pro22TwoClans
