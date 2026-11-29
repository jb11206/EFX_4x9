import Pro22TwoClans.SingletonSourcesComplete
import Pro22TwoClans.ScalarSingles

/-!
# Finite row and occupancy normalization

These are physical cardinality statements on four rows.  The source
predicate is carried through actual row permutations.  No valuation,
head price, or existence theorem is supplied as a classification oracle.

                                         
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

theorem exists_row_perm_two (i j r s : Agent) (hij : i ≠ j) (hrs : r ≠ s) :
    ∃ e : Equiv.Perm Agent, e i = r ∧ e j = s := by
  classical
  let f : Equiv.Perm Agent := Equiv.swap i r
  have hfi : f i = r := by simp [f]
  have hinv : i ≠ f.symm s := by
    intro he
    have hh : r = s := by simpa only [hfi,Equiv.apply_symm_apply] using congrArg f he
    exact hrs hh
  let e := (Equiv.swap j (f.symm s)).trans f
  refine ⟨e,?_,?_⟩
  · simp only [e,Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne hij hinv,hfi]
  · simp [e,Equiv.trans_apply,Equiv.swap_apply_def]

theorem four_counts_all_two
    (c : Agent → ℕ) (hlow : ∀ i, 2 ≤ c i) (hsum : (∑ i : Agent, c i) = 8) :
    ∀ i, c i = 2 := by
  have hs : c 0 + c 1 + c 2 + c 3 = 8 := by simpa [Fin.sum_univ_four,add_assoc] using hsum
  have h0 := hlow 0
  have h1 := hlow 1
  have h2 := hlow 2
  have h3 := hlow 3
  intro i
  fin_cases i
  · change c 0=2; omega
  · change c 1=2; omega
  · change c 2=2; omega
  · change c 3=2; omega

theorem exists_bare_count
    (c : Agent → ℕ) (hpos : ∀ i, 0 < c i) (hsum : (∑ i : Agent, c i) = 8)
    (hnot : ¬ ∀ i, c i = 2) : ∃ i, c i = 1 := by
  by_contra! hn
  apply hnot
  apply four_counts_all_two c _ hsum
  intro i
  have hp := hpos i
  have hne := hn i
  omega

def TwoSourceCardShape (c : Agent → ℕ) : Prop :=
  c 3 = 1 ∧
    ((c 0 = 4 ∧ c 1 = 2 ∧ c 2 = 1) ∨
     (c 0 = 3 ∧ c 1 = 3 ∧ c 2 = 1) ∨
     (c 0 = 3 ∧ c 1 = 2 ∧ c 2 = 2) ∨
     (c 0 = 2 ∧ c 1 = 2 ∧ c 2 = 3))

/-- Every non-pair exact-eight state with two nonbare sources has one
of the four displayed normalized physical shapes. -/
theorem two_source_card_normalization
    (c : Agent → ℕ) (P : Agent → Prop) [DecidablePred P]
    (hpos : ∀ i, 0 < c i) (hsum : (∑ i : Agent, c i) = 8)
    (hoccupied : ∀ i, P i → 2 ≤ c i)
    (hcard : ((Finset.univ : Finset Agent).filter P).card = 2)
    (hnot : ¬ ∀ i, c i = 2) :
    ∃ e : Equiv.Perm Agent,
      (∀ i, P (e i) ↔ i = 0 ∨ i = 1) ∧ TwoSourceCardShape (fun i => c (e i)) := by
  classical
  let S := (Finset.univ : Finset Agent).filter P
  have hScard : S.card = 2 := hcard
  obtain ⟨r,s,hrs,hS⟩ := Finset.card_eq_two.mp hScard
  have hp (i : Agent) : P i ↔ i = r ∨ i = s := by
    have hm : i ∈ S ↔ i = r ∨ i = s := by simp [hS]
    simpa [S] using hm
  obtain ⟨e0,he00,he01⟩ := exists_row_perm_two 0 1 r s (by decide) hrs
  have src0 (i : Agent) : P (e0 i) ↔ i = 0 ∨ i = 1 := by
    rw [hp]
    constructor
    · intro hi
      rcases hi with hi | hi
      · exact Or.inl (e0.injective (hi.trans he00.symm))
      · exact Or.inr (e0.injective (hi.trans he01.symm))
    · intro hi
      rcases hi with rfl | rfl
      · exact Or.inl he00
      · exact Or.inr he01
  have sum0 : (∑ i : Agent, c (e0 i)) = 8 := (Equiv.sum_comp e0 c).trans hsum
  have outside_bare : c (e0 3) = 1 ∨ c (e0 2) = 1 := by
    by_contra! hh
    have htwo : ∀ i, 2 ≤ c (e0 i) := by
      intro i
      fin_cases i
      · exact hoccupied _ ((src0 0).mpr (Or.inl rfl))
      · exact hoccupied _ ((src0 1).mpr (Or.inr rfl))
      · change 2≤c (e0 2)
        have hp' := hpos (e0 2); omega
      · change 2≤c (e0 3)
        have hp' := hpos (e0 3); omega
    have hall := four_counts_all_two (fun i => c (e0 i)) htwo sum0
    exact hnot (fun i => by simpa using hall (e0.symm i))
  let e1 : Equiv.Perm Agent := if c (e0 3) = 1 then e0 else (Equiv.swap 2 3).trans e0
  have src1 (i : Agent) : P (e1 i) ↔ i = 0 ∨ i = 1 := by
    by_cases hb : c (e0 3) = 1
    · simpa [e1,hb] using src0 i
    · fin_cases i <;> simp [e1,hb,Equiv.trans_apply,src0,Equiv.swap_apply_def]
  have bare1 : c (e1 3) = 1 := by
    by_cases hb : c (e0 3) = 1
    · simpa [e1,hb] using hb
    · have hh : c (e0 2) = 1 := outside_bare.resolve_left hb
      simpa [e1,hb,Equiv.trans_apply,Equiv.swap_apply_def] using hh
  let e : Equiv.Perm Agent := if c (e1 1) ≤ c (e1 0) then e1 else (Equiv.swap 0 1).trans e1
  have src (i : Agent) : P (e i) ↔ i = 0 ∨ i = 1 := by
    by_cases ho : c (e1 1) ≤ c (e1 0)
    · simpa [e,ho,Equiv.swap_apply_def] using src1 i
    · fin_cases i <;> simp [e,ho,Equiv.trans_apply,src1,Equiv.swap_apply_def]
  have bare : c (e 3) = 1 := by
    by_cases ho : c (e1 1) ≤ c (e1 0) <;> simpa [e,ho,Equiv.trans_apply,Equiv.swap_apply_def] using bare1
  have order : c (e 1) ≤ c (e 0) := by
    by_cases ho : c (e1 1) ≤ c (e1 0)
    · simpa [e,ho,Equiv.swap_apply_def] using ho
    · have hh : c (e1 0) ≤ c (e1 1) := le_of_not_ge ho
      simpa [e,ho,Equiv.trans_apply,Equiv.swap_apply_def] using hh
  have h0 : 2 ≤ c (e 0) := hoccupied _ ((src 0).mpr (Or.inl rfl))
  have h1 : 2 ≤ c (e 1) := hoccupied _ ((src 1).mpr (Or.inr rfl))
  have h2 : 1 ≤ c (e 2) := hpos (e 2)
  have sum : c (e 0) + c (e 1) + c (e 2) + c (e 3) = 8 := by
    have hh := (Equiv.sum_comp e c).trans hsum
    simpa [Fin.sum_univ_four,add_assoc] using hh
  refine ⟨e,src,bare,?_⟩
  change (c (e 0)=4 ∧ c (e 1)=2 ∧ c (e 2)=1) ∨
    (c (e 0)=3 ∧ c (e 1)=3 ∧ c (e 2)=1) ∨
    (c (e 0)=3 ∧ c (e 1)=2 ∧ c (e 2)=2) ∨
    (c (e 0)=2 ∧ c (e 1)=2 ∧ c (e 2)=3)
  omega

/-- Three occupied sources and one bare nonsource have exactly one
double and two single pads.  The double is put at row0 and the bare row
at row3; the two other sources may remain in either order. -/
theorem three_source_card_normalization
    (c : Agent → ℕ) (P : Agent → Prop) [DecidablePred P]
    (hpos : ∀ i, 0 < c i) (hsum : (∑ i : Agent, c i) = 8)
    (hoccupied : ∀ i, P i → 2 ≤ c i)
    (hcard : ((Finset.univ : Finset Agent).filter P).card = 3)
    (hnot : ¬ ∀ i, c i = 2) :
    ∃ e : Equiv.Perm Agent,
      (∀ i, P (e i) ↔ i ≠ 3) ∧ c (e 0) = 3 ∧ c (e 1) = 2 ∧ c (e 2) = 2 ∧ c (e 3) = 1 := by
  classical
  obtain ⟨b,hb⟩ := exists_bare_count c hpos hsum hnot
  have hbP : ¬ P b := by intro hp; have := hoccupied b hp; omega
  let S := (Finset.univ : Finset Agent).filter P
  have hsub : S ⊆ (Finset.univ : Finset Agent).erase b := by
    intro i hi
    have hp : P i := (Finset.mem_filter.mp hi).2
    exact Finset.mem_erase.mpr ⟨fun he => hbP (he ▸ hp),Finset.mem_univ i⟩
  have hEq : S = (Finset.univ : Finset Agent).erase b :=
    Finset.eq_of_subset_of_card_le hsub (by
      have hcS : S.card = 3 := hcard
      simp [hcS])
  have hsrc (i : Agent) : P i ↔ i ≠ b := by
    have hh : i ∈ S ↔ i ≠ b := by simp [hEq]
    simpa [S] using hh
  let e0 : Equiv.Perm Agent := Equiv.swap 3 b
  have he03 : e0 3 = b := by simp [e0]
  have src0 (i : Agent) : P (e0 i) ↔ i ≠ 3 := by
    rw [hsrc]
    constructor
    · intro hi he
      subst i
      exact hi he03
    · intro hi he
      exact hi (e0.injective (he.trans he03.symm))
  have c0 : 2 ≤ c (e0 0) := hoccupied _ ((src0 0).mpr (by decide))
  have c1 : 2 ≤ c (e0 1) := hoccupied _ ((src0 1).mpr (by decide))
  have c2 : 2 ≤ c (e0 2) := hoccupied _ ((src0 2).mpr (by decide))
  have c3 : c (e0 3) = 1 := by simpa [he03] using hb
  have sum : c (e0 0) + c (e0 1) + c (e0 2) + c (e0 3) = 8 := by
    have hh := (Equiv.sum_comp e0 c).trans hsum
    simpa [Fin.sum_univ_four,add_assoc] using hh
  have choices : (c (e0 0) = 3 ∧ c (e0 1) = 2 ∧ c (e0 2) = 2) ∨
      (c (e0 0) = 2 ∧ c (e0 1) = 3 ∧ c (e0 2) = 2) ∨
      (c (e0 0) = 2 ∧ c (e0 1) = 2 ∧ c (e0 2) = 3) := by omega
  rcases choices with hh | hh | hh
  · exact ⟨e0,src0,hh.1,hh.2.1,hh.2.2,c3⟩
  · refine ⟨(Equiv.swap 0 1).trans e0,?_,?_,?_,?_,?_⟩
    · intro i
      fin_cases i <;> simp [Equiv.trans_apply,src0,Equiv.swap_apply_def]
    · simpa [Equiv.trans_apply,Equiv.swap_apply_def] using hh.2.1
    · simpa [Equiv.trans_apply,Equiv.swap_apply_def] using hh.1
    · simpa [Equiv.trans_apply,Equiv.swap_apply_def] using hh.2.2
    · simpa [Equiv.trans_apply,Equiv.swap_apply_def] using c3
  · refine ⟨(Equiv.swap 0 2).trans e0,?_,?_,?_,?_,?_⟩
    · intro i
      fin_cases i <;> simp [Equiv.trans_apply,src0,Equiv.swap_apply_def]
    · simpa [Equiv.trans_apply,Equiv.swap_apply_def] using hh.2.2
    · simpa [Equiv.trans_apply,Equiv.swap_apply_def] using hh.2.1
    · simpa [Equiv.trans_apply,Equiv.swap_apply_def] using hh.1
    · simpa [Equiv.trans_apply,Equiv.swap_apply_def] using c3

/-- A bare source accepts the last physical low.  Both deletions of the
new pair are included, even if the observer prices the deleted good at zero. -/
theorem ScalarLexMaximum.complete_of_bare_source
    {w : Valuation} {B : Finset Good} {priority : Equiv.Perm Agent}
    {X : Agent → Finset Good} (hm : ScalarLexMaximum w B priority X)
    (hn : Nonnegative w)
    (hpremium : ∀ i c, c ∈ B → ∀ q, q ∉ B → w i q ≤ w i c)
    (s : Agent) (hs : SeedSource w X s) (hsize : (X s).card = 1) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  obtain ⟨q,hq⟩ := hm.state.exists_free (by have := hm.load; omega)
  have hh := scalar_bare_source_append_heads w B X hm.state hpremium s hs hsize q hq
  have hY := hm.state.append s q hq
  have he := append_literalEFX_of_old_paid_heads w hn X hm.efx s q (hq s) hh
  have hload := physicalLoad_append X s q (hq s)
  exact ⟨appendFree X s q,hY.complete (by have := hm.load; omega),he,hY.cores⟩

noncomputable def scalarSources (w : Valuation) (X : Agent → Finset Good) : Finset Agent := by
  classical
  exact Finset.univ.filter (SeedSource w X)

@[simp] theorem mem_scalarSources (w : Valuation) (X : Agent → Finset Good) (s : Agent) :
    s ∈ scalarSources w X ↔ SeedSource w X s := by
  classical
  simp [scalarSources]

theorem ScalarLexMaximum.source_count_two_or_three
    {w : Valuation} {B : Finset Good} {priority : Equiv.Perm Agent}
    {X : Agent → Finset Good} (hm : ScalarLexMaximum w B priority X)
    (hn : Nonnegative w)
    (hpremium : ∀ i c, c ∈ B → ∀ q, q ∉ B → w i q ≤ w i c)
    (hoccupied : ∀ s, SeedSource w X s → 2 ≤ (X s).card)
    (hnot : ¬ ∀ i, (X i).card = 2)
    (hunique : ¬ ∃! s, SeedSource w X s) :
    (scalarSources w X).card = 2 ∨ (scalarSources w X).card = 3 := by
  classical
  let S := (Finset.univ : Finset Agent).filter (SeedSource w X)
  have hmem (s : Agent) : s ∈ S ↔ SeedSource w X s := by simp [S]
  have hnonempty : S.Nonempty := by
    obtain ⟨s,hs,_⟩ := (hm.toCoreBoundedMaximum hn hpremium).some_source_reaches 0
    exact ⟨s,(hmem s).mpr hs⟩
  have hpos := Finset.card_pos.mpr hnonempty
  have hle : S.card ≤ 4 := by simpa using Finset.card_le_card (Finset.subset_univ S)
  have hne1 : S.card ≠ 1 := by
    intro hc
    obtain ⟨s,hs⟩ := Finset.card_eq_one.mp hc
    apply hunique
    refine ⟨s,(hmem s).mp (by simp [hs]),?_⟩
    intro t ht
    have htS := (hmem t).mpr ht
    simpa [hs] using htS
  have hne4 : S.card ≠ 4 := by
    intro hc
    have hSu : S = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ S)
      (by simpa [hc])
    have hall (s : Agent) : SeedSource w X s := (hmem s).mp (by simp [hSu])
    apply hnot
    exact four_counts_all_two (fun i => (X i).card) (fun i => hoccupied i (hall i)) hm.load
  change S.card = 2 ∨ S.card = 3
  omega

end Pro22TwoClans
