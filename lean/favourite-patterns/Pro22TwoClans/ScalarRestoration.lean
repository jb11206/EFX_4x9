import Pro22TwoClans.ScalarThreeReset

/-!
# Full four-used restoration for four scalar cores and five lows

The unique-source, crossed two-source, and three singly padded source
arguments are composed with the exhaustive physical occupancy count.
No restoration theorem or external EFX existence theorem is a parameter.

                                                            
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

theorem PartialCoreState.card_pos
    {B : Finset Good} {X : Agent → Finset Good} (hX : PartialCoreState B X) (i : Agent) :
    0 < (X i).card := by
  obtain ⟨c,hc,_⟩ := hX.cores i
  exact Finset.card_pos.mpr ⟨c,hc.2⟩

theorem scalar_bare_source_append_heads
    (w : Valuation) (B : Finset Good) (X : Agent → Finset Good)
    (hX : PartialCoreState B X)
    (hpremium : ∀ i c, c ∈ B → ∀ q, q ∉ B → w i q ≤ w i c)
    (s : Agent) (hs : SeedSource w X s) (hsize : (X s).card = 1)
    (q : Good) (hq : ∀ i, q ∉ X i) :
    OldPaidHeads w X (insert q (X s)) := by
  obtain ⟨c,hpacket⟩ := Finset.card_eq_one.mp hsize
  obtain ⟨b,hb,_⟩ := hX.cores s
  have hbc : b = c := by simpa [hpacket] using hb.2
  have hcB : c ∈ B := hbc ▸ hb.1
  have hqB := hX.free_not_core hq
  have hqc : q ≠ c := fun h => hqB (h.symm ▸ hcB)
  have hpaid (i : Agent) : w i c ≤ value w i (X i) := by
    have hh : value w i (X s) ≤ value w i (X i) := le_of_not_gt (hs i)
    simpa [hpacket,value] using hh
  intro i g hg
  rw [hpacket] at hg ⊢
  simp only [Finset.mem_insert,Finset.mem_singleton] at hg
  rcases hg with hg | hg
  · rw [hg]
    simpa [value,hqc,hqc.symm] using hpaid i
  · rw [hg]
    simpa [value,hqc,hqc.symm] using (hpremium i c hcB q hqB).trans (hpaid i)

theorem CoreBoundedMaximum.restore_from_append_heads
    {w : Valuation} {B : Finset Good} {lower : Agent → ℝ}
    {X : Agent → Finset Good}
    (hm : CoreBoundedMaximum w B lower 7 X) (hn : Nonnegative w)
    (s : Agent) (q : Good) (hq : ∀ i, q ∉ X i)
    (hheads : OldPaidHeads w X (insert q (X s))) :
    ∃ Y, PartialCoreState B Y ∧ LiteralEFX w Y ∧ physicalLoad Y = 8 ∧
      ∀ i, value w i (X i) ≤ value w i (Y i) := by
  have hstate := hm.eligible.1.append s q hq
  have hefx := append_literalEFX_of_old_paid_heads w hn X hm.eligible.2.1 s q (hq s) hheads
  have hload := physicalLoad_append X s q (hq s)
  have hgains := append_receipt_mono w hn X s q (hq s)
  have height : physicalLoad X = 7 := by
    by_contra hne
    have hl : physicalLoad (appendFree X s q) ≤ 7 := by
      have := hm.eligible.2.2.1
      omega
    exact hm.no_more_labels hstate hefx hl hgains (by omega)
  exact ⟨appendFree X s q,hstate,hefx,by omega,hgains⟩

/-- Exhaustive restoration selector theorem. Source cardinalities are
counted on actual physical rows; a cardinal-one source is handled first. -/
theorem CoreBoundedMaximum.restore_four
    {w : Valuation} {B : Finset Good} {lower : Agent → ℝ}
    {X : Agent → Finset Good}
    (hm : CoreBoundedMaximum w B lower 7 X) (hn : Nonnegative w)
    (hpremium : ∀ i c, c ∈ B → ∀ q, q ∉ B → w i q ≤ w i c) :
    ∃ Y, PartialCoreState B Y ∧ LiteralEFX w Y ∧ physicalLoad Y = 8 ∧
      ∀ i, value w i (X i) ≤ value w i (Y i) := by
  classical
  obtain ⟨q,hq⟩ := hm.eligible.1.exists_free (by have := hm.eligible.2.2.1; omega)
  by_cases hbare : ∃ s, SeedSource w X s ∧ (X s).card = 1
  · obtain ⟨s,hs,hsize⟩ := hbare
    exact hm.restore_from_append_heads hn s q hq
      (scalar_bare_source_append_heads w B X hm.eligible.1 hpremium s hs hsize q hq)
  have occupied (i : Agent) (hi : SeedSource w X i) : 2 ≤ (X i).card := by
    have hpos := hm.eligible.1.card_pos i
    have hne : (X i).card ≠ 1 := fun hh => hbare ⟨i,hi,hh⟩
    omega
  let S := (Finset.univ : Finset Agent).filter (SeedSource w X)
  have hmem (i : Agent) : i ∈ S ↔ SeedSource w X i := by simp [S]
  have hpos : 0 < S.card := by
    obtain ⟨s,hs,_⟩ := hm.some_source_reaches 0
    exact Finset.card_pos.mpr ⟨s,(hmem s).mpr hs⟩
  have hle : S.card ≤ 4 := by
    have hh := Finset.card_le_card (Finset.subset_univ S)
    simpa using hh
  by_cases h1 : S.card = 1
  · obtain ⟨s,hS⟩ := Finset.card_eq_one.mp h1
    have hs : SeedSource w X s := (hmem s).mp (by simp [hS])
    have honly (t : Agent) (ht : SeedSource w X t) : t = s := by
      have hh := (hmem t).mpr ht
      simpa [hS] using hh
    exact hm.restore_from_append_heads hn s q hq
      (hm.unique_source_append_heads hn hpremium s hs honly q hq)
  by_cases h2 : S.card = 2
  · obtain ⟨s,t,_,hS⟩ := Finset.card_eq_two.mp h2
    have hs : SeedSource w X s := (hmem s).mp (by simp [hS])
    have ht : SeedSource w X t := (hmem t).mp (by simp [hS])
    have honly (u : Agent) (hu : SeedSource w X u) : u = s ∨ u = t := by
      have hh := (hmem u).mpr hu
      simpa [hS] using hh
    exact hm.two_sources_restore_four hn hpremium s t hs ht honly
  by_cases h3 : S.card = 3
  · let N := (Finset.univ : Finset Agent) \ S
    have hN : N.card = 1 := by
      dsimp [N]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S),h3]
      decide
    obtain ⟨bare,hNbare⟩ := Finset.card_eq_one.mp hN
    have hnot : ¬ SeedSource w X bare := by
      intro hb
      have hmN : bare ∈ N := by simp [hNbare]
      exact (Finset.mem_sdiff.mp hmN).2 ((hmem bare).mpr hb)
    have hsource (i : Agent) (hi : i ≠ bare) : SeedSource w X i := by
      by_contra hno
      have hmN : i ∈ N := Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ i,fun h => hno ((hmem i).mp h)⟩
      exact hi (by simpa [hNbare] using hmN)
    let floor (i : Agent) : ℕ := 1 + if SeedSource w X i then 1 else 0
    have hfloor (i : Agent) : floor i ≤ (X i).card := by
      by_cases hi : SeedSource w X i
      · simpa [floor,hi] using occupied i hi
      · have hnonempty := hm.eligible.1.card_pos i
        simp only [floor,hi,ite_false,add_zero]
        omega
    have hsourceSum : (∑ i : Agent, if SeedSource w X i then (1 : ℕ) else 0) = S.card := by
      simp [S,Finset.sum_ite]
    have hfloorSum : (∑ i : Agent, floor i) = 7 := by
      dsimp [floor]
      rw [Finset.sum_add_distrib,hsourceSum,h3]
      simp
    have hcard (i : Agent) : (X i).card = floor i := by
      apply le_antisymm _ (hfloor i)
      by_contra! hbig
      have hsum : (∑ i : Agent, floor i) < physicalLoad X := by
        unfold physicalLoad
        exact Finset.sum_lt_sum (fun j _ => hfloor j) ⟨i,Finset.mem_univ i,hbig⟩
      rw [hfloorSum] at hsum
      have := hm.eligible.2.2.1
      omega
    choose b hb using fun i => (hm.eligible.1.cores i).exists
    have hpExists (i : Agent) :
        ∃ p : Good, X i = (if i = bare then {b i} else {b i,p}) ∧
          (i ≠ bare → p ∉ B) := by
      by_cases hi : i = bare
      · subst i
        have hsize : (X bare).card = 1 := by simpa [floor,hnot] using hcard bare
        have heq : X bare = {b bare} := by
          symm
          apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (hb bare).2)
          simp [hsize]
        exact ⟨q,by simp [heq],by simp⟩
      · have hsize : (X i).card = 2 := by simpa [floor,hsource i hi] using hcard i
        have hrem : ((X i).erase (b i)).card = 1 := by
          rw [Finset.card_erase_of_mem (hb i).2,hsize]
        obtain ⟨p,hp⟩ := Finset.card_eq_one.mp hrem
        have hpErase : p ∈ (X i).erase (b i) := by simp [hp]
        have heq : X i = {b i,p} := by
          rw [← Finset.insert_erase (hb i).2,hp]
        have hpB : p ∉ B := by
          intro hpB
          exact (Finset.mem_erase.mp hpErase).1
            ((hm.eligible.1.cores i).unique
              ⟨hpB,Finset.mem_of_mem_erase hpErase⟩ (hb i))
        exact ⟨p,by simp [hi,heq],fun _ => hpB⟩
    choose p hpacket hp using hpExists
    exact hm.three_single_sources_restore_four hn hpremium bare b p
      (fun i => (hb i).1) hp hpacket hsource hnot
  · have h4 : S.card = 4 := by omega
    have hS : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using h4)
    have allSource (i : Agent) : SeedSource w X i := (hmem i).mp (by simp [hS])
    have hsum : 8 ≤ physicalLoad X := by
      have hh := Finset.sum_le_sum
        (s := (Finset.univ : Finset Agent)) (fun i _ => occupied i (allSource i))
      simpa [physicalLoad] using hh
    have := hm.eligible.2.2.1
    exact False.elim (by omega)

/-- Every partial literal EFX state using at most three lows can be
restored to exactly four while retaining every actual old receipt.
All physical core and low deletions, including observer-zero lows, are checked. -/
theorem restore_four_from_at_most_three_lows
    (w : Valuation) (hn : Nonnegative w) (B : Finset Good)
    (hpremium : ∀ i c, c ∈ B → ∀ q, q ∉ B → w i q ≤ w i c)
    (X : Agent → Finset Good) (hX : PartialCoreState B X)
    (hE : LiteralEFX w X) (hload : physicalLoad X ≤ 7) :
    ∃ Y, PartialCoreState B Y ∧ LiteralEFX w Y ∧ physicalLoad Y = 8 ∧
      ∀ i, value w i (X i) ≤ value w i (Y i) := by
  obtain ⟨M,hm⟩ := exists_core_bounded_maximum w B (fun i => value w i (X i)) 7
    ⟨X,hX,hE,hload,fun _ => le_rfl⟩
  obtain ⟨Y,hY,he,hsize,hgains⟩ := hm.restore_four hn hpremium
  exact ⟨Y,hY,he,hsize,fun i => (hm.eligible.2.2.2 i).trans (hgains i)⟩

end Pro22TwoClans
