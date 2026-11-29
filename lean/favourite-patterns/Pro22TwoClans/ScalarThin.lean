import Pro22TwoClans.ScalarLayouts

/-!
# Literal thin-packet invoices and fixed-priority repairs

These are the pair/singleton recuts used in the pinned weak-C and
both-hard endpoint arguments.  Bare cores emit an empty physical head;
only an actually padded core contributes a raw-core invoice.

                                         
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

/-- First physical maximizing label of a two-good choice, using the same
Fin order as the checkpoint's `Canonical` definition. -/
theorem exists_first_max_pair
    (w : Valuation) (i : Agent) (a b : Good) :
    ∃ z, (z = a ∨ z = b) ∧ w i z = max (w i a) (w i b) ∧
      ∀ g ∈ ({a,b} : Finset Good), w i g = w i z → z ≤ g := by
  classical
  let S : Finset Good := {a,b}
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image S (w i) (by simp [S])
  let M := S.filter (fun g => w i g = w i m)
  have hM : M.Nonempty := ⟨m,by simp [M,hm]⟩
  obtain ⟨z,hz,hmin⟩ := Finset.exists_min_image M (fun g : Good => g) hM
  have hzS : z ∈ S := (Finset.mem_filter.mp hz).1
  have hzm : w i z = w i m := (Finset.mem_filter.mp hz).2
  have hchoice : z = a ∨ z = b := by simpa [S] using hzS
  have hprice : w i z = max (w i a) (w i b) := by
    apply le_antisymm
    · rcases hchoice with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    · apply max_le
      · rw [hzm]
        exact hmax a (by simp [S])
      · rw [hzm]
        exact hmax b (by simp [S])
  refine ⟨z,hchoice,hprice,?_⟩
  intro g hg he
  exact hmin g (Finset.mem_filter.mpr ⟨hg,he.trans hzm⟩)

theorem literalEFX_of_old_paid_packets
    (w : Valuation) (X Y : Agent → Finset Good)
    (hheads : ∀ j, OldPaidHeads w X (Y j))
    (hgains : ∀ i, value w i (X i) ≤ value w i (Y i)) : LiteralEFX w Y := by
  intro i j g hg
  exact (hheads j i g hg).trans (hgains i)

theorem literalEFX_of_old_paid_packets_except
    (w : Valuation) (X Y : Agent → Finset Good) (later : Agent)
    (hheads : ∀ j, OldPaidHeads w X (Y j))
    (hgains : ∀ i, i ≠ later → value w i (X i) ≤ value w i (Y i))
    (hlater : ∀ j g, g ∈ Y j → value w later ((Y j).erase g) ≤ value w later (Y later)) :
    LiteralEFX w Y := by
  intro i j g hg
  by_cases hi : i = later
  · subst i
    exact hlater j g hg
  · exact (hheads j i g hg).trans (hgains i hi)

theorem two_packets_two_bare_literalEFX
    (w : Valuation) (hn : Nonnegative w) (P Q : Finset Good) (F G : Good)
    (Y : Agent → Finset Good)
    (hblocks : ∀ j, Y j = P ∨ Y j = Q ∨ Y j = {F} ∨ Y j = {G})
    (hP : ∀ i g, g ∈ P → value w i (P.erase g) ≤ value w i (Y i))
    (hQ : ∀ i g, g ∈ Q → value w i (Q.erase g) ≤ value w i (Y i)) : LiteralEFX w Y := by
  intro i j g hg
  rcases hblocks j with h | h | h | h
  · rw [h] at hg ⊢
    exact hP i g hg
  · rw [h] at hg ⊢
    exact hQ i g hg
  · rw [h] at hg ⊢
    have he : g = F := Finset.mem_singleton.mp hg
    subst g
    simpa [value] using value_nonnegative w hn i (Y i)
  · rw [h] at hg ⊢
    have he : g = G := Finset.mem_singleton.mp hg
    subst g
    simpa [value] using value_nonnegative w hn i (Y i)

theorem scalar_small_packet_heads
    (w : Valuation) (hn : Nonnegative w) (B : Finset Good)
    (hpremium : ∀ i c, c ∈ B → ∀ q, q ∉ B → w i q ≤ w i c)
    (T : Finset Good) (hcore : ∃! c, c ∈ B ∧ c ∈ T) (hsize : T.card ≤ 2)
    (c : Good) (hcB : c ∈ B) (hcT : c ∈ T) :
    ∀ i g, g ∈ T → value w i (T.erase g) ≤ w i c := by
  intro i g hg
  have hcard : (T.erase g).card ≤ 1 := by
    rw [Finset.card_erase_of_mem hg]
    omega
  by_cases hzero : (T.erase g).card = 0
  · have hempty : T.erase g = ∅ := Finset.card_eq_zero.mp hzero
    simpa [hempty,value] using hn i c
  have hone : (T.erase g).card = 1 := by omega
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hone
  have hMem : a ∈ T.erase g := by rw [ha]; simp
  have haT : a ∈ T := Finset.mem_of_mem_erase hMem
  have hprice : w i a ≤ w i c := by
    by_cases haB : a ∈ B
    · have he : a = c := hcore.unique ⟨haB,haT⟩ ⟨hcB,hcT⟩
      simp [he]
    · exact hpremium i c hcB a haB
  simpa [ha,value] using hprice

/-- Literal EFX for a layout of pairs and bare cores, from precisely its
exposed physical core prices.  A bare G or F creates no invoice. -/
theorem thin_scalar_literalEFX
    (w : Valuation) (hn : Nonnegative w) (B : Finset Good)
    (hpremium : ∀ i c, c ∈ B → ∀ q, q ∉ B → w i q ≤ w i c)
    (Y : Agent → Finset Good) (hY : PartialCoreState B Y)
    (hsmall : ∀ j, (Y j).card ≤ 2) (H : Finset Good)
    (hexposed : ∀ j, (Y j).card = 2 → ∀ c, c ∈ B → c ∈ Y j → c ∈ H)
    (hpay : ∀ i c, c ∈ H → w i c ≤ value w i (Y i)) : LiteralEFX w Y := by
  intro i j g hg
  by_cases htwo : (Y j).card = 2
  · obtain ⟨c,hc,_⟩ := hY.cores j
    exact (scalar_small_packet_heads w hn B hpremium (Y j) (hY.cores j)
      (hsmall j) c hc.1 hc.2 i g hg).trans (hpay i c (hexposed j htwo c hc.1 hc.2))
  · have hpos : 0 < (Y j).card := Finset.card_pos.mpr ⟨g,hg⟩
    have hone : (Y j).card = 1 := by have := hsmall j; omega
    have hempty : (Y j).erase g = ∅ := by
      apply Finset.card_eq_zero.mp
      rw [Finset.card_erase_of_mem hg,hone]
    simpa [hempty,value] using value_nonnegative w hn i (Y i)

/-- A strict gain at a row preceding the sole possible loser in the
fixed priority order contradicts the exact-four-used maximum.  The trial
may use fewer lows; the proved restoration retains the strict gain. -/
theorem ScalarLexMaximum.no_gain_before_later_loss
    {w : Valuation} {B : Finset Good} {priority : Equiv.Perm Agent}
    {X : Agent → Finset Good} (hm : ScalarLexMaximum w B priority X)
    (hn : Nonnegative w)
    (hpremium : ∀ i c, c ∈ B → ∀ q, q ∉ B → w i q ≤ w i c)
    (Y : Agent → Finset Good) (hY : PartialCoreState B Y) (hE : LiteralEFX w Y)
    (hload : physicalLoad Y ≤ 8) (winner later : Agent)
    (horder : priority.symm winner < priority.symm later)
    (hgains : ∀ i, i ≠ later → value w i (X i) ≤ value w i (Y i))
    (hstrict : value w winner (X winner) < value w winner (Y winner)) : False := by
  apply hm.no_partial_prefix_gain hn hpremium Y hY hE hload (priority.symm winner)
  · intro j hj
    have hne : priority j ≠ later := by
      intro he
      have heq : j = priority.symm later := by simpa using congrArg priority.symm he
      rw [heq] at hj
      exact (not_lt_of_ge horder.le) hj
    exact hgains (priority j) hne
  · simpa using hstrict

end Pro22TwoClans
