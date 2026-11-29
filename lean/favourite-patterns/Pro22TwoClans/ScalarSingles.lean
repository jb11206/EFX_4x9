import Pro22TwoClans.ScalarMaximum
import Pro22TwoClans.PaidSupport
import EFXFourThird.PairCompletion

/-!
# Four single-pad scalar packets and the checked paid-pair entrance

Cash cancellation makes every original pair native-funded.  The checked
pair completion theorem therefore applies in general.  In the dominant
globally intersecting sector, the two distinct pure cores already give
two disjoint actual paid pure pairs, so this occupancy is impossible.

                                                
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

theorem scalar_pairs_pay_original_natives
    (v : Valuation) (hn : Nonnegative v) (B : Finset Good) (z : Agent → ℝ)
    (native : Agent → Good) (hNative : ∀ i, native i ∈ B)
    (X : Agent → Finset Good) (hX : PartialCoreState B X)
    (hE : LiteralEFX (coreShift v B z) X) (hpair : ∀ i, (X i).card = 2) :
    ∀ i, v i (native i) ≤ value v i (X i) := by
  intro i
  obtain ⟨j,hj⟩ := hX.coreOwned (native i) (hNative i)
  have hpad : X j ≠ {native i} := by
    intro he
    have hc := hpair j
    rw [he] at hc
    simp at hc
  exact coreShift_padded_core_paid v hn B z X hX.cores hE i j (native i)
    (hNative i) hj hpad

/-- The all-singles scalar occupancy supplies the checkpoint's exact
four-paid-pair seed at the original valuation. -/
theorem scalar_pairs_original_pair_seed
    (v : Valuation) (hn : Nonnegative v) (B : Finset Good) (z : Agent → ℝ)
    (native : Agent → Good) (hNative : ∀ i, native i ∈ B)
    (X : Agent → Finset Good) (hX : PartialCoreState B X)
    (hE : LiteralEFX (coreShift v B z) X) (hpair : ∀ i, (X i).card = 2) :
    ∃ q, PairSeed v native X q := by
  have hload : physicalLoad X = 8 := by simp [physicalLoad,hpair]
  obtain ⟨q,hq⟩ := hX.exists_free (by omega)
  have happend := hX.append 0 q hq
  have hcount := physicalLoad_append X 0 q (hq 0)
  have hcomplete := happend.complete (by omega)
  refine ⟨q,hpair,hq,?_,scalar_pairs_pay_original_natives v hn B z native hNative X hX hE hpair⟩
  intro g hgq
  obtain ⟨i,hi,hu⟩ := hcomplete g
  have hiOld : g ∈ X i := by
    by_cases hi0 : i = 0
    · subst i
      have hh : g = q ∨ g ∈ X 0 := by simpa [appendFree] using hi
      exact hh.resolve_left hgq
    · simpa [appendFree,hi0] using hi
  refine ⟨i,hiOld,?_⟩
  intro j hj
  apply hu j
  by_cases hj0 : j = 0
  · subst j
    simpa [appendFree] using (Finset.mem_insert_of_mem hj : g ∈ insert q (X 0))
  · simpa [appendFree,hj0] using hj

/-- Reuse of the checked paid-pair infrastructure is valid for this
occupancy at the original prices, without any scalar-to-literal exit
assumption. -/
theorem complete_of_scalar_pairs
    (v : Valuation) (hn : Nonnegative v) (B : Finset Good) (z : Agent → ℝ)
    (native : Agent → Good) (hNative : ∀ i, native i ∈ B)
    (hp : ∀ i, Favorite v i (native i))
    (X : Agent → Finset Good) (hX : PartialCoreState B X)
    (hE : LiteralEFX (coreShift v B z) X) (hpair : ∀ i, (X i).card = 2) :
    HasCompleteEFX v := by
  obtain ⟨q,hq⟩ := scalar_pairs_original_pair_seed v hn B z native hNative X hX hE hpair
  exact complete_four_paid_pairs hn hp hq

/-- In the actual globally intersecting two-clan sector, the all-singles
occupancy is impossible: the two distinct pure cores sit in disjoint
physical pairs, each funded at its actual original owner. -/
theorem no_scalar_pairs_of_two_pure_cores
    (v : Valuation) (hn : Nonnegative v) (B : Finset Good) (z : Agent → ℝ)
    (native : Agent → Good) (hNative : ∀ i, native i ∈ B)
    (x y a b : Good) (hx : x ∈ B) (hy : y ∈ B)
    (ha : a ∈ B) (hb : b ∈ B) (hab : a ≠ b)
    (haPure : a ∈ pureGoods x y) (hbPure : b ∈ pureGoods x y)
    (hinter : ∀ U ∈ paidSupport v native (pureGoods x y),
      ∀ V ∈ paidSupport v native (pureGoods x y), ∃ g, g ∈ U ∧ g ∈ V)
    (X : Agent → Finset Good) (hX : PartialCoreState B X)
    (hE : LiteralEFX (coreShift v B z) X) (hpair : ∀ i, (X i).card = 2) : False := by
  have hpaid := scalar_pairs_pay_original_natives v hn B z native hNative X hX hE hpair
  obtain ⟨i,hi⟩ := hX.coreOwned a ha
  obtain ⟨j,hj⟩ := hX.coreOwned b hb
  have hij : i ≠ j := by
    intro he
    subst j
    exact hab ((hX.cores i).unique ⟨ha,hi⟩ ⟨hb,hj⟩)
  have pure_packet (r : Agent) (c : Good) (hcB : c ∈ B)
      (hc : c ∈ X r) (hcPure : c ∈ pureGoods x y) : X r ⊆ pureGoods x y := by
    intro g hg
    apply mem_pureGoods.mpr
    constructor
    · intro he
      subst g
      have hxc : x = c := (hX.cores r).unique ⟨hx,hg⟩ ⟨hcB,hc⟩
      exact (mem_pureGoods.mp hcPure).1 hxc.symm
    · intro he
      subst g
      have hyc : y = c := (hX.cores r).unique ⟨hy,hg⟩ ⟨hcB,hc⟩
      exact (mem_pureGoods.mp hcPure).2 hyc.symm
  have hPi : X i ∈ paidSupport v native (pureGoods x y) :=
    mem_paidSupport.mpr ⟨i,pure_packet i a ha hi haPure,hpair i,hpaid i⟩
  have hPj : X j ∈ paidSupport v native (pureGoods x y) :=
    mem_paidSupport.mpr ⟨j,pure_packet j b hb hj hbPure,hpair j,hpaid j⟩
  obtain ⟨g,hgi,hgj⟩ := hinter (X i) hPi (X j) hPj
  exact Finset.disjoint_left.mp (hX.disjoint i j hij) hgi hgj

theorem pairs_of_no_bare_and_at_most_four_lows
    (X : Agent → Finset Good) (hnonbare : ∀ i, 2 ≤ (X i).card)
    (hload : physicalLoad X ≤ 8) : ∀ i, (X i).card = 2 := by
  intro i
  apply le_antisymm _ (hnonbare i)
  by_contra! hbig
  have hsum : (∑ _ : Agent, (2 : ℕ)) < physicalLoad X := by
    unfold physicalLoad
    exact Finset.sum_lt_sum (fun j _ => hnonbare j) ⟨i,Finset.mem_univ i,hbig⟩
  have h8 : 8 < physicalLoad X := by simpa using hsum
  omega

end Pro22TwoClans
