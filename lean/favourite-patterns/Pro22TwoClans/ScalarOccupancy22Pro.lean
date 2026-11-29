import Mathlib.Algebra.Group.End
import Pro22TwoClans.ScalarTurnover
import Pro22TwoClans.ScalarThin
import Pro22TwoClans.ScalarReindex
import Pro22TwoClans.ScalarNativeGeometry

/-!
# Scalar B: the physical 2+2 low-good occupancy

SOURCE-ONLY. This source has not been elaborated with Lean 4.36.0.
The required executable and the pinned full Mathlib cache were unavailable.
The audit commands at the end are requests for a future replay, not reported
kernel output.

Base: ed751d8c30a86b36077e87cc61cfd58cd191fbd1.
Lean: 4.36.0. Mathlib: fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
Only this file is owned by this change. Shared sources and imports are unchanged.

Public declaration:
  Pro22TwoClans.ScalarOccupancy22Pro.complete_of_scalar_occupancy22
Its exact conclusion is a complete physical nine-good LiteralEFX allocation
with one core per row. The explicit priority is an input to the existing
ScalarLexMaximum; the proof works for every such preselected priority and
therefore also for the peak-first priority selected before maximization.
Only row names and low indices are normalized. Physical Good labels and
Canonical's fixed physical tie order are never permuted or reselected.

Route: two-clans-dominant-two-mark-scalar-complete.md, then
five-low-tail-two-two-unrestricted-low-prices-complete.md and its weak-raw,
strong-raw-priority-reduction, weak-both-roots-priority,
weak-both-nonsource-complete, weak-root-incone-complete,
weak-one-root-disjoint-complete, disjoint-weak-one-root-offmark,
strong-earlier-root-complete, strong-disjoint-root-offmark, and
strong-both-nonsource-complete chapters. The existing four-used restoration
supplies every lower-load contradiction. There is no 3+1 or global assembly.

At normalized rows S,T,I,J, the old physical packets are
  [C+a+b, D+c+d, F, G], with v free.
The source-reach permutations move each old bare core backwards along its
actual strict path. Every newly assigned packet has a physical core and an
explicit finite set of low indices. Frame.packet_heads checks the deletion
of every physical low and the physical core, including observer-zero goods.
Frame.finish requires five disjoint lows; Frame.reject and reject_later
require at most four and use the existing maximum/restoration machinery.

Local dependency chain:
  complete_of_scalar_occupancy22
    -> complete_scalar_occupancy22_reindexed
    -> complete_scalar_occupancy22
    -> sources_or_exit or Frame.complete
    -> Frame.weak_complete or Frame.strong_complete
    -> weak_roots_earlier, weak_root_complete, weak_both_nonsource,
       raw_normalization, strong_witness_before, strong_hard_not_root,
       root_complete, strong_both_nonsource
    -> explicit physical cuts, packet bills, source paths, and fixed-priority
       improvement contradictions in this file.
No final declaration accepts an occupancy-completion theorem parameter.

Direct imported proof interfaces used:
  ScalarInventory.layoutBy, layoutBy_load, layoutBy_complete, permute_cores,
  permute_lows; ScalarLexMaximum.toCoreBoundedMaximum, reindex,
  no_gain_before_later_loss; CoreBoundedMaximum.no_strict_receipt,
  some_source_reaches, unique_source_complete; PartialCoreState.append,
  complete, exists_free, cores, disjoint; scalar_bare_source_append_heads;
  deliverPacket_state, deliverPacket_load, deliverPacket_literalEFX;
  scalar_simple_path_of_reach, scalar_path_reaches_member,
  crossed_scalar_path_permutation, pathPerm_last,
  pathPerm_strict_before_last, pathPerm_fix_outside;
  source_reachable_only_itself, two_source_reach_two, two_source_reach_three;
  append_literalEFX_of_old_paid_heads, physicalLoad_append;
  unpermute_complete_scalar, scalar_reach_rename_iff;
  value_insert, value_nonnegative, value_subset_monotone.

Full static transitive import list, excluding Mathlib internals:
  Pro22TwoClans.ScalarTurnover
  Pro22TwoClans.ScalarThin
  Pro22TwoClans.ScalarReindex
  Pro22TwoClans.ScalarNativeGeometry
  Pro22TwoClans.ScalarLayouts
  Pro22TwoClans.ScalarMaximum
  Pro22TwoClans.ScalarRestoration
  Pro22TwoClans.ScalarThreeReset
  Pro22TwoClans.ScalarCrossReset
  Pro22TwoClans.ScalarReset
  Pro22TwoClans.ScalarTransfer
  Pro22TwoClans.PureRecuts
  EFXFourThird.EnvyGraph
  EFXFourThird.StrictPaid
  EFXFourThird.PairSeed
  Pro22TwoClans.PaidSupport
  EFXFourThird.ScalarStock
  EFXFourThird.QuartetCut
  EFXFourThird.PathPerm
  EFXFourThird.RoleNormal
  EFXFourThird.Core
  EFXFourThird.IntersectingPaidGraph
  EFXFourThird.MarketEntrance
  EFXFourThird.TwoBankSeed
  EFXFourThird.MarketGuard
  EFXFourThird.PairPaths
  EFXFourThird.PairEntrance
  ThirdMethodPartial
  EFXFourThird.BothUncappedRouter
  EFXFourThird.ThreeAnchors
  EFXFourThird.PairMoves
  EFXFourThird.PairCompletion
  EFXFourThird.SharedPureAtom
  EFXFourThird.CrossedPaths
  EFXFourThird.CommonDominance
  EFXFourThird.MixedPaths
  EFXFourThird.NoMarketsLift
  EFXFourThird.DebtCycle
  EFXFourThird.TailPairSplit
  EFXFourThird.OneMarket
  EFXFourThird.LowMarketInvoice
  EFXFourThird.ThreeLayout
  EFXFourThird.BothMarkets
  Mathlib
The worker imports above are from the stated base. The unchanged replay.py
routes inherited EFXFourThird modules and ThirdMethodPartial through its
checkpoint e0352b41ca42c8fd1c59106c1cd0d36727fd04b2. No other complete proof is used.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

noncomputable section


namespace Pro22TwoClans.ScalarOccupancy22Pro

open EFXThirdMethod.Foundation EFXFourThird

structure Frame where
  w : Valuation
  B : Finset Good
  priority : Equiv.Perm Agent
  base : Agent → Good
  low : Fin 5 → Good
  X : Agent → Finset Good
  nonnegative : Nonnegative w
  premium : ∀ i c, c ∈ B → ∀ q, q ∉ B → w i q ≤ w i c
  inventory : ScalarInventory B base low
  shape : X = ![{base 0,low 0,low 1},{base 1,low 2,low 3},{base 2},{base 3}]
  maximum : ScalarLexMaximum w B priority X
  source0 : SeedSource w X 0
  source1 : SeedSource w X 1
  onlySources : ∀ i, SeedSource w X i → i = 0 ∨ i = 1

def Frame.C (h : Frame) (i j : Agent) : ℝ := h.w i (h.base j)
def Frame.L (h : Frame) (i : Agent) (a : Fin 5) : ℝ := h.w i (h.low a)
def Frame.R (h : Frame) (i : Agent) : ℝ := value h.w i (h.X i)
def Frame.P (h : Frame) (i j : Agent) (K : Finset (Fin 5)) : ℝ :=
  h.C i j + ∑ a ∈ K, h.L i a
def Frame.Bills (h : Frame) (i j : Agent) (K : Finset (Fin 5)) (t : ℝ) : Prop :=
  ∀ a ∈ K, h.P i j (K.erase a) ≤ t
def Frame.Paid (h : Frame) (j : Agent) (K : Finset (Fin 5)) : Prop :=
  ∀ i, h.Bills i j K (h.R i)
def Frame.Quote (h : Frame) (j : Agent) (K : Finset (Fin 5)) : Prop :=
  ∀ i, h.P i j K ≤ h.R i
def Frame.Reach (h : Frame) (i j : Agent) : Prop :=
  Relation.ReflTransGen (StrictWholeEnvy h.w h.X) i j
def Frame.Before (h : Frame) (i j : Agent) : Prop :=
  h.priority.symm i < h.priority.symm j
def Frame.Exit (h : Frame) : Prop :=
  ∃ Y, Complete Y ∧ LiteralEFX h.w Y ∧ oneCore h.B Y

/-- A physical scalar packet.  The index set records actual low labels. -/
def Frame.packet (h : Frame) (j : Agent) (K : Finset (Fin 5)) : Finset Good :=
  insert (h.base j) (K.image h.low)

theorem Frame.packet_value (h : Frame) (i j : Agent) (K : Finset (Fin 5)) :
    value h.w i (h.packet j K) = h.P i j K := by
  have hc : h.base j ∉ K.image h.low := by
    intro hh
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hh
    exact h.inventory.low a (ha.symm ▸ h.inventory.core j)
  rw [Frame.packet,value_insert h.w i _ _ hc]
  unfold Frame.P Frame.C Frame.L
  congr 1
  unfold value
  exact Finset.sum_image (fun a _ b _ he => h.inventory.lowInjective he)

theorem Frame.packet_subset (h : Frame) (j : Agent)
    {K L : Finset (Fin 5)} (hKL : K ⊆ L) : h.packet j K ⊆ h.packet j L := by
  intro g hg
  rcases Finset.mem_insert.mp hg with he | hm
  · exact Finset.mem_insert.mpr (Or.inl he)
  · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a,hKL ha,rfl⟩)

theorem Frame.packet_card (h : Frame) (j : Agent) (K : Finset (Fin 5)) :
    (h.packet j K).card = K.card + 1 := by
  have hc : h.base j ∉ K.image h.low := by
    intro hh
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hh
    exact h.inventory.low a (ha.symm ▸ h.inventory.core j)
  rw [Frame.packet,Finset.card_insert_of_notMem hc,
    Finset.card_image_of_injective _ h.inventory.lowInjective]

theorem Frame.low_nonneg (h : Frame) (i : Agent) (a : Fin 5) : 0 ≤ h.L i a :=
  h.nonnegative i (h.low a)

theorem Frame.core_nonneg (h : Frame) (i j : Agent) : 0 ≤ h.C i j :=
  h.nonnegative i (h.base j)

theorem Frame.low_le_core (h : Frame) (i : Agent) (a : Fin 5) (j : Agent) :
    h.L i a ≤ h.C i j :=
  h.premium i (h.base j) (h.inventory.core j) (h.low a) (h.inventory.low a)

theorem Frame.P_nonneg (h : Frame) (i j : Agent) (K : Finset (Fin 5)) :
    0 ≤ h.P i j K := by
  rw [← h.packet_value]
  exact value_nonnegative h.w h.nonnegative i _

theorem Frame.P_mono (h : Frame) (i j : Agent)
    {K L : Finset (Fin 5)} (hKL : K ⊆ L) : h.P i j K ≤ h.P i j L := by
  rw [← h.packet_value,← h.packet_value]
  exact value_subset_monotone h.nonnegative i (h.packet_subset j hKL)

theorem Frame.bills_self (h : Frame) (i j : Agent) (K : Finset (Fin 5)) :
    h.Bills i j K (h.P i j K) := by
  intro a ha
  exact h.P_mono i j (Finset.erase_subset a K)

theorem Frame.bills_mono (h : Frame) {i j : Agent} {K : Finset (Fin 5)} {s t : ℝ}
    (hp : h.Bills i j K s) (hst : s ≤ t) : h.Bills i j K t :=
  fun a ha => (hp a ha).trans hst

theorem Frame.bills_le_of_not (h : Frame) {i j : Agent} {K : Finset (Fin 5)} {t : ℝ}
    (hn : ¬ h.Bills i j K t) : t < h.P i j K := by
  by_contra hno
  exact hn (h.bills_mono (h.bills_self i j K) (le_of_not_gt hno))

theorem Frame.old_packet0 (h : Frame) : h.X 0 = h.packet 0 {0,1} := by
  simp [h.shape,Frame.packet]

theorem Frame.old_packet1 (h : Frame) : h.X 1 = h.packet 1 {2,3} := by
  simp [h.shape,Frame.packet]

theorem Frame.old0 (h : Frame) (i : Agent) : h.P i 0 {0,1} ≤ h.R i := by
  rw [← h.packet_value,← h.old_packet0]
  exact le_of_not_gt (h.source0 i)

theorem Frame.old1 (h : Frame) (i : Agent) : h.P i 1 {2,3} ≤ h.R i := by
  rw [← h.packet_value,← h.old_packet1]
  exact le_of_not_gt (h.source1 i)

theorem Frame.R0 (h : Frame) : h.R 0 = h.P 0 0 {0,1} := by
  rw [Frame.R,h.old_packet0,h.packet_value]

theorem Frame.R1 (h : Frame) : h.R 1 = h.P 1 1 {2,3} := by
  rw [Frame.R,h.old_packet1,h.packet_value]

theorem Frame.R2 (h : Frame) : h.R 2 = h.C 2 2 := by
  simp [Frame.R,Frame.C,h.shape,value]

theorem Frame.R3 (h : Frame) : h.R 3 = h.C 3 3 := by
  simp [Frame.R,Frame.C,h.shape,value]

theorem Frame.raw0 (h : Frame) (i : Agent) : h.C i 0 ≤ h.R i := by
  have hh := (h.P_mono i 0 (Finset.empty_subset ({0,1} : Finset (Fin 5)))).trans (h.old0 i)
  simpa [Frame.P] using hh

theorem Frame.raw1 (h : Frame) (i : Agent) : h.C i 1 ≤ h.R i := by
  have hh := (h.P_mono i 1 (Finset.empty_subset ({2,3} : Finset (Fin 5)))).trans (h.old1 i)
  simpa [Frame.P] using hh

theorem Frame.one_paid (h : Frame) (j : Agent) (hj : j = 0 ∨ j = 1) (a : Fin 5) :
    h.Paid j {a} := by
  intro i b hb
  have he : b = a := Finset.mem_singleton.mp hb
  subst b
  rcases hj with rfl | rfl
  · simpa [Frame.P] using h.raw0 i
  · simpa [Frame.P] using h.raw1 i

private theorem astraB_row_cases (i : Agent) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> decide

private theorem astraB_swap_other (a b i : Agent) (hia : i ≠ a) (hib : i ≠ b) :
    Equiv.swap a b i = i := by simp [Equiv.swap_apply_def,hia,hib]

attribute [local simp] astraB_swap_other

private theorem astraB_swap_010 :
    Equiv.swap (0 : Agent) 1 0 = 1 := by decide

private theorem astraB_swap_011 :
    Equiv.swap (0 : Agent) 1 1 = 0 := by decide

private theorem astraB_swap_012 :
    Equiv.swap (0 : Agent) 1 2 = 2 := by decide

private theorem astraB_swap_013 :
    Equiv.swap (0 : Agent) 1 3 = 3 := by decide

private theorem astraB_swap_030 :
    Equiv.swap (0 : Agent) 3 0 = 3 := by decide

private theorem astraB_swap_031 :
    Equiv.swap (0 : Agent) 3 1 = 1 := by decide

private theorem astraB_swap_032 :
    Equiv.swap (0 : Agent) 3 2 = 2 := by decide

private theorem astraB_swap_033 :
    Equiv.swap (0 : Agent) 3 3 = 0 := by decide

private theorem astraB_swap_120 :
    Equiv.swap (1 : Agent) 2 0 = 0 := by decide

private theorem astraB_swap_121 :
    Equiv.swap (1 : Agent) 2 1 = 2 := by decide

private theorem astraB_swap_122 :
    Equiv.swap (1 : Agent) 2 2 = 1 := by decide

private theorem astraB_swap_123 :
    Equiv.swap (1 : Agent) 2 3 = 3 := by decide

attribute [local simp] astraB_swap_010 astraB_swap_011 astraB_swap_012 astraB_swap_013 astraB_swap_030 astraB_swap_031 astraB_swap_032 astraB_swap_033 astraB_swap_120 astraB_swap_121 astraB_swap_122 astraB_swap_123

private theorem astraB_erase_pair_right (a b : Fin 5) (hne : a ≠ b) :
    ({a,b} : Finset (Fin 5)).erase b = {a} := by
  rw [Finset.erase_insert_of_ne hne,Finset.erase_singleton]
  rfl

attribute [local simp] astraB_erase_pair_right

private theorem astraB_erase_closed0 :
    ({0,1,3} : Finset (Fin 5)).erase 1 = {0,3} := by decide

private theorem astraB_erase_closed1 :
    ({0,3,1} : Finset (Fin 5)).erase 1 = {0,3} := by decide

private theorem astraB_erase_closed2 :
    ({0,1,3} : Finset (Fin 5)).erase 3 = {0,1} := by decide

private theorem astraB_erase_closed3 :
    ({1,2,3} : Finset (Fin 5)).erase 2 = {1,3} := by decide

private theorem astraB_erase_closed4 :
    ({1,2,3} : Finset (Fin 5)).erase 3 = {1,2} := by decide

private theorem astraB_erase_closed5 :
    ({0,1,4} : Finset (Fin 5)).erase 1 = {0,4} := by decide

private theorem astraB_erase_closed6 :
    ({0,1,4} : Finset (Fin 5)).erase 4 = {0,1} := by decide

private theorem astraB_erase_closed7 :
    ({2,3,4} : Finset (Fin 5)).erase 3 = {2,4} := by decide

private theorem astraB_erase_closed8 :
    ({2,3,4} : Finset (Fin 5)).erase 4 = {2,3} := by decide

private theorem astraB_erase_closed9 :
    ({1,4} : Finset (Fin 5)).erase 4 = {1} := by decide

attribute [local simp] astraB_erase_closed0 astraB_erase_closed1 astraB_erase_closed2 astraB_erase_closed3 astraB_erase_closed4 astraB_erase_closed5 astraB_erase_closed6 astraB_erase_closed7 astraB_erase_closed8 astraB_erase_closed9

theorem Frame.two_paid (h : Frame) (j : Agent) (a b : Fin 5) (hab : a ≠ b)
    (ha : h.Quote j {a}) (hb : h.Quote j {b}) : h.Paid j {a,b} := by
  intro i k hk
  rcases Finset.mem_insert.mp hk with he | he
  · subst k
    simpa [hab,hab.symm] using hb i
  · have he := Finset.mem_singleton.mp he
    subst k
    simpa [hab,hab.symm] using ha i

theorem Frame.P_erase_add (h : Frame) (i j : Agent) (K : Finset (Fin 5))
    (a : Fin 5) (ha : a ∈ K) : h.P i j (K.erase a) + h.L i a = h.P i j K := by
  have hsum : (∑ b ∈ K.erase a, h.L i b) + h.L i a = ∑ b ∈ K, h.L i b :=
    Finset.sum_erase_add _ _ ha
  unfold Frame.P
  linarith

theorem Frame.value_erase_add (h : Frame) (i : Agent) (T : Finset Good)
    (g : Good) (hg : g ∈ T) : value h.w i (T.erase g) + h.w i g = value h.w i T := by
  have hh := value_insert h.w i g (T.erase g) (Finset.notMem_erase _ _)
  rw [Finset.insert_erase hg] at hh
  linarith

/-- Every physical deletion is billed, including deletion of a
zero-valued low and deletion of the actual core. -/
theorem Frame.packet_heads (h : Frame) (i j : Agent) (K : Finset (Fin 5))
    (t : ℝ) (ht : 0 ≤ t) (hb : h.Bills i j K t) :
    HeadBound h.w i (h.packet j K) t := by
  intro g hg
  have hwhole := h.packet_value i j K
  have herase := h.value_erase_add i (h.packet j K) g hg
  rcases Finset.mem_insert.mp hg with hcore | hlow
  · subst g
    by_cases he : K = ∅
    · simp [Frame.packet,he,value] at herase ⊢
      exact ht
    · obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr he
      have hpaid := hb a ha
      have hsum := h.P_erase_add i j K a ha
      have hpremium := h.low_le_core i a j
      change value h.w i ((h.packet j K).erase (h.base j)) + h.C i j =
        value h.w i (h.packet j K) at herase
      linarith
  · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hlow
    have hpaid := hb a ha
    have hsum := h.P_erase_add i j K a ha
    change value h.w i ((h.packet j K).erase (h.low a)) + h.L i a =
      value h.w i (h.packet j K) at herase
    linarith

theorem Frame.paid_heads (h : Frame) (j : Agent) (K : Finset (Fin 5))
    (hp : h.Paid j K) : OldPaidHeads h.w h.X (h.packet j K) := by
  intro i
  exact h.packet_heads i j K (h.R i)
    (value_nonnegative h.w h.nonnegative i (h.X i)) (hp i)

theorem Frame.layout_value (h : Frame) (i : Agent) (e : Agent → Agent)
    (K : Agent → Finset (Fin 5)) :
    value h.w i (scalarLayoutBy h.base h.low e K i) = h.P i (e i) (K i) :=
  h.packet_value i (e i) (K i)

theorem Frame.layout_efx (h : Frame) (e : Agent → Agent)
    (K : Agent → Finset (Fin 5))
    (hp : ∀ i j, h.Bills i (e j) (K j) (h.P i (e i) (K i))) :
    LiteralEFX h.w (scalarLayoutBy h.base h.low e K) := by
  intro i j g hg
  rw [h.layout_value]
  exact h.packet_heads i (e j) (K j) (h.P i (e i) (K i))
    (h.P_nonneg i (e i) (K i)) (hp i j) g hg

theorem Frame.finish (h : Frame) (e : Agent → Agent) (K : Agent → Finset (Fin 5))
    (he : Function.Bijective e)
    (hd : ∀ i j, i ≠ j → Disjoint (K i) (K j))
    (hc : (∑ i, (K i).card) = 5)
    (hp : ∀ i j, h.Bills i (e j) (K j) (h.P i (e i) (K i))) : h.Exit := by
  exact ⟨scalarLayoutBy h.base h.low e K,
    h.inventory.layoutBy_complete e he K hd hc,h.layout_efx e K hp,
    (h.inventory.layoutBy e he K hd).cores⟩

theorem Frame.bounded (h : Frame) :
    CoreBoundedMaximum h.w h.B (fun i => h.R i) 8 h.X :=
  h.maximum.toCoreBoundedMaximum h.nonnegative h.premium

theorem Frame.reject (h : Frame) (e : Agent → Agent) (K : Agent → Finset (Fin 5))
    (he : Function.Bijective e)
    (hd : ∀ i j, i ≠ j → Disjoint (K i) (K j))
    (hc : (∑ i, (K i).card) ≤ 4)
    (hp : ∀ i j, h.Bills i (e j) (K j) (h.P i (e i) (K i)))
    (hg : ∀ i, h.R i ≤ h.P i (e i) (K i))
    (hw : ∃ i, h.R i < h.P i (e i) (K i)) : False := by
  have hload := h.inventory.layoutBy_load e he K
  apply h.bounded.no_strict_receipt (h.inventory.layoutBy e he K hd)
    (h.layout_efx e K hp) (by omega)
  · intro i
    simpa only [h.layout_value,Frame.R] using hg i
  · obtain ⟨i,hi⟩ := hw
    exact ⟨i,by simpa only [h.layout_value,Frame.R] using hi⟩

theorem Frame.reject_later (h : Frame) (e : Agent → Agent)
    (K : Agent → Finset (Fin 5)) (he : Function.Bijective e)
    (hd : ∀ i j, i ≠ j → Disjoint (K i) (K j))
    (hc : (∑ i, (K i).card) ≤ 4)
    (hp : ∀ i j, h.Bills i (e j) (K j) (h.P i (e i) (K i)))
    (winner later : Agent) (ho : h.Before winner later)
    (hg : ∀ i, i ≠ later → h.R i ≤ h.P i (e i) (K i))
    (hw : h.R winner < h.P winner (e winner) (K winner)) : False := by
  have hload := h.inventory.layoutBy_load e he K
  apply h.maximum.no_gain_before_later_loss h.nonnegative h.premium
    (scalarLayoutBy h.base h.low e K) (h.inventory.layoutBy e he K hd)
    (h.layout_efx e K hp) (by omega) winner later ho
  · intro i hi
    simpa only [h.layout_value,Frame.R] using hg i hi
  · simpa only [h.layout_value,Frame.R] using hw

theorem Frame.free (h : Frame) : ∀ i, h.low 4 ∉ h.X i := by
  intro i
  rcases astraB_row_cases i with rfl | rfl | rfl | rfl <;>
    simp [h.shape,(h.inventory.base_ne_low 0 4).symm,
      (h.inventory.base_ne_low 1 4).symm,(h.inventory.base_ne_low 2 4).symm,
      (h.inventory.base_ne_low 3 4).symm,
      h.inventory.low_ne 4 0 (by decide),h.inventory.low_ne 4 1 (by decide),
      h.inventory.low_ne 4 2 (by decide),h.inventory.low_ne 4 3 (by decide)]

theorem Frame.packet_core (h : Frame) (s : Agent) (K : Finset (Fin 5)) :
    ∃! c, c ∈ h.B ∧ c ∈ h.packet s K := by
  refine ⟨h.base s,⟨h.inventory.core s,by simp [Frame.packet]⟩,?_⟩
  intro c hc
  rcases Finset.mem_insert.mp hc.2 with he | hm
  · exact he
  · obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hm
    exact False.elim (h.inventory.low a (ha.symm ▸ hc.1))

theorem Frame.base_mem_old (h : Frame) (s : Agent) : h.base s ∈ h.X s := by
  rcases astraB_row_cases s with rfl | rfl | rfl | rfl <;> simp [h.shape]

theorem Frame.source_size (h : Frame) (s : Agent) (hs : s = 0 ∨ s = 1) :
    (h.X s).card = 3 := by
  rcases hs with rfl | rfl
  · rw [h.old_packet0,h.packet_card]
    decide
  · rw [h.old_packet1,h.packet_card]
    decide

theorem Frame.no_own_reach (h : Frame) (s i : Agent) (hs : s = 0 ∨ s = 1)
    (K : Finset (Fin 5))
    (hsub : K ⊆ insert 4 (if s = 0 then {0,1} else {2,3}))
    (hcard : K.card ≤ 2) (hpaid : h.Paid s K)
    (hd : h.R i < h.P i s K) : ¬ h.Reach s i := by
  intro hr
  obtain ⟨L,hnd,hchain,hlast⟩ := scalar_simple_path_of_reach hr
  let e := pathPerm s L
  let Q := h.packet s K
  let Y := deliverPacket h.X e i Q
  have hei : e i = s := by
    dsimp [e]
    rw [← hlast,pathPerm_last]
  have hstock : Q ⊆ insert (h.low 4) (h.X s) := by
    intro g hg
    rcases Finset.mem_insert.mp hg with he | hm
    · exact Finset.mem_insert_of_mem (he.symm ▸ h.base_mem_old s)
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hm
      rcases Finset.mem_insert.mp (hsub ha) with he | hm
      · simp [he]
      · apply Finset.mem_insert_of_mem
        rcases hs with rfl | rfl
        · have hm' : a ∈ ({0,1} : Finset (Fin 5)) := by simpa using hm
          rcases Finset.mem_insert.mp hm' with ha' | ha'
          · rw [ha']
            simp [h.shape]
          · rw [Finset.mem_singleton.mp ha']
            simp [h.shape]
        · have hm' : a ∈ ({2,3} : Finset (Fin 5)) := by
            simpa [show (1 : Agent) ≠ 0 by decide] using hm
          rcases Finset.mem_insert.mp hm' with ha' | ha'
          · rw [ha']
            simp [h.shape]
          · rw [Finset.mem_singleton.mp ha']
            simp [h.shape]
  have hkeep : ∀ g ∈ h.B, g ∈ h.X s → g ∈ Q := by
    intro g hg hgX
    have he : g = h.base s := (h.maximum.state.cores s).unique
      ⟨hg,hgX⟩ ⟨h.inventory.core s,h.base_mem_old s⟩
    simp [Q,Frame.packet,he]
  have hQsize : Q.card ≤ (h.X s).card := by
    rw [h.source_size s hs]
    change (h.packet s K).card ≤ 3
    rw [h.packet_card]
    omega
  have hstate : PartialCoreState h.B Y :=
    deliverPacket_state h.maximum.state s i e hei Q (h.low 4) h.free hstock
      (h.packet_core s K) hkeep
  have hgains (k : Agent) : value h.w k (h.X k) ≤ value h.w k (Y k) := by
    by_cases hki : k = i
    · subst k
      simpa [Y,deliverPacket,Q,h.packet_value,Frame.R] using hd.le
    by_cases hm : k ∈ s :: L
    · have hne : k ≠ L.getLastD s := fun he => hki (he.trans hlast)
      have hh := pathPerm_strict_before_last h.w h.X s L hnd hchain k hm hne
      simpa [Y,deliverPacket,hki,e] using hh.le
    · have hfix := pathPerm_fix_outside s L k hm
      simp [Y,deliverPacket,hki,e,hfix]
  have hefx : LiteralEFX h.w Y :=
    deliverPacket_literalEFX h.w h.X h.maximum.efx e i Q (h.paid_heads s K hpaid) hgains
  have hload : physicalLoad Y ≤ 8 :=
    (deliverPacket_load h.X s i e hei Q hQsize).trans h.maximum.load.le
  apply h.bounded.no_strict_receipt hstate hefx hload hgains
  exact ⟨i,by simpa [Y,deliverPacket,Q,h.packet_value,Frame.R] using hd⟩

theorem Frame.reach_refl (h : Frame) (i : Agent) : h.Reach i i :=
  Relation.ReflTransGen.refl

theorem Frame.source_reach (h : Frame) (s t : Agent) (ht : t = 0 ∨ t = 1)
    (hr : h.Reach s t) : s = t := by
  rcases ht with rfl | rfl
  · exact source_reachable_only_itself h.w h.X s 0 h.source0 hr
  · exact source_reachable_only_itself h.w h.X s 1 h.source1 hr

theorem Frame.reach_other (h : Frame) (s i : Agent) (hs : s = 0 ∨ s = 1)
    (hn : ¬ h.Reach s i) : h.Reach (if s = 0 then 1 else 0) i := by
  obtain ⟨r,hr,hri⟩ := h.bounded.some_source_reaches i
  rcases h.onlySources r hr with he | he
  · subst r
    rcases hs with rfl | rfl
    · exact False.elim (hn hri)
    · change h.Reach 0 i
      exact hri
  · subst r
    rcases hs with rfl | rfl
    · change h.Reach 1 i
      exact hri
    · exact False.elim (hn hri)

/-- The two active packets travel to opposite endpoints.  Each other
row receives its actual next old bare core along the two disjoint old
strict paths.  No abstract receipt or unassigned physical label is used. -/
theorem Frame.cross_permutation_left (h : Frame) (i j : Agent)
    (hi : h.Reach 1 i) (hni : ¬ h.Reach 0 i)
    (hj : h.Reach 0 j) :
    ∃ e : Equiv.Perm Agent, i ≠ j ∧ e i = 0 ∧ e j = 1 ∧
      ∀ k, k ≠ i → k ≠ j → h.R k ≤ h.C k (e k) := by
  obtain ⟨L,hL,hcL,hlL⟩ := scalar_simple_path_of_reach hj
  obtain ⟨M,hM,hcM,hlM⟩ := scalar_simple_path_of_reach hi
  have hdis (k : Agent) (hk : k ∈ 0 :: L) : k ∉ 1 :: M := by
    intro hk'
    have hzero := (scalar_path_reaches_member (StrictWholeEnvy h.w h.X) 0 L hcL k hk).1
    have htail := (scalar_path_reaches_member (StrictWholeEnvy h.w h.X) 1 M hcM k hk').2
    rw [hlM] at htail
    exact hni (hzero.trans htail)
  have hjL : j ∈ 0 :: L := hlL ▸ scalar_path_last_mem 0 L
  have hiM : i ∈ 1 :: M := hlM ▸ scalar_path_last_mem 1 M
  have hij : i ≠ j := by
    intro he
    exact hdis j hjL (he ▸ hiM)
  obtain ⟨e,heL,heM,hother⟩ :=
    crossed_scalar_path_permutation h.w h.X 0 1 L M hL hM hcL hcM hdis
  have hei : e i = 0 := by simpa only [hlM] using heM
  have hej : e j = 1 := by simpa only [hlL] using heL
  refine ⟨e,hij,hei,hej,?_⟩
  intro k hki hkj
  have hek0 : e k ≠ 0 := fun he => hki (e.injective (he.trans hei.symm))
  have hek1 : e k ≠ 1 := fun he => hkj (e.injective (he.trans hej.symm))
  have hbare : h.X (e k) = {h.base (e k)} := by
    have hecases : e k = 2 ∨ e k = 3 := by
      rcases astraB_row_cases (e k) with h0 | h1 | h2 | h3
      · exact False.elim (hek0 h0)
      · exact False.elim (hek1 h1)
      · exact Or.inl h2
      · exact Or.inr h3
    rcases hecases with he | he <;> simp [h.shape,he]
  have hh := hother k (by simpa only [hlL] using hkj) (by simpa only [hlM] using hki)
  simpa only [Frame.R,Frame.C,hbare,value,Finset.sum_singleton] using hh

theorem Frame.cross_permutation (h : Frame) (i j : Agent)
    (hi : h.Reach 1 i) (hni : ¬ h.Reach 0 i)
    (hj : h.Reach 0 j) (_hnj : ¬ h.Reach 1 j) :
    ∃ e : Equiv.Perm Agent, i ≠ j ∧ e i = 0 ∧ e j = 1 ∧
      ∀ k, k ≠ i → k ≠ j → h.R k ≤ h.C k (e k) :=
  h.cross_permutation_left i j hi hni hj

theorem Frame.cross_permutation_right (h : Frame) (i j : Agent)
    (hi : h.Reach 1 i) (hj : h.Reach 0 j) (hnj : ¬ h.Reach 1 j) :
    ∃ e : Equiv.Perm Agent, i ≠ j ∧ e i = 0 ∧ e j = 1 ∧
      ∀ k, k ≠ i → k ≠ j → h.R k ≤ h.C k (e k) := by
  obtain ⟨L,hL,hcL,hlL⟩ := scalar_simple_path_of_reach hj
  obtain ⟨M,hM,hcM,hlM⟩ := scalar_simple_path_of_reach hi
  have hdis (k : Agent) (hk : k ∈ 0 :: L) : k ∉ 1 :: M := by
    intro hk'
    have hone := (scalar_path_reaches_member (StrictWholeEnvy h.w h.X) 1 M hcM k hk').1
    have htail := (scalar_path_reaches_member (StrictWholeEnvy h.w h.X) 0 L hcL k hk).2
    rw [hlL] at htail
    exact hnj (hone.trans htail)
  have hjL : j ∈ 0 :: L := hlL ▸ scalar_path_last_mem 0 L
  have hiM : i ∈ 1 :: M := hlM ▸ scalar_path_last_mem 1 M
  have hij : i ≠ j := by
    intro he
    exact hdis j hjL (he ▸ hiM)
  obtain ⟨e,heL,heM,hother⟩ :=
    crossed_scalar_path_permutation h.w h.X 0 1 L M hL hM hcL hcM hdis
  have hei : e i = 0 := by simpa only [hlM] using heM
  have hej : e j = 1 := by simpa only [hlL] using heL
  refine ⟨e,hij,hei,hej,?_⟩
  intro k hki hkj
  have hek0 : e k ≠ 0 := fun he => hki (e.injective (he.trans hei.symm))
  have hek1 : e k ≠ 1 := fun he => hkj (e.injective (he.trans hej.symm))
  have hbare : h.X (e k) = {h.base (e k)} := by
    have hecases : e k = 2 ∨ e k = 3 := by
      rcases astraB_row_cases (e k) with h0 | h1 | h2 | h3
      · exact False.elim (hek0 h0)
      · exact False.elim (hek1 h1)
      · exact Or.inl h2
      · exact Or.inr h3
    rcases hecases with he | he <;> simp [h.shape,he]
  have hh := hother k (by simpa only [hlL] using hkj) (by simpa only [hlM] using hki)
  simpa only [Frame.R,Frame.C,hbare,value,Finset.sum_singleton] using hh

/-- Root 0 is always exclusive from source 1, so the second source's
whole-envy path can be used even when its endpoint is reached by both
sources.  The physical output convention agrees with cross_permutation. -/
theorem Frame.root_permutation (h : Frame) (i : Agent) (hi : h.Reach 1 i) :
    ∃ e : Equiv.Perm Agent, i ≠ 0 ∧ e i = 0 ∧ e 0 = 1 ∧
      ∀ k, k ≠ i → k ≠ 0 → h.R k ≤ h.C k (e k) := by
  apply h.cross_permutation_right i 0 hi (h.reach_refl 0)
  intro hh
  exact (by decide : (1 : Agent) ≠ 0) (h.source_reach 1 0 (Or.inl rfl) hh)

theorem Frame.cross_reject_of_permutation (h : Frame) (i j : Agent)
    (e : Equiv.Perm Agent) (hij : i ≠ j) (hei : e i = 0) (hej : e j = 1)
    (hbare : ∀ k, k ≠ i → k ≠ j → h.R k ≤ h.C k (e k))
    (K L : Finset (Fin 5)) (hdis : Disjoint K L) (hsize : K.card + L.card ≤ 4)
    (hPK : h.Paid 0 K) (hPL : h.Paid 1 L)
    (higain : h.R i < h.P i 0 K) (hjgain : h.R j < h.P j 1 L) : False := by
  let W : Agent → Finset (Fin 5) := fun k => if k = i then K else if k = j then L else ∅
  have hWdis : ∀ a b, a ≠ b → Disjoint (W a) (W b) := by
    intro a b hab
    by_cases hai : a = i <;> by_cases haj : a = j <;>
      by_cases hbi : b = i <;> by_cases hbj : b = j <;>
      simp_all [W,disjoint_comm]
  have hWsize : (∑ k, (W k).card) ≤ 4 := by
    rcases astraB_row_cases i with rfl | rfl | rfl | rfl <;> rcases astraB_row_cases j with rfl | rfl | rfl | rfl <;> simp_all [W,Fin.sum_univ_four] <;> omega
  have hgains (k : Agent) : h.R k ≤ h.P k (e k) (W k) := by
    by_cases hki : k = i
    · subst k
      simpa [W,hei] using higain.le
    by_cases hkj : k = j
    · subst k
      simpa [W,hij.symm,hej] using hjgain.le
    · simpa [W,hki,hkj,Frame.P] using hbare k hki hkj
  refine h.reject e W e.bijective hWdis hWsize ?_ hgains ?_
  · intro a b
    by_cases hbi : b = i
    · subst b
      simpa [W,hei] using h.bills_mono (hPK a) (hgains a)
    by_cases hbj : b = j
    · subst b
      simpa [W,hij.symm,hej] using h.bills_mono (hPL a) (hgains a)
    · simp [W,hbi,hbj,Frame.Bills]
  · exact ⟨i,by simpa [W,hei] using higain⟩

theorem Frame.cross_reject (h : Frame) (i j : Agent)
    (hi : h.Reach 1 i) (hni : ¬ h.Reach 0 i)
    (hj : h.Reach 0 j) (hnj : ¬ h.Reach 1 j)
    (K L : Finset (Fin 5)) (hdis : Disjoint K L) (hsize : K.card + L.card ≤ 4)
    (hPK : h.Paid 0 K) (hPL : h.Paid 1 L)
    (higain : h.R i < h.P i 0 K) (hjgain : h.R j < h.P j 1 L) : False := by
  obtain ⟨e,hij,hei,hej,hbare⟩ := h.cross_permutation i j hi hni hj hnj
  exact h.cross_reject_of_permutation i j e hij hei hej hbare K L hdis hsize hPK hPL higain hjgain

theorem Frame.force_cross_quote_right_exclusive (h : Frame) (i j : Agent)
    (hi : h.Reach 1 i) (hj : h.Reach 0 j) (hnj : ¬ h.Reach 1 j)
    (K L : Finset (Fin 5)) (hdis : Disjoint K L) (hsize : K.card + L.card ≤ 4)
    (hPK : h.Paid 0 K) (hPL : h.Paid 1 L)
    (hjgain : h.R j < h.P j 1 L) : h.P i 0 K ≤ h.R i := by
  by_contra! higain
  obtain ⟨e,hij,hei,hej,hbare⟩ := h.cross_permutation_right i j hi hj hnj
  exact h.cross_reject_of_permutation i j e hij hei hej hbare K L hdis hsize hPK hPL higain hjgain

theorem Frame.force_cross_quote_left_exclusive (h : Frame) (i j : Agent)
    (hi : h.Reach 1 i) (hni : ¬ h.Reach 0 i) (hj : h.Reach 0 j)
    (K L : Finset (Fin 5)) (hdis : Disjoint K L) (hsize : K.card + L.card ≤ 4)
    (hPK : h.Paid 0 K) (hPL : h.Paid 1 L)
    (higain : h.R i < h.P i 0 K) : h.P j 1 L ≤ h.R j := by
  by_contra! hjgain
  obtain ⟨e,hij,hei,hej,hbare⟩ := h.cross_permutation_left i j hi hni hj
  exact h.cross_reject_of_permutation i j e hij hei hej hbare K L hdis hsize hPK hPL higain hjgain

theorem Frame.force_cross_quote (h : Frame) (i j : Agent)
    (hi : h.Reach 1 i) (hni : ¬ h.Reach 0 i)
    (hj : h.Reach 0 j) (hnj : ¬ h.Reach 1 j)
    (K L : Finset (Fin 5)) (hdis : Disjoint K L) (hsize : K.card + L.card ≤ 4)
    (hPK : h.Paid 0 K) (hPL : h.Paid 1 L)
    (hjgain : h.R j < h.P j 1 L) : h.P i 0 K ≤ h.R i := by
  by_contra! higain
  exact h.cross_reject i j hi hni hj hnj K L hdis hsize hPK hPL higain hjgain

theorem Frame.force_cross_quote_right (h : Frame) (i j : Agent)
    (hi : h.Reach 1 i) (hni : ¬ h.Reach 0 i)
    (hj : h.Reach 0 j) (hnj : ¬ h.Reach 1 j)
    (K L : Finset (Fin 5)) (hdis : Disjoint K L) (hsize : K.card + L.card ≤ 4)
    (hPK : h.Paid 0 K) (hPL : h.Paid 1 L)
    (higain : h.R i < h.P i 0 K) : h.P j 1 L ≤ h.R j := by
  by_contra! hjgain
  exact h.cross_reject i j hi hni hj hnj K L hdis hsize hPK hPL higain hjgain

/-- Opposite exclusive nonsource endpoints force the two direct old
arrows; a path through the other bare row would put a witness in both
source cones. -/
theorem Frame.exclusive_nonsources (h : Frame)
    (hi : ¬ h.Reach 0 2) (hj : ¬ h.Reach 1 3) :
    h.R 0 < h.C 0 3 ∧ h.R 1 < h.C 1 2 := by
  have hr02 : h.Reach 1 2 := by simpa using h.reach_other 0 2 (Or.inl rfl) hi
  have hr03 : h.Reach 0 3 := by simpa using h.reach_other 1 3 (Or.inr rfl) hj
  have h03 : StrictWholeEnvy h.w h.X 0 3 := by
    rcases two_source_reach_three (StrictWholeEnvy h.w h.X) h.source0 h.source1
      (by simp [StrictWholeEnvy]) hr03 with he | ⟨he,_⟩
    · exact he
    · exact False.elim (hi (Relation.ReflTransGen.single he))
  have h12 : StrictWholeEnvy h.w h.X 1 2 := by
    let e : Equiv.Perm Agent := Equiv.swap 0 1
    let E : Agent → Agent → Prop := fun a b => StrictWholeEnvy h.w h.X (e a) (e b)
    have hz (a : Agent) : ¬ E a 0 := by simpa [E,e] using h.source1 (e a)
    have ho (a : Agent) : ¬ E a 1 := by simpa [E,e] using h.source0 (e a)
    have hr : Relation.ReflTransGen E 0 2 := by
      apply (scalar_reach_rename_iff (StrictWholeEnvy h.w h.X) e 0 2).mpr
      simpa [Frame.Reach,e] using hr02
    rcases two_source_reach_two E hz ho (by simp [E,e,StrictWholeEnvy]) hr with he | ⟨he,_⟩
    · simpa [E,e] using he
    · have he' : StrictWholeEnvy h.w h.X 1 3 := by simpa [E,e] using he
      exact False.elim (hj (Relation.ReflTransGen.single he'))
  constructor
  · simpa [StrictWholeEnvy,Frame.R,Frame.C,h.shape,value] using h03
  · simpa [StrictWholeEnvy,Frame.R,Frame.C,h.shape,value] using h12

theorem Frame.quote_paid (h : Frame) (j : Agent) (K : Finset (Fin 5))
    (hq : h.Quote j K) : h.Paid j K :=
  fun i => h.bills_mono (h.bills_self i j K) (hq i)

theorem Frame.quote_subset (h : Frame) (j : Agent) {K L : Finset (Fin 5)}
    (hKL : K ⊆ L) (hq : h.Quote j L) : h.Quote j K :=
  fun i => (h.P_mono i j hKL).trans (hq i)

theorem Frame.append_complete (h : Frame) (s : Agent)
    (hp : OldPaidHeads h.w h.X (insert (h.low 4) (h.X s))) : h.Exit := by
  have hstate := h.maximum.state.append s (h.low 4) h.free
  have hefx := append_literalEFX_of_old_paid_heads h.w h.nonnegative h.X h.maximum.efx
    s (h.low 4) (h.free s) hp
  have hload := physicalLoad_append h.X s (h.low 4) (h.free s)
  exact ⟨appendFree h.X s (h.low 4),hstate.complete (by rw [h.maximum.load] at hload; omega),
    hefx,hstate.cores⟩

theorem Frame.append0 (h : Frame) (hp : h.Paid 0 {0,1,4}) : h.Exit := by
  apply h.append_complete 0
  have hphys : h.packet 0 {0,1,4} = insert (h.low 4) (h.X 0) := by
    ext g
    simp [Frame.packet,h.shape,or_assoc,or_left_comm,or_comm]
  simpa only [hphys] using h.paid_heads 0 {0,1,4} hp

theorem Frame.append1 (h : Frame) (hp : h.Paid 1 {2,3,4}) : h.Exit := by
  apply h.append_complete 1
  have hphys : h.packet 1 {2,3,4} = insert (h.low 4) (h.X 1) := by
    ext g
    simp [Frame.packet,h.shape,or_assoc,or_left_comm,or_comm]
  simpa only [hphys] using h.paid_heads 1 {2,3,4} hp

/-- The entrance covers every normalized physical 2+2 stock.  A bare
source appends the free good, and a unique source uses the established
restoration route; otherwise the two doubled rows are exactly the
sources.  The fixed priority in hm is never changed. -/
theorem sources_or_exit
    (w : Valuation) (B : Finset Good) (priority : Equiv.Perm Agent)
    (base : Agent → Good) (low : Fin 5 → Good) (X : Agent → Finset Good)
    (hn : Nonnegative w)
    (hpremium : ∀ i c, c ∈ B → ∀ q, q ∉ B → w i q ≤ w i c)
    (_hinventory : ScalarInventory B base low)
    (hshape : X = ![{base 0,low 0,low 1},{base 1,low 2,low 3},{base 2},{base 3}])
    (hm : ScalarLexMaximum w B priority X) :
    (∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y) ∨
      (SeedSource w X 0 ∧ SeedSource w X 1 ∧
        ∀ i, SeedSource w X i → i = 0 ∨ i = 1) := by
  classical
  have hb := hm.toCoreBoundedMaximum hn hpremium
  by_cases hbare : ∃ s, SeedSource w X s ∧ (s = 2 ∨ s = 3)
  · obtain ⟨s,hs,hwhich⟩ := hbare
    obtain ⟨q,hq⟩ := hm.state.exists_free (by rw [hm.load]; decide)
    have hsize : (X s).card = 1 := by
      rcases hwhich with rfl | rfl <;> simp [hshape]
    have hheads := scalar_bare_source_append_heads w B X hm.state hpremium s hs hsize q hq
    have hstate := hm.state.append s q hq
    have hefx := append_literalEFX_of_old_paid_heads w hn X hm.efx s q (hq s) hheads
    have hload := physicalLoad_append X s q (hq s)
    refine Or.inl ⟨appendFree X s q,hstate.complete ?_,hefx,hstate.cores⟩
    rw [hm.load] at hload
    omega
  have honly (i : Agent) (hi : SeedSource w X i) : i = 0 ∨ i = 1 := by
    rcases astraB_row_cases i with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact False.elim (hbare ⟨2,hi,Or.inl rfl⟩)
    · exact False.elim (hbare ⟨3,hi,Or.inr rfl⟩)
  by_cases hunique : ∃! s, SeedSource w X s
  · obtain ⟨Y,hY,hE,hC,_⟩ := hb.unique_source_complete hn hpremium hunique
    exact Or.inl ⟨Y,hY,hE,hC⟩
  obtain ⟨s,hs,_⟩ := hb.some_source_reaches 0
  have hz : SeedSource w X 0 := by
    by_contra hno
    have hs1 : s = 1 := (honly s hs).resolve_left (fun he => hno (he ▸ hs))
    have ho : SeedSource w X 1 := hs1 ▸ hs
    apply hunique
    refine ⟨1,ho,?_⟩
    intro i hi
    exact (honly i hi).resolve_left (fun he => hno (he ▸ hi))
  have ho : SeedSource w X 1 := by
    by_contra hno
    apply hunique
    refine ⟨0,hz,?_⟩
    intro i hi
    exact (honly i hi).resolve_right (fun he => hno (he ▸ hi))
  exact Or.inr ⟨hz,ho,honly⟩

end Pro22TwoClans.ScalarOccupancy22Pro

namespace Pro22TwoClans.ScalarOccupancy22Pro

attribute [local simp] astraB_swap_other astraB_erase_pair_right astraB_swap_010 astraB_swap_011 astraB_swap_012 astraB_swap_013 astraB_swap_030 astraB_swap_031 astraB_swap_032 astraB_swap_033 astraB_swap_120 astraB_swap_121 astraB_swap_122 astraB_swap_123 astraB_erase_closed0 astraB_erase_closed1 astraB_erase_closed2 astraB_erase_closed3 astraB_erase_closed4 astraB_erase_closed5 astraB_erase_closed6 astraB_erase_closed7 astraB_erase_closed8 astraB_erase_closed9

open EFXThirdMethod.Foundation EFXFourThird

/-- This changes names of rows and of the five low indices only.  The
physical goods themselves, including their original tie order, stay put.
The already selected priority is transported with the rows. -/
def Frame.rename (h : Frame) (e : Equiv.Perm Agent) (f : Equiv.Perm (Fin 5))
    (hsources : ∀ i : Agent, (e i = 0 ∨ e i = 1) ↔ (i = 0 ∨ i = 1))
    (hshape : (fun i => h.X (e i)) =
      ![{h.base (e 0),h.low (f 0),h.low (f 1)},
        {h.base (e 1),h.low (f 2),h.low (f 3)},
        {h.base (e 2)},{h.base (e 3)}]) : Frame where
  w := fun i g => h.w (e i) g
  B := h.B
  priority := h.priority.trans e.symm
  base := fun i => h.base (e i)
  low := fun i => h.low (f i)
  X := fun i => h.X (e i)
  nonnegative := fun i => h.nonnegative (e i)
  premium := fun i => h.premium (e i)
  inventory := (h.inventory.permute_cores e).permute_lows f
  shape := hshape
  maximum := h.maximum.reindex e
  source0 := by
    intro i he
    have he' : StrictWholeEnvy h.w h.X (e i) (e 0) := he
    rcases (hsources 0).mpr (Or.inl rfl) with h0 | h1
    · exact h.source0 (e i) (by simpa only [h0] using he')
    · exact h.source1 (e i) (by simpa only [h1] using he')
  source1 := by
    intro i he
    have he' : StrictWholeEnvy h.w h.X (e i) (e 1) := he
    rcases (hsources 1).mpr (Or.inr rfl) with h0 | h1
    · exact h.source0 (e i) (by simpa only [h0] using he')
    · exact h.source1 (e i) (by simpa only [h1] using he')
  onlySources := by
    intro i hi
    have hold : SeedSource h.w h.X (e i) := by
      intro j he
      apply hi (e.symm j)
      simpa only [StrictWholeEnvy,value,Equiv.apply_symm_apply] using he
    exact (hsources i).mp (h.onlySources (e i) hold)

theorem Frame.rename_exit (h : Frame) (e : Equiv.Perm Agent)
    (f : Equiv.Perm (Fin 5)) (hsources hshape)
    (he : (h.rename e f hsources hshape).Exit) : h.Exit :=
  unpermute_complete_scalar e he

def swapSidesRows : Equiv.Perm Agent :=
  Equiv.ofBijective (![1,0,3,2] : Agent → Agent) (by decide)

def swapSidesLows : Equiv.Perm (Fin 5) :=
  Equiv.ofBijective (![2,3,0,1,4] : Fin 5 → Fin 5) (by decide)

def Frame.swapSides (h : Frame) : Frame :=
  h.rename swapSidesRows swapSidesLows (by decide) (by
    funext i
    rcases astraB_row_cases i with rfl | rfl | rfl | rfl <;> simp [swapSidesRows,swapSidesLows,h.shape])

theorem Frame.swapSides_exit (h : Frame) (he : h.swapSides.Exit) : h.Exit :=
  unpermute_complete_scalar swapSidesRows he

def swapBareRows : Equiv.Perm Agent :=
  Equiv.ofBijective (![0,1,3,2] : Agent → Agent) (by decide)

def Frame.swapBare (h : Frame) : Frame :=
  h.rename swapBareRows (Equiv.refl _) (by decide) (by
    funext i
    rcases astraB_row_cases i with rfl | rfl | rfl | rfl <;> simp [swapBareRows,h.shape])

theorem Frame.swapBare_exit (h : Frame) (he : h.swapBare.Exit) : h.Exit :=
  unpermute_complete_scalar swapBareRows he

def swapLeftLows : Equiv.Perm (Fin 5) :=
  Equiv.ofBijective (![1,0,2,3,4] : Fin 5 → Fin 5) (by decide)

def Frame.swapLeft (h : Frame) : Frame :=
  h.rename (Equiv.refl _) swapLeftLows (by simp) (by
    funext i
    rcases astraB_row_cases i with rfl | rfl | rfl | rfl <;> simp [swapLeftLows,h.shape,Finset.pair_comm,Finset.insert_comm])

theorem Frame.swapLeft_exit (h : Frame) (he : h.swapLeft.Exit) : h.Exit := he

def swapRightLows : Equiv.Perm (Fin 5) :=
  Equiv.ofBijective (![0,1,3,2,4] : Fin 5 → Fin 5) (by decide)

def Frame.swapRight (h : Frame) : Frame :=
  h.rename (Equiv.refl _) swapRightLows (by simp) (by
    funext i
    rcases astraB_row_cases i with rfl | rfl | rfl | rfl <;> simp [swapRightLows,h.shape,Finset.pair_comm,Finset.insert_comm])

theorem Frame.swapRight_exit (h : Frame) (he : h.swapRight.Exit) : h.Exit := he

end Pro22TwoClans.ScalarOccupancy22Pro


namespace Pro22TwoClans.ScalarOccupancy22Pro

attribute [local simp] astraB_swap_other astraB_erase_pair_right astraB_swap_010 astraB_swap_011 astraB_swap_012 astraB_swap_013 astraB_swap_030 astraB_swap_031 astraB_swap_032 astraB_swap_033 astraB_swap_120 astraB_swap_121 astraB_swap_122 astraB_swap_123 astraB_erase_closed0 astraB_erase_closed1 astraB_erase_closed2 astraB_erase_closed3 astraB_erase_closed4 astraB_erase_closed5 astraB_erase_closed6 astraB_erase_closed7 astraB_erase_closed8 astraB_erase_closed9

open EFXThirdMethod.Foundation EFXFourThird

theorem Frame.native0 (h : Frame) (a : Fin 5) (ha : a = 0 ∨ a = 1) :
    h.Quote 0 {a} := by
  intro i
  exact (h.P_mono i 0 (by rcases ha with rfl | rfl <;> simp)).trans (h.old0 i)

theorem Frame.native1 (h : Frame) (a : Fin 5) (ha : a = 2 ∨ a = 3) :
    h.Quote 1 {a} := by
  intro i
  exact (h.P_mono i 1 (by rcases ha with rfl | rfl <;> simp)).trans (h.old1 i)

theorem Frame.own_raw0 (h : Frame) (i : Agent) (hi : h.Reach 0 i) :
    h.P i 0 {4} ≤ h.R i := by
  by_contra! hd
  exact h.no_own_reach 0 i (Or.inl rfl) {4} (by decide) (by decide)
    (h.one_paid 0 (Or.inl rfl) 4) hd hi

theorem Frame.own_raw1 (h : Frame) (i : Agent) (hi : h.Reach 1 i) :
    h.P i 1 {4} ≤ h.R i := by
  by_contra! hd
  exact h.no_own_reach 1 i (Or.inr rfl) {4} (by decide) (by decide)
    (h.one_paid 1 (Or.inr rfl) 4) hd hi

theorem Frame.own_mixed0 (h : Frame) (hc : h.Quote 0 {4})
    (i : Agent) (hi : h.Reach 0 i) (a : Fin 5) (ha : a = 0 ∨ a = 1) :
    h.P i 0 {a,4} ≤ h.R i := by
  by_contra! hd
  have ha4 : a ≠ 4 := by rcases ha with rfl | rfl <;> decide
  exact h.no_own_reach 0 i (Or.inl rfl) {a,4}
    (by rcases ha with rfl | rfl <;> decide) (by simp [ha4])
    (h.two_paid 0 a 4 ha4 (h.native0 a ha) hc) hd hi

theorem Frame.own_mixed1 (h : Frame) (hd : h.Quote 1 {4})
    (i : Agent) (hi : h.Reach 1 i) (a : Fin 5) (ha : a = 2 ∨ a = 3) :
    h.P i 1 {a,4} ≤ h.R i := by
  by_contra! hdebt
  have ha4 : a ≠ 4 := by rcases ha with rfl | rfl <;> decide
  exact h.no_own_reach 1 i (Or.inr rfl) {a,4}
    (by rcases ha with rfl | rfl <;> decide) (by simp [ha4])
    (h.two_paid 1 a 4 ha4 (h.native1 a ha) hd) hdebt hi

/-- Safe same-core substitutions establish the two physical comparisons
at the old source; the priority is not changed by these comparisons. -/
theorem Frame.weak_min0 (h : Frame) (hc : h.Quote 0 {4}) :
    h.L 0 4 ≤ h.L 0 0 ∧ h.L 0 4 ≤ h.L 0 1 := by
  have h0 := h.own_mixed0 hc 0 (h.reach_refl 0) 0 (Or.inl rfl)
  have h1 := h.own_mixed0 hc 0 (h.reach_refl 0) 1 (Or.inr rfl)
  have hr := h.R0
  norm_num [Frame.P] at h0 h1 hr
  constructor <;> linarith

theorem Frame.weak_min1 (h : Frame) (hd : h.Quote 1 {4}) :
    h.L 1 4 ≤ h.L 1 2 ∧ h.L 1 4 ≤ h.L 1 3 := by
  have h2 := h.own_mixed1 hd 1 (h.reach_refl 1) 2 (Or.inl rfl)
  have h3 := h.own_mixed1 hd 1 (h.reach_refl 1) 3 (Or.inr rfl)
  have hr := h.R1
  norm_num [Frame.P] at h2 h3 hr
  constructor <;> linarith

def Frame.Crossed (h : Frame) : Prop :=
  ∀ i j, StrictWholeEnvy h.w h.X i j ↔
    (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2)

theorem Frame.crossed_of_exclusive (h : Frame)
    (hi : ¬ h.Reach 0 2) (hj : ¬ h.Reach 1 3) : h.Crossed := by
  obtain ⟨h03,h12⟩ := h.exclusive_nonsources hi hj
  have e03 : StrictWholeEnvy h.w h.X 0 3 := by
    simpa [StrictWholeEnvy,Frame.R,Frame.C,h.shape,value] using h03
  have e12 : StrictWholeEnvy h.w h.X 1 2 := by
    simpa [StrictWholeEnvy,Frame.R,Frame.C,h.shape,value] using h12
  have n02 : ¬ StrictWholeEnvy h.w h.X 0 2 :=
    fun he => hi (Relation.ReflTransGen.single he)
  have n13 : ¬ StrictWholeEnvy h.w h.X 1 3 :=
    fun he => hj (Relation.ReflTransGen.single he)
  have n23 : ¬ StrictWholeEnvy h.w h.X 2 3 :=
    fun he => hj (Relation.ReflTransGen.tail (Relation.ReflTransGen.single e12) he)
  have n32 : ¬ StrictWholeEnvy h.w h.X 3 2 :=
    fun he => hi (Relation.ReflTransGen.tail (Relation.ReflTransGen.single e03) he)
  have n00 := h.source0 0
  have n10 := h.source0 1
  have n20 := h.source0 2
  have n30 := h.source0 3
  have n01 := h.source1 0
  have n11 := h.source1 1
  have n21 := h.source1 2
  have n31 := h.source1 3
  have n22 : ¬ StrictWholeEnvy h.w h.X 2 2 := lt_irrefl _
  have n33 : ¬ StrictWholeEnvy h.w h.X 3 3 := lt_irrefl _
  intro i j
  rcases astraB_row_cases i with rfl | rfl | rfl | rfl <;> rcases astraB_row_cases j with rfl | rfl | rfl | rfl <;> simp_all

theorem Frame.crossed_prices (h : Frame) (he : h.Crossed) :
    h.R 0 < h.C 0 3 ∧ h.R 1 < h.C 1 2 ∧
    h.C 0 2 ≤ h.R 0 ∧ h.C 1 3 ≤ h.R 1 ∧
    h.C 2 3 ≤ h.R 2 ∧ h.C 3 2 ≤ h.R 3 := by
  have e03 := (he 0 3).mpr (Or.inl ⟨rfl,rfl⟩)
  have e12 := (he 1 2).mpr (Or.inr ⟨rfl,rfl⟩)
  have n02 : ¬ StrictWholeEnvy h.w h.X 0 2 := by
    intro hh
    rcases (he 0 2).mp hh with hh | hh <;> (first | exact (by decide : (0 : Agent) ≠ 0) hh.1 | exact (by decide : (0 : Agent) ≠ 1) hh.1 | exact (by decide : (2 : Agent) ≠ 3) hh.2 | exact (by decide : (2 : Agent) ≠ 2) hh.2)
  have n13 : ¬ StrictWholeEnvy h.w h.X 1 3 := by
    intro hh
    rcases (he 1 3).mp hh with hh | hh <;> (first | exact (by decide : (1 : Agent) ≠ 0) hh.1 | exact (by decide : (1 : Agent) ≠ 1) hh.1 | exact (by decide : (3 : Agent) ≠ 3) hh.2 | exact (by decide : (3 : Agent) ≠ 2) hh.2)
  have n23 : ¬ StrictWholeEnvy h.w h.X 2 3 := by
    intro hh
    rcases (he 2 3).mp hh with hh | hh <;> (first | exact (by decide : (2 : Agent) ≠ 0) hh.1 | exact (by decide : (2 : Agent) ≠ 1) hh.1 | exact (by decide : (3 : Agent) ≠ 3) hh.2 | exact (by decide : (3 : Agent) ≠ 2) hh.2)
  have n32 : ¬ StrictWholeEnvy h.w h.X 3 2 := by
    intro hh
    rcases (he 3 2).mp hh with hh | hh <;> (first | exact (by decide : (3 : Agent) ≠ 0) hh.1 | exact (by decide : (3 : Agent) ≠ 1) hh.1 | exact (by decide : (2 : Agent) ≠ 3) hh.2 | exact (by decide : (2 : Agent) ≠ 2) hh.2)
  simpa [StrictWholeEnvy,Frame.R,Frame.C,h.shape,value] using
    And.intro e03 (And.intro e12 (And.intro (le_of_not_gt n02)
      (And.intro (le_of_not_gt n13) (And.intro (le_of_not_gt n23) (le_of_not_gt n32)))))

theorem Frame.crossed_reach (h : Frame) (he : h.Crossed) :
    h.Reach 1 2 ∧ ¬ h.Reach 0 2 ∧ h.Reach 0 3 ∧ ¬ h.Reach 1 3 := by
  have hi : h.Reach 1 2 := Relation.ReflTransGen.single ((he 1 2).mpr (Or.inr ⟨rfl,rfl⟩))
  have hj : h.Reach 0 3 := Relation.ReflTransGen.single ((he 0 3).mpr (Or.inl ⟨rfl,rfl⟩))
  have cone (s i : Agent) (hs : s = 0 ∨ s = 1) (hr : h.Reach s i) :
      i = s ∨ (s = 0 ∧ i = 3) ∨ (s = 1 ∧ i = 2) := by
    induction hr with
    | refl => exact Or.inl rfl
    | @tail a b _ hab ih =>
      rcases (he a b).mp hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rcases hs with rfl | rfl <;> simp_all
      · rcases hs with rfl | rfl <;> simp_all
  refine ⟨hi,?_,hj,?_⟩
  · intro hr
    have hh := cone 0 2 (Or.inl rfl) hr
    simpa using hh
  · intro hr
    have hh := cone 1 3 (Or.inr rfl) hr
    simpa using hh

end Pro22TwoClans.ScalarOccupancy22Pro


namespace Pro22TwoClans.ScalarOccupancy22Pro

attribute [local simp] astraB_swap_other astraB_erase_pair_right astraB_swap_010 astraB_swap_011 astraB_swap_012 astraB_swap_013 astraB_swap_030 astraB_swap_031 astraB_swap_032 astraB_swap_033 astraB_swap_120 astraB_swap_121 astraB_swap_122 astraB_swap_123 astraB_erase_closed0 astraB_erase_closed1 astraB_erase_closed2 astraB_erase_closed3 astraB_erase_closed4 astraB_erase_closed5 astraB_erase_closed6 astraB_erase_closed7 astraB_erase_closed8 astraB_erase_closed9

open EFXThirdMethod.Foundation EFXFourThird

/-- Two actual sets of low labels; every other assigned core stays bare. -/
def twoLoads (i j : Agent) (K L : Finset (Fin 5)) (k : Agent) : Finset (Fin 5) :=
  if k = i then K else if k = j then L else ∅

theorem twoLoads_card (i j : Agent) (hij : i ≠ j) (K L : Finset (Fin 5)) :
    (∑ k, (twoLoads i j K L k).card) = K.card + L.card := by
  classical
  have hf : ∀ k, (twoLoads i j K L k).card =
      (if k = i then K.card else 0) + (if k = j then L.card else 0) := by
    intro k
    by_cases hi : k = i
    · subst k
      simp [twoLoads,hij]
    · by_cases hj : k = j
      · subst k
        simp [twoLoads,hi]
      · simp [twoLoads,hi,hj]
  simp_rw [hf]
  simp [Finset.sum_add_distrib]

theorem twoLoads_disjoint (i j : Agent) (hij : i ≠ j)
    (K L : Finset (Fin 5)) (hKL : Disjoint K L) :
    ∀ k l, k ≠ l → Disjoint (twoLoads i j K L k) (twoLoads i j K L l) := by
  intro k l hkl
  by_cases hki : k = i <;> by_cases hkj : k = j <;>
    by_cases hli : l = i <;> by_cases hlj : l = j <;>
    simp_all [twoLoads,disjoint_comm]

/-- The numerical bills of the two nonbare packets imply the literal
physical deletion checks through `Frame.packet_heads`. -/
theorem Frame.two_heads (h : Frame) (i j c d : Agent) (hij : i ≠ j)
    (e : Equiv.Perm Agent) (hei : e i = c) (hej : e j = d)
    (K L : Finset (Fin 5))
    (hbare : ∀ k, k ≠ i → k ≠ j → h.R k ≤ h.C k (e k))
    (hijBill : h.Bills i d L (h.P i c K))
    (hjiBill : h.Bills j c K (h.P j d L))
    (hout : ∀ k, k ≠ i → k ≠ j →
      h.Bills k c K (h.R k) ∧ h.Bills k d L (h.R k)) :
    ∀ k t, h.Bills k (e t) (twoLoads i j K L t)
      (h.P k (e k) (twoLoads i j K L k)) := by
  intro k t
  by_cases hti : t = i
  · subst t
    by_cases hki : k = i
    · subst k
      simpa [twoLoads,hei] using h.bills_self i c K
    · by_cases hkj : k = j
      · subst k
        simpa [twoLoads,hei,hej,hij.symm] using hjiBill
      · simpa [twoLoads,hei,hki,hkj,Frame.P] using
          h.bills_mono (hout k hki hkj).1 (hbare k hki hkj)
  · by_cases htj : t = j
    · subst t
      by_cases hki : k = i
      · subst k
        simpa [twoLoads,hei,hej,hij,hij.symm] using hijBill
      · by_cases hkj : k = j
        · subst k
          simpa [twoLoads,hei,hej,hij.symm] using h.bills_self j d L
        · simpa [twoLoads,hej,hij.symm,hki,hkj,Frame.P] using
            h.bills_mono (hout k hki hkj).2 (hbare k hki hkj)
    · simp [twoLoads,hti,htj,Frame.Bills]

theorem Frame.two_finish (h : Frame) (i j c d : Agent) (hij : i ≠ j)
    (e : Equiv.Perm Agent) (hei : e i = c) (hej : e j = d)
    (K L : Finset (Fin 5)) (hKL : Disjoint K L)
    (hc : K.card + L.card = 5)
    (hbare : ∀ k, k ≠ i → k ≠ j → h.R k ≤ h.C k (e k))
    (hijBill : h.Bills i d L (h.P i c K))
    (hjiBill : h.Bills j c K (h.P j d L))
    (hout : ∀ k, k ≠ i → k ≠ j →
      h.Bills k c K (h.R k) ∧ h.Bills k d L (h.R k)) : h.Exit := by
  apply h.finish e (twoLoads i j K L) e.bijective
    (twoLoads_disjoint i j hij K L hKL)
  · simpa only [twoLoads_card i j hij K L] using hc
  · exact h.two_heads i j c d hij e hei hej K L hbare hijBill hjiBill hout

/-- A strict winner at the second active endpoint may fund a loss only at
the later first endpoint.  All other physical cores move with weak gains. -/
theorem Frame.two_reject_later (h : Frame) (i j c d : Agent) (hij : i ≠ j)
    (e : Equiv.Perm Agent) (hei : e i = c) (hej : e j = d)
    (K L : Finset (Fin 5)) (hKL : Disjoint K L)
    (hc : K.card + L.card ≤ 4)
    (hbare : ∀ k, k ≠ i → k ≠ j → h.R k ≤ h.C k (e k))
    (hijBill : h.Bills i d L (h.P i c K))
    (hjiBill : h.Bills j c K (h.P j d L))
    (hout : ∀ k, k ≠ i → k ≠ j →
      h.Bills k c K (h.R k) ∧ h.Bills k d L (h.R k))
    (ho : h.Before j i) (hjGain : h.R j < h.P j d L) : False := by
  apply h.reject_later e (twoLoads i j K L) e.bijective
    (twoLoads_disjoint i j hij K L hKL)
    (by simpa only [twoLoads_card i j hij K L] using hc)
    (h.two_heads i j c d hij e hei hej K L hbare hijBill hjiBill hout) j i ho
  · intro k hki
    by_cases hkj : k = j
    · subst k
      simpa [twoLoads,hej,hij.symm] using hjGain.le
    · simpa [twoLoads,hki,hkj,Frame.P] using hbare k hki hkj
  · simpa [twoLoads,hej,hij.symm] using hjGain

/-- Both active endpoints retain their receipts, and one strictly gains. -/
theorem Frame.two_reject (h : Frame) (i j c d : Agent) (hij : i ≠ j)
    (e : Equiv.Perm Agent) (hei : e i = c) (hej : e j = d)
    (K L : Finset (Fin 5)) (hKL : Disjoint K L)
    (hc : K.card + L.card ≤ 4)
    (hbare : ∀ k, k ≠ i → k ≠ j → h.R k ≤ h.C k (e k))
    (hijBill : h.Bills i d L (h.P i c K))
    (hjiBill : h.Bills j c K (h.P j d L))
    (hout : ∀ k, k ≠ i → k ≠ j →
      h.Bills k c K (h.R k) ∧ h.Bills k d L (h.R k))
    (hiGain : h.R i ≤ h.P i c K) (hjGain : h.R j ≤ h.P j d L)
    (hstrict : h.R i < h.P i c K ∨ h.R j < h.P j d L) : False := by
  apply h.reject e (twoLoads i j K L) e.bijective
    (twoLoads_disjoint i j hij K L hKL)
    (by simpa only [twoLoads_card i j hij K L] using hc)
    (h.two_heads i j c d hij e hei hej K L hbare hijBill hjiBill hout)
  · intro k
    by_cases hki : k = i
    · subst k
      simpa [twoLoads,hei] using hiGain
    · by_cases hkj : k = j
      · subst k
        simpa [twoLoads,hej,hij.symm] using hjGain
      · simpa [twoLoads,hki,hkj,Frame.P] using hbare k hki hkj
  · rcases hstrict with hi | hj
    · exact ⟨i,by simpa [twoLoads,hei] using hi⟩
    · exact ⟨j,by simpa [twoLoads,hej,hij.symm] using hj⟩

theorem Frame.swap_two_bare (h : Frame) (i j c d : Agent)
    (e : Equiv.Perm Agent) (hei : e i = c) (hej : e j = d)
    (hbare : ∀ k, k ≠ i → k ≠ j → h.R k ≤ h.C k (e k)) :
    ∀ k, k ≠ i → k ≠ j →
      h.R k ≤ h.C k ((Equiv.swap c d * e) k) := by
  intro k hki hkj
  have hkc : e k ≠ c := fun he => hki (e.injective (he.trans hei.symm))
  have hkd : e k ≠ d := fun he => hkj (e.injective (he.trans hej.symm))
  simpa [Equiv.Perm.mul_apply,Equiv.swap_apply_def,hkc,hkd] using hbare k hki hkj

theorem Frame.bills_pair_iff (h : Frame) (i j : Agent) (a b : Fin 5)
    (hab : a ≠ b) (t : ℝ) :
    h.Bills i j {a,b} t ↔ h.P i j {a} ≤ t ∧ h.P i j {b} ≤ t := by
  constructor
  · intro hh
    constructor
    · simpa [hab,hab.symm] using hh b (by simp)
    · simpa [hab,hab.symm] using hh a (by simp)
  · rintro ⟨ha,hb⟩ k hk
    rcases Finset.mem_insert.mp hk with hk | hk
    · subst k
      simpa [hab,hab.symm] using hb
    · have hk := Finset.mem_singleton.mp hk
      subst k
      simpa [hab,hab.symm] using ha

/-- Failure of a two-pad packet names an actual surviving physical low. -/
theorem Frame.failed_pair_head (h : Frame) (i j : Agent) (a b : Fin 5)
    (hab : a ≠ b) (t : ℝ) (hn : ¬ h.Bills i j {a,b} t) :
    ∃ x, (x = a ∨ x = b) ∧ t < h.P i j {x} := by
  rw [h.bills_pair_iff i j a b hab t] at hn
  by_cases ha : h.P i j {a} ≤ t
  · exact ⟨b,Or.inr rfl,lt_of_not_ge (fun hb => hn ⟨ha,hb⟩)⟩
  · exact ⟨a,Or.inl rfl,lt_of_not_ge ha⟩

theorem Frame.root_force_quote (h : Frame) (i : Agent) (hi : h.Reach 1 i)
    (K : Finset (Fin 5)) (hdis : Disjoint K {2,4})
    (hsize : K.card + ({2,4} : Finset (Fin 5)).card ≤ 4)
    (hPK : h.Paid 0 K) (hPV : h.Paid 1 {2,4})
    (hV : h.R 0 < h.P 0 1 {2,4}) : h.P i 0 K ≤ h.R i := by
  apply h.force_cross_quote_right_exclusive i 0 hi (h.reach_refl 0)
    (fun hh => by have he := h.source_reach 1 0 (Or.inl rfl) hh; norm_num at he)
    K {2,4} hdis hsize hPK hPV hV

/-- A thin failed-head cut: S receives D+c+v, I receives exactly C+x,
and each old bare core moves backwards on the old T-to-I path. -/
theorem Frame.root_thin_contradiction (h : Frame)
    (hi : h.Reach 1 2) (ho : h.Before 0 2)
    (hPV : h.Paid 1 {2,4}) (hV : h.R 0 < h.P 0 1 {2,4})
    (x : Fin 5) (hx2 : x ≠ 2) (hx4 : x ≠ 4)
    (hthin : h.P 2 1 {2,4} < h.P 2 0 {x}) : False := by
  obtain ⟨e,_,he2,he0,hbare⟩ := h.root_permutation 2 hi
  apply h.two_reject_later 2 0 0 1 (by decide) e he2 he0 {x} {2,4}
    (by simp [Finset.disjoint_left,hx2,hx4])
    (by simp) hbare
  · exact h.bills_mono (h.bills_self 2 1 {2,4}) hthin.le
  · simpa [Frame.Bills,Frame.P] using (h.raw0 0).trans hV.le
  · intro k hk2 hk0
    exact ⟨h.one_paid 0 (Or.inl rfl) x k,hPV k⟩
  · exact ho
  · exact hV

/-- The failed mixed head of C+a+b+d is one of its two actual cross heads,
provided its old native C+a+b head is paid. -/
theorem Frame.root_Q_failure (h : Frame) (i : Agent) (t : ℝ)
    (hold : h.P i 0 {0,1} ≤ t) (hn : ¬ h.Bills i 0 {0,1,3} t) :
    ∃ p : Fin 5, (p = 0 ∨ p = 1) ∧ t < h.P i 0 {3,p} := by
  by_contra! hh
  apply hn
  intro a ha
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  · simpa [Finset.pair_comm] using hh 1 (Or.inr rfl)
  · simpa [Finset.pair_comm] using hh 0 (Or.inl rfl)
  · simpa using hold

/-- The two complete five-low cuts.  They assign either S:D+c+v,
I:C+a+b+d, or S:C+a+b+d,I:D+c+v.  Every other physical core
moves backwards along the old T-to-I path. -/
theorem Frame.root_finish (h : Frame) (hi : h.Reach 1 2)
    (hPV : h.Paid 1 {2,4})
    (hQS : h.Bills 0 0 {0,1,3} (h.P 0 1 {2,4}))
    (hQothers : ∀ k, k ≠ 0 → k ≠ 2 → h.Bills k 0 {0,1,3} (h.R k)) :
    h.Exit := by
  obtain ⟨e,_,he2,he0,hbare⟩ := h.root_permutation 2 hi
  by_cases hI : h.Bills 2 1 {2,4} (h.P 2 0 {0,1,3})
  · apply h.two_finish 2 0 0 1 (by decide) e he2 he0 {0,1,3} {2,4}
      (by decide) (by decide) hbare hI hQS
    intro k hk2 hk0
    exact ⟨hQothers k hk0 hk2,hPV k⟩
  · have hIQ := h.bills_le_of_not hI
    let e' : Equiv.Perm Agent := Equiv.swap 0 1 * e
    have he'2 : e' 2 = 1 := by simp [e',Equiv.Perm.mul_apply,he2]
    have he'0 : e' 0 = 0 := by simp [e',Equiv.Perm.mul_apply,he0]
    have hbare' := h.swap_two_bare 2 0 0 1 e he2 he0 hbare
    have hQ0 : h.R 0 ≤ h.P 0 0 {0,1,3} := by
      rw [h.R0]
      exact h.P_mono 0 0 (by decide)
    apply h.two_finish 2 0 1 0 (by decide) e' he'2 he'0 {2,4} {0,1,3}
      (by decide) (by decide) hbare'
      (h.bills_mono (h.bills_self 2 0 {0,1,3}) hIQ.le)
      (h.bills_mono (hPV 0) hQ0)
    intro k hk2 hk0
    exact ⟨hPV k,hQothers k hk0 hk2⟩

/-- The earlier root's desired V must buy every actual head of Q.
Otherwise spend the failed C+d+p head, or its actual surviving low x. -/
theorem Frame.root_Q_paid_at_root (h : Frame)
    (hi : h.Reach 1 2) (ho : h.Before 0 2)
    (hPV : h.Paid 1 {2,4}) (hV : h.R 0 < h.P 0 1 {2,4})
    (hcd : h.Quote 0 {3}) : h.Bills 0 0 {0,1,3} (h.P 0 1 {2,4}) := by
  by_contra hn
  obtain ⟨p,hp,hP⟩ := h.root_Q_failure 0 (h.P 0 1 {2,4})
    ((h.old0 0).trans hV.le) hn
  have hp3 : (3 : Fin 5) ≠ p := by rcases hp with rfl | rfl <;> decide
  have hPP : h.Paid 0 {3,p} := h.two_paid 0 3 p hp3 hcd (h.native0 p hp)
  by_cases hI : h.Bills 2 0 {3,p} (h.P 2 1 {2,4})
  · obtain ⟨e,_,he2,he0,hbare⟩ := h.root_permutation 2 hi
    let e' : Equiv.Perm Agent := Equiv.swap 0 1 * e
    have he'2 : e' 2 = 1 := by simp [e',Equiv.Perm.mul_apply,he2]
    have he'0 : e' 0 = 0 := by simp [e',Equiv.Perm.mul_apply,he0]
    have hbare' := h.swap_two_bare 2 0 0 1 e he2 he0 hbare
    apply h.two_reject_later 2 0 1 0 (by decide) e' he'2 he'0 {2,4} {3,p}
      (by rcases hp with rfl | rfl <;> decide)
      (by rcases hp with rfl | rfl <;> decide) hbare' hI
      (h.bills_mono (hPV 0) (hV.trans hP).le)
    · intro k hk2 hk0
      exact ⟨hPV k,hPP k⟩
    · exact ho
    · exact hV.trans hP
  · obtain ⟨x,hx,hthin⟩ := h.failed_pair_head 2 0 3 p hp3
      (h.P 2 1 {2,4}) hI
    apply h.root_thin_contradiction hi ho hPV hV x
    · rcases hx with rfl | rfl
      · decide
      · rcases hp with rfl | rfl <;> decide
    · rcases hx with rfl | rfl
      · decide
      · rcases hp with rfl | rfl <;> decide
    · exact hthin

theorem Frame.before_total (h : Frame) (i j : Agent) (hij : i ≠ j) :
    h.Before i j ∨ h.Before j i := by
  exact lt_or_gt_of_ne (fun he => hij (h.priority.symm.injective he))

/-- Exact disjoint offmark debt.  The first trial is S:G,T:V,I:F,J:C+d.
If it cannot improve the fixed priority, T precedes S.  The remaining two
trials are S:G,T:F,I:V,J:C+d and S:V,T:F,I:C,J:G. -/
theorem Frame.root_offmark_contradiction (h : Frame)
    (hi : h.Reach 1 2) (hni : ¬ h.Reach 0 2) (ho : h.Before 0 2)
    (hPV : h.Paid 1 {2,4}) (hV : h.R 0 < h.P 0 1 {2,4})
    (hcdT : h.P 1 0 {3} ≤ h.R 1) (hnj : ¬ h.Reach 1 3)
    (hJ : h.R 3 < h.P 3 0 {3}) : False := by
  obtain ⟨h03,h12⟩ := h.exclusive_nonsources hni hnj
  let eA : Equiv.Perm Agent := Equiv.swap 0 3
  have heA1 : eA 1 = 1 := by simp [eA]
  have heA3 : eA 3 = 0 := by simp [eA]
  have hbareA : ∀ k, k ≠ 1 → k ≠ 3 → h.R k ≤ h.C k (eA k) := by
    intro k hk1 hk3
    rcases astraB_row_cases k with rfl | rfl | rfl | rfl
    · simpa [eA] using h03.le
    · exact (hk1 rfl).elim
    · simpa [eA] using le_of_eq h.R2
    · exact (hk3 rfl).elim
  have hrawT : h.C 1 0 ≤ h.P 1 1 {2,4} := by
    have hr := h.R1
    have hv := h.low_nonneg 1 4
    norm_num [Frame.P] at hcdT hr ⊢
    linarith
  have hAT : h.Bills 1 0 {3} (h.P 1 1 {2,4}) := by
    simpa [Frame.Bills,Frame.P] using hrawT
  have hAJ : h.Bills 3 1 {2,4} (h.P 3 0 {3}) :=
    h.bills_mono (hPV 3) hJ.le
  have hAheads := h.two_heads 1 3 1 0 (by decide) eA heA1 heA3
    {2,4} {3} hbareA hAT hAJ
    (fun k _ _ => ⟨hPV k,h.one_paid 0 (Or.inl rfl) 3 k⟩)
  have h10 : h.Before 1 0 := by
    rcases h.before_total 1 0 (by decide) with h10 | h01
    · exact h10
    · exfalso
      apply h.reject_later eA (twoLoads 1 3 {2,4} {3}) eA.bijective
        (twoLoads_disjoint 1 3 (by decide) {2,4} {3} (by decide))
        (by rw [twoLoads_card 1 3 (by decide)]; decide) hAheads 0 1 h01
      · intro k hk1
        rcases astraB_row_cases k with rfl | rfl | rfl | rfl
        · simpa [eA,twoLoads,Frame.P] using h03.le
        · exact (hk1 rfl).elim
        · simpa [eA,twoLoads,Frame.P] using le_of_eq h.R2
        · simpa [eA,twoLoads] using hJ.le
      · simpa [eA,twoLoads,Frame.P] using h03
  have h12order : h.Before 1 2 := lt_trans h10 ho
  by_cases hCI : h.C 2 0 ≤ h.P 2 1 {2,4}
  · let eB : Equiv.Perm Agent := Equiv.swap 0 3 * Equiv.swap 1 2
    have heB2 : eB 2 = 1 := by simp [eB,Equiv.Perm.mul_apply]
    have heB3 : eB 3 = 0 := by simp [eB,Equiv.Perm.mul_apply]
    have hbareB : ∀ k, k ≠ 2 → k ≠ 3 → h.R k ≤ h.C k (eB k) := by
      intro k hk2 hk3
      rcases astraB_row_cases k with rfl | rfl | rfl | rfl
      · simpa [eB,Equiv.Perm.mul_apply] using h03.le
      · simpa [eB,Equiv.Perm.mul_apply] using h12.le
      · exact (hk2 rfl).elim
      · exact (hk3 rfl).elim
    have hBI : h.Bills 2 0 {3} (h.P 2 1 {2,4}) := by
      simpa [Frame.Bills,Frame.P] using hCI
    have hBheads := h.two_heads 2 3 1 0 (by decide) eB heB2 heB3
      {2,4} {3} hbareB hBI hAJ
      (fun k _ _ => ⟨hPV k,h.one_paid 0 (Or.inl rfl) 3 k⟩)
    apply h.reject_later eB (twoLoads 2 3 {2,4} {3}) eB.bijective
      (twoLoads_disjoint 2 3 (by decide) {2,4} {3} (by decide))
      (by rw [twoLoads_card 2 3 (by decide)]; decide) hBheads 1 2 h12order
    · intro k hk2
      rcases astraB_row_cases k with rfl | rfl | rfl | rfl
      · simpa [eB,Equiv.Perm.mul_apply,twoLoads,Frame.P] using h03.le
      · simpa [eB,Equiv.Perm.mul_apply,twoLoads,Frame.P] using h12.le
      · exact (hk2 rfl).elim
      · simpa [eB,Equiv.Perm.mul_apply,twoLoads] using hJ.le
    · simpa [eB,Equiv.Perm.mul_apply,twoLoads,Frame.P] using h12
  · have hIC : h.P 2 1 {2,4} < h.C 2 0 := lt_of_not_ge hCI
    obtain ⟨e,_,he2,he0,hbare⟩ := h.root_permutation 2 hi
    apply h.two_reject_later 2 0 0 1 (by decide) e he2 he0 ∅ {2,4}
      (by simp) (by decide) hbare
    · simpa [Frame.P] using h.bills_mono (h.bills_self 2 1 {2,4}) hIC.le
    · simp [Frame.Bills]
    · intro k hk2 hk0
      exact ⟨by simp [Frame.Bills],hPV k⟩
    · exact ho
    · exact hV

/-- The only outside failure of Q is at the other bare row J.  Spend
J's actual C+d+p head, or the actual one-pad C+x head at I. -/
theorem Frame.root_Q_debt_contradiction (h : Frame)
    (hi : h.Reach 1 2) (hni : ¬ h.Reach 0 2) (ho : h.Before 0 2)
    (hPV : h.Paid 1 {2,4}) (hV : h.R 0 < h.P 0 1 {2,4})
    (hcd : h.Quote 0 {3})
    (hQonT : ∀ k, h.Reach 1 k → h.Bills k 0 {0,1,3} (h.R k))
    (hJ : ¬ h.Bills 3 0 {0,1,3} (h.R 3)) : False := by
  have hnj : ¬ h.Reach 1 3 := fun hh => hJ (hQonT 3 hh)
  obtain ⟨h03,h12⟩ := h.exclusive_nonsources hni hnj
  obtain ⟨p,hp,hP⟩ := h.root_Q_failure 3 (h.R 3) (h.old0 3) hJ
  have hp3 : (3 : Fin 5) ≠ p := by rcases hp with rfl | rfl <;> decide
  have hPP : h.Paid 0 {3,p} := h.two_paid 0 3 p hp3 hcd (h.native0 p hp)
  by_cases hI : h.Bills 2 0 {3,p} (h.P 2 1 {2,4})
  · let e : Equiv.Perm Agent := Equiv.swap 0 3 * Equiv.swap 1 2
    have he2 : e 2 = 1 := by simp [e,Equiv.Perm.mul_apply]
    have he3 : e 3 = 0 := by simp [e,Equiv.Perm.mul_apply]
    have hbare : ∀ k, k ≠ 2 → k ≠ 3 → h.R k ≤ h.C k (e k) := by
      intro k hk2 hk3
      rcases astraB_row_cases k with rfl | rfl | rfl | rfl
      · simpa [e,Equiv.Perm.mul_apply] using h03.le
      · simpa [e,Equiv.Perm.mul_apply] using h12.le
      · exact (hk2 rfl).elim
      · exact (hk3 rfl).elim
    have hJBill : h.Bills 3 1 {2,4} (h.P 3 0 {3,p}) :=
      h.bills_mono (hPV 3) hP.le
    have hheads := h.two_heads 2 3 1 0 (by decide) e he2 he3
      {2,4} {3,p} hbare hI hJBill (fun k _ _ => ⟨hPV k,hPP k⟩)
    apply h.reject_later e (twoLoads 2 3 {2,4} {3,p}) e.bijective
      (twoLoads_disjoint 2 3 (by decide) {2,4} {3,p}
        (by rcases hp with rfl | rfl <;> decide))
      (by rw [twoLoads_card 2 3 (by decide)]; rcases hp with rfl | rfl <;> decide)
      hheads 0 2 ho
    · intro k hk2
      rcases astraB_row_cases k with rfl | rfl | rfl | rfl
      · simpa [e,Equiv.Perm.mul_apply,twoLoads,Frame.P] using h03.le
      · simpa [e,Equiv.Perm.mul_apply,twoLoads,Frame.P] using h12.le
      · exact (hk2 rfl).elim
      · simpa [e,Equiv.Perm.mul_apply,twoLoads] using hP.le
    · simpa [e,Equiv.Perm.mul_apply,twoLoads,Frame.P] using h03
  · obtain ⟨x,hx,hthin⟩ := h.failed_pair_head 2 0 3 p hp3
      (h.P 2 1 {2,4}) hI
    apply h.root_thin_contradiction hi ho hPV hV x
    · rcases hx with rfl | rfl
      · decide
      · rcases hp with rfl | rfl <;> decide
    · rcases hx with rfl | rfl
      · decide
      · rcases hp with rfl | rfl <;> decide
    · exact hthin

/-- Complete earlier-root sector.  No raw-hardness or low-peak hypothesis
is used: the actual earlier root S strictly desires D+c+v, while the
active bare I is exclusively T-reachable.  The fixed priority is inherited
from the preselected scalar maximum. -/
theorem Frame.root_complete (h : Frame)
    (hi : h.Reach 1 2) (hni : ¬ h.Reach 0 2) (ho : h.Before 0 2)
    (hd : h.Quote 1 {4}) (hV : h.R 0 < h.P 0 1 {2,4}) : h.Exit := by
  have hPV : h.Paid 1 {2,4} :=
    h.two_paid 1 2 4 (by decide) (h.native1 2 (Or.inl rfl)) hd
  have hcdS : h.P 0 0 {3} ≤ h.R 0 := by
    have hcv := h.own_raw0 0 (h.reach_refl 0)
    have hD := h.old1 0
    have hdv : h.L 0 3 < h.L 0 4 := by
      norm_num [Frame.P] at hD hV
      linarith
    norm_num [Frame.P] at hcv ⊢
    linarith
  have hcdOnT : ∀ k, h.Reach 1 k → h.P k 0 {3} ≤ h.R k := by
    intro k hk
    exact h.root_force_quote k hk {3} (by decide) (by decide)
      (h.one_paid 0 (Or.inl rfl) 3) hPV hV
  have hcd : h.Quote 0 {3} := by
    intro k
    rcases astraB_row_cases k with rfl | rfl | rfl | rfl
    · exact hcdS
    · exact hcdOnT 1 (h.reach_refl 1)
    · exact hcdOnT 2 hi
    · by_contra! hJ
      have hnj : ¬ h.Reach 1 3 := fun hr => (not_lt_of_ge (hcdOnT 3 hr)) hJ
      exact h.root_offmark_contradiction hi hni ho hPV hV
        (hcdOnT 1 (h.reach_refl 1)) hnj hJ
  have hmix0 : ∀ k, h.Reach 1 k → h.P k 0 {3,0} ≤ h.R k := by
    intro k hk
    exact h.root_force_quote k hk {3,0} (by decide) (by decide)
      (h.two_paid 0 3 0 (by decide) hcd (h.native0 0 (Or.inl rfl))) hPV hV
  have hmix1 : ∀ k, h.Reach 1 k → h.P k 0 {3,1} ≤ h.R k := by
    intro k hk
    exact h.root_force_quote k hk {3,1} (by decide) (by decide)
      (h.two_paid 0 3 1 (by decide) hcd (h.native0 1 (Or.inr rfl))) hPV hV
  have hQonT : ∀ k, h.Reach 1 k → h.Bills k 0 {0,1,3} (h.R k) := by
    intro k hk a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · simpa [Finset.pair_comm] using hmix1 k hk
    · simpa [Finset.pair_comm] using hmix0 k hk
    · simpa using h.old0 k
  have hQS := h.root_Q_paid_at_root hi ho hPV hV hcd
  have hQJ : h.Bills 3 0 {0,1,3} (h.R 3) := by
    by_contra hJ
    exact h.root_Q_debt_contradiction hi hni ho hPV hV hcd hQonT hJ
  apply h.root_finish hi hPV hQS
  intro k hk0 hk2
  rcases astraB_row_cases k with rfl | rfl | rfl | rfl
  · exact (hk0 rfl).elim
  · exact hQonT 1 (h.reach_refl 1)
  · exact (hk2 rfl).elim
  · exact hQJ

/-- Two raw free-low debts cannot coexist at the fixed priority maximum.
The earlier endpoint receives its actual core+v; the later endpoint
receives its desired core bare, with all old bare cores moved backwards. -/
theorem Frame.raw_normalization (h : Frame) : h.Quote 0 {4} ∨ h.Quote 1 {4} := by
  classical
  by_cases hc : h.Quote 0 {4}
  · exact Or.inl hc
  by_cases hd : h.Quote 1 {4}
  · exact Or.inr hd
  exfalso
  change ¬ ∀ i, h.P i 0 {4} ≤ h.R i at hc
  change ¬ ∀ j, h.P j 1 {4} ≤ h.R j at hd
  push_neg at hc hd
  obtain ⟨i,hCi⟩ := hc
  obtain ⟨j,hDj⟩ := hd
  have hni : ¬ h.Reach 0 i := h.no_own_reach 0 i (Or.inl rfl) {4}
    (by decide) (by decide) (h.one_paid 0 (Or.inl rfl) 4) hCi
  have hnj : ¬ h.Reach 1 j := h.no_own_reach 1 j (Or.inr rfl) {4}
    (by decide) (by decide) (h.one_paid 1 (Or.inr rfl) 4) hDj
  have hi : h.Reach 1 i := by simpa using h.reach_other 0 i (Or.inl rfl) hni
  have hj : h.Reach 0 j := by simpa using h.reach_other 1 j (Or.inr rfl) hnj
  obtain ⟨e,hij,hei,hej,hbare⟩ := h.cross_permutation i j hi hni hj hnj
  have hiCD : h.C i 1 < h.C i 0 := by
    have hb := h.own_raw1 i hi
    norm_num [Frame.P] at hb hCi
    linarith
  have hjDC : h.C j 0 < h.C j 1 := by
    have hb := h.own_raw0 j hj
    norm_num [Frame.P] at hb hDj
    linarith
  rcases h.before_total i j hij with ho | ho
  · apply h.two_reject_later j i 1 0 hij.symm e hej hei ∅ {4}
      (by simp) (by decide) (fun k hkj hki => hbare k hki hkj)
    · simpa [Frame.Bills,Frame.P] using hjDC.le
    · simp [Frame.Bills]
    · intro k hkj hki
      exact ⟨by simp [Frame.Bills],h.one_paid 0 (Or.inl rfl) 4 k⟩
    · exact ho
    · exact hCi
  · apply h.two_reject_later i j 0 1 hij e hei hej ∅ {4}
      (by simp) (by decide) hbare
    · simpa [Frame.Bills,Frame.P] using hiCD.le
    · simp [Frame.Bills]
    · intro k hki hkj
      exact ⟨by simp [Frame.Bills],h.one_paid 1 (Or.inr rfl) 4 k⟩
    · exact ho
    · exact hDj

/-- With C+v hard and D+v paid, the actual opposite depth-one witness
must precede the hard endpoint in the already fixed priority. -/
theorem Frame.strong_witness_before (h : Frame) (i j : Agent) (k : Fin 5)
    (hk : k = 2 ∨ k = 3) (hhard : h.R i < h.P i 0 {4})
    (hd : h.Quote 1 {4}) (hv : h.R j < h.P j 1 {k,4}) : h.Before j i := by
  have hk4 : k ≠ 4 := by rcases hk with rfl | rfl <;> decide
  have hPV : h.Paid 1 {k,4} := h.two_paid 1 k 4 hk4 (h.native1 k hk) hd
  have hni : ¬ h.Reach 0 i := h.no_own_reach 0 i (Or.inl rfl) {4}
    (by decide) (by decide) (h.one_paid 0 (Or.inl rfl) 4) hhard
  have hnj : ¬ h.Reach 1 j := h.no_own_reach 1 j (Or.inr rfl) {k,4}
    (by rcases hk with rfl | rfl <;> decide) (by simp [hk4]) hPV hv
  have hi : h.Reach 1 i := by simpa using h.reach_other 0 i (Or.inl rfl) hni
  have hj : h.Reach 0 j := by simpa using h.reach_other 1 j (Or.inr rfl) hnj
  obtain ⟨e,hij,hei,hej,hbare⟩ := h.cross_permutation i j hi hni hj hnj
  rcases h.before_total j i hij.symm with ho | ho
  · exact ho
  · exfalso
    have hCj : h.C j 0 ≤ h.P j 1 {k} := by
      have hcv := h.own_raw0 j hj
      norm_num [Frame.P,hk4] at hcv hv ⊢
      linarith
    apply h.two_reject_later j i 1 0 hij.symm e hej hei {k} {4}
      (by simp [Finset.disjoint_left,hk4]) (by simp)
      (fun q hqj hqi => hbare q hqi hqj)
    · simpa [Frame.Bills,Frame.P] using hCj
    · simpa [Frame.Bills,Frame.P] using (h.raw1 i).trans hhard.le
    · intro q hqj hqi
      exact ⟨h.one_paid 1 (Or.inr rfl) k q,h.one_paid 0 (Or.inl rfl) 4 q⟩
    · exact ho
    · exact hhard

/-- The hard C+v endpoint cannot be root T.  Give the earlier opposite
endpoint its actual D+k+v, and T the old physical C+a+b packet. -/
theorem Frame.strong_hard_not_root (h : Frame) (i j : Agent) (k : Fin 5)
    (hk : k = 2 ∨ k = 3) (hhard : h.R i < h.P i 0 {4})
    (hd : h.Quote 1 {4}) (hv : h.R j < h.P j 1 {k,4}) : i ≠ 1 := by
  intro hi1
  subst i
  have ho := h.strong_witness_before 1 j k hk hhard hd hv
  have hk4 : k ≠ 4 := by rcases hk with rfl | rfl <;> decide
  have hPV : h.Paid 1 {k,4} := h.two_paid 1 k 4 hk4 (h.native1 k hk) hd
  have hnj : ¬ h.Reach 1 j := h.no_own_reach 1 j (Or.inr rfl) {k,4}
    (by rcases hk with rfl | rfl <;> decide) (by simp [hk4]) hPV hv
  have hj : h.Reach 0 j := by simpa using h.reach_other 1 j (Or.inr rfl) hnj
  have hn1 : ¬ h.Reach 0 1 := by
    intro hh
    have he := h.source_reach 0 1 (Or.inr rfl) hh
    norm_num at he
  obtain ⟨e,h1j,he1,hej,hbare⟩ :=
    h.cross_permutation 1 j (h.reach_refl 1) hn1 hj hnj
  have hmin := h.weak_min1 hd
  have hTraw : h.Bills 1 1 {k,4} (h.C 1 0) := by
    rw [h.bills_pair_iff 1 1 k 4 hk4]
    have hr := h.R1
    rcases hk with rfl | rfl
    · norm_num [Frame.P] at hhard hr ⊢
      constructor <;> linarith [hmin.1,hmin.2]
    · norm_num [Frame.P] at hhard hr ⊢
      constructor <;> linarith [hmin.1,hmin.2]
  have hTnew : h.C 1 0 ≤ h.P 1 0 {0,1} := by
    simpa [Frame.P] using h.P_mono 1 0 (Finset.empty_subset ({0,1} : Finset (Fin 5)))
  have hCpaid : h.Paid 0 {0,1} := by
    intro q
    exact h.bills_mono (h.bills_self q 0 {0,1}) (h.old0 q)
  apply h.two_reject_later 1 j 0 1 h1j e he1 hej {0,1} {k,4}
    (by rcases hk with rfl | rfl <;> decide)
    (by rcases hk with rfl | rfl <;> decide) hbare
    (h.bills_mono hTraw hTnew) (h.bills_mono (hCpaid j) hv.le)
  · intro q hq1 hqj
    exact ⟨hCpaid q,hPV q⟩
  · exact ho
  · exact hv

end Pro22TwoClans.ScalarOccupancy22Pro


/-! Scratch fragment: the two nonsource sectors of the 2+2 occupancy.
    To be concatenated after the common Frame and two-packet helpers. -/

namespace Pro22TwoClans.ScalarOccupancy22Pro

attribute [local simp] astraB_swap_other astraB_erase_pair_right astraB_swap_010 astraB_swap_011 astraB_swap_012 astraB_swap_013 astraB_swap_030 astraB_swap_031 astraB_swap_032 astraB_swap_033 astraB_swap_120 astraB_swap_121 astraB_swap_122 astraB_swap_123 astraB_erase_closed0 astraB_erase_closed1 astraB_erase_closed2 astraB_erase_closed3 astraB_erase_closed4 astraB_erase_closed5 astraB_erase_closed6 astraB_erase_closed7 astraB_erase_closed8 astraB_erase_closed9

open EFXThirdMethod.Foundation EFXFourThird

theorem Frame.ns_bills_empty (h : Frame) (i j : Agent) (t : ℝ) :
    h.Bills i j ∅ t := by simp [Frame.Bills]

theorem Frame.ns_bills_single (h : Frame) (i j : Agent) (a : Fin 5) (t : ℝ) :
    h.Bills i j {a} t ↔ h.C i j ≤ t := by
  simp [Frame.Bills, Frame.P]

theorem Frame.ns_raw_le_pair (h : Frame) (i j : Agent) (a : Fin 5) :
    h.C i j ≤ h.P i j {a} := by
  have ha := h.low_nonneg i a
  simp [Frame.P]
  linarith

private def marketA (h : Frame) (K L : Finset (Fin 5)) (n : Fin 5) : Agent → ℝ :=
  ![h.P 0 0 K, h.C 1 2, h.P 2 3 {n}, h.P 3 1 L]

private def marketB (h : Frame) (K L : Finset (Fin 5)) (n : Fin 5) : Agent → ℝ :=
  ![h.P 0 3 {n}, h.C 1 2, h.P 2 0 K, h.P 3 1 L]

private def marketC (h : Frame) (K L : Finset (Fin 5)) (n : Fin 5) : Agent → ℝ :=
  ![h.P 0 0 K, h.C 1 2, h.P 2 1 L, h.P 3 3 {n}]

private theorem marketA_complete (h : Frame) (K L : Finset (Fin 5)) (n : Fin 5)
    (hK : K.card = 2) (hL : L.card = 2) (hKL : Disjoint K L)
    (hnK : n ∉ K) (hnL : n ∉ L)
    (hp : ∀ i, h.Bills i 0 K (marketA h K L n i))
    (hv : ∀ i, h.Bills i 1 L (marketA h K L n i))
    (hg : ∀ i, h.C i 3 ≤ marketA h K L n i) : h.Exit := by
  have hLK := hKL.symm
  apply h.finish ![0,2,3,1] ![K,∅,{n},L] (by decide)
  · intro i j hij
    rcases astraB_row_cases i with rfl | rfl | rfl | rfl <;> rcases astraB_row_cases j with rfl | rfl | rfl | rfl <;> simp_all
  · simp [Fin.sum_univ_succ, hK, hL]
  · intro i j
    have hr : h.P i (![0,2,3,1] i) (![K,∅,{n},L] i) = marketA h K L n i := by
      rcases astraB_row_cases i with rfl | rfl | rfl | rfl <;> simp [marketA, Frame.P]
    rw [hr]
    rcases astraB_row_cases j with rfl | rfl | rfl | rfl
    · exact hp i
    · exact h.ns_bills_empty i 2 _
    · exact (h.ns_bills_single i 3 n _).mpr (hg i)
    · exact hv i

private theorem marketB_complete (h : Frame) (K L : Finset (Fin 5)) (n : Fin 5)
    (hK : K.card = 2) (hL : L.card = 2) (hKL : Disjoint K L)
    (hnK : n ∉ K) (hnL : n ∉ L)
    (hp : ∀ i, h.Bills i 0 K (marketB h K L n i))
    (hv : ∀ i, h.Bills i 1 L (marketB h K L n i))
    (hg : ∀ i, h.C i 3 ≤ marketB h K L n i) : h.Exit := by
  have hLK := hKL.symm
  apply h.finish ![3,2,0,1] ![{n},∅,K,L] (by decide)
  · intro i j hij
    rcases astraB_row_cases i with rfl | rfl | rfl | rfl <;> rcases astraB_row_cases j with rfl | rfl | rfl | rfl <;> simp_all
  · simp [Fin.sum_univ_succ, hK, hL]
  · intro i j
    have hr : h.P i (![3,2,0,1] i) (![{n},∅,K,L] i) = marketB h K L n i := by
      rcases astraB_row_cases i with rfl | rfl | rfl | rfl <;> simp [marketB, Frame.P]
    rw [hr]
    rcases astraB_row_cases j with rfl | rfl | rfl | rfl
    · exact (h.ns_bills_single i 3 n _).mpr (hg i)
    · exact h.ns_bills_empty i 2 _
    · exact hp i
    · exact hv i

private theorem marketC_complete (h : Frame) (K L : Finset (Fin 5)) (n : Fin 5)
    (hK : K.card = 2) (hL : L.card = 2) (hKL : Disjoint K L)
    (hnK : n ∉ K) (hnL : n ∉ L)
    (hp : ∀ i, h.Bills i 0 K (marketC h K L n i))
    (hv : ∀ i, h.Bills i 1 L (marketC h K L n i))
    (hg : ∀ i, h.C i 3 ≤ marketC h K L n i) : h.Exit := by
  have hLK := hKL.symm
  apply h.finish ![0,2,1,3] ![K,∅,L,{n}] (by decide)
  · intro i j hij
    rcases astraB_row_cases i with rfl | rfl | rfl | rfl <;> rcases astraB_row_cases j with rfl | rfl | rfl | rfl <;> simp_all
  · simp [Fin.sum_univ_succ, hK, hL]
  · intro i j
    have hr : h.P i (![0,2,1,3] i) (![K,∅,L,{n}] i) = marketC h K L n i := by
      rcases astraB_row_cases i with rfl | rfl | rfl | rfl <;> simp [marketC, Frame.P]
    rw [hr]
    rcases astraB_row_cases j with rfl | rfl | rfl | rfl
    · exact hp i
    · exact h.ns_bills_empty i 2 _
    · exact hv i
    · exact (h.ns_bills_single i 3 n _).mpr (hg i)

/-- Three active physical packets. Initially S owns P, J owns V, I owns G+n,
and T owns F bare. If I fails a head, I takes its greater whole P or V;
the displaced owner receives the entire physical G+n packet. -/
theorem Frame.trade_pairs (h : Frame) (K L : Finset (Fin 5)) (n : Fin 5)
    (hK : K.card = 2) (hL : L.card = 2) (hKL : Disjoint K L)
    (hnK : n ∉ K) (hnL : n ∉ L)
    (hs : h.C 0 3 < h.P 0 0 K) (hj : h.C 3 3 < h.P 3 1 L)
    (hsP : h.Bills 0 0 K (h.C 0 3)) (hsV : h.Bills 0 1 L (h.C 0 3))
    (hjP : h.Bills 3 0 K (h.C 3 3)) (hjV : h.Bills 3 1 L (h.C 3 3))
    (htP : h.Bills 1 0 K (h.C 1 2)) (htV : h.Bills 1 1 L (h.C 1 2))
    (htG : h.C 1 3 ≤ h.C 1 2) : h.Exit := by
  by_cases hpay : h.Bills 2 0 K (h.P 2 3 {n}) ∧ h.Bills 2 1 L (h.P 2 3 {n})
  · apply marketA_complete h K L n hK hL hKL hnK hnL
    · intro i
      rcases astraB_row_cases i with rfl | rfl | rfl | rfl
      · exact h.bills_self 0 0 K
      · exact htP
      · exact hpay.1
      · exact h.bills_mono hjP hj.le
    · intro i
      rcases astraB_row_cases i with rfl | rfl | rfl | rfl
      · exact h.bills_mono hsV hs.le
      · exact htV
      · exact hpay.2
      · exact h.bills_self 3 1 L
    · intro i
      rcases astraB_row_cases i with rfl | rfl | rfl | rfl
      · exact hs.le
      · exact htG
      · exact h.ns_raw_le_pair 2 3 n
      · exact hj.le
  by_cases hPV : h.P 2 1 L ≤ h.P 2 0 K
  · have hgt : h.P 2 3 {n} < h.P 2 0 K := by
      by_contra hn
      have hle := le_of_not_gt hn
      exact hpay ⟨h.bills_mono (h.bills_self 2 0 K) hle,
        h.bills_mono (h.bills_self 2 1 L) (hPV.trans hle)⟩
    apply marketB_complete h K L n hK hL hKL hnK hnL
    · intro i
      rcases astraB_row_cases i with rfl | rfl | rfl | rfl
      · exact h.bills_mono hsP (h.ns_raw_le_pair 0 3 n)
      · exact htP
      · exact h.bills_self 2 0 K
      · exact h.bills_mono hjP hj.le
    · intro i
      rcases astraB_row_cases i with rfl | rfl | rfl | rfl
      · exact h.bills_mono hsV (h.ns_raw_le_pair 0 3 n)
      · exact htV
      · exact h.bills_mono (h.bills_self 2 1 L) hPV
      · exact h.bills_self 3 1 L
    · intro i
      rcases astraB_row_cases i with rfl | rfl | rfl | rfl
      · exact h.ns_raw_le_pair 0 3 n
      · exact htG
      · exact (h.ns_raw_le_pair 2 3 n).trans hgt.le
      · exact hj.le
  · have hVP : h.P 2 0 K ≤ h.P 2 1 L := (lt_of_not_ge hPV).le
    have hgt : h.P 2 3 {n} < h.P 2 1 L := by
      by_contra hn
      have hle := le_of_not_gt hn
      exact hpay ⟨h.bills_mono (h.bills_self 2 0 K) (hVP.trans hle),
        h.bills_mono (h.bills_self 2 1 L) hle⟩
    apply marketC_complete h K L n hK hL hKL hnK hnL
    · intro i
      rcases astraB_row_cases i with rfl | rfl | rfl | rfl
      · exact h.bills_self 0 0 K
      · exact htP
      · exact h.bills_mono (h.bills_self 2 0 K) hVP
      · exact h.bills_mono hjP (h.ns_raw_le_pair 3 3 n)
    · intro i
      rcases astraB_row_cases i with rfl | rfl | rfl | rfl
      · exact h.bills_mono hsV hs.le
      · exact htV
      · exact h.bills_self 2 1 L
      · exact h.bills_mono hjV (h.ns_raw_le_pair 3 3 n)
    · intro i
      rcases astraB_row_cases i with rfl | rfl | rfl | rfl
      · exact hs.le
      · exact htG
      · exact (h.ns_raw_le_pair 2 3 n).trans hgt.le
      · exact h.ns_raw_le_pair 3 3 n

/-- Underfunded-S version of the physical trade. S keeps P in both trials;
if I fails G+n, I receives V and only J is displaced. -/
theorem Frame.trade_pairs_keep_left (h : Frame) (K L : Finset (Fin 5)) (n : Fin 5)
    (hK : K.card = 2) (hL : L.card = 2) (hKL : Disjoint K L)
    (hnK : n ∉ K) (hnL : n ∉ L)
    (hs : h.C 0 3 < h.P 0 0 K) (hj : h.C 3 3 < h.P 3 1 L)
    (hsV : h.Bills 0 1 L (h.P 0 0 K))
    (hjP : h.Bills 3 0 K (h.C 3 3)) (hjV : h.Bills 3 1 L (h.C 3 3))
    (htP : h.Bills 1 0 K (h.C 1 2)) (htV : h.Bills 1 1 L (h.C 1 2))
    (htG : h.C 1 3 ≤ h.C 1 2)
    (hiP : h.Bills 2 0 K (h.P 2 1 L)) : h.Exit := by
  by_cases hpay : h.Bills 2 0 K (h.P 2 3 {n}) ∧ h.Bills 2 1 L (h.P 2 3 {n})
  · apply marketA_complete h K L n hK hL hKL hnK hnL
    · intro i
      rcases astraB_row_cases i with rfl | rfl | rfl | rfl
      · exact h.bills_self 0 0 K
      · exact htP
      · exact hpay.1
      · exact h.bills_mono hjP hj.le
    · intro i
      rcases astraB_row_cases i with rfl | rfl | rfl | rfl
      · exact hsV
      · exact htV
      · exact hpay.2
      · exact h.bills_self 3 1 L
    · intro i
      rcases astraB_row_cases i with rfl | rfl | rfl | rfl
      · exact hs.le
      · exact htG
      · exact h.ns_raw_le_pair 2 3 n
      · exact hj.le
  · have hgt : h.P 2 3 {n} < h.P 2 1 L := by
      by_contra hn
      have hle := le_of_not_gt hn
      exact hpay ⟨h.bills_mono hiP hle,h.bills_mono (h.bills_self 2 1 L) hle⟩
    apply marketC_complete h K L n hK hL hKL hnK hnL
    · intro i
      rcases astraB_row_cases i with rfl | rfl | rfl | rfl
      · exact h.bills_self 0 0 K
      · exact htP
      · exact hiP
      · exact h.bills_mono hjP (h.ns_raw_le_pair 3 3 n)
    · intro i
      rcases astraB_row_cases i with rfl | rfl | rfl | rfl
      · exact hsV
      · exact htV
      · exact h.bills_self 2 1 L
      · exact h.bills_mono hjV (h.ns_raw_le_pair 3 3 n)
    · intro i
      rcases astraB_row_cases i with rfl | rfl | rfl | rfl
      · exact hs.le
      · exact htG
      · exact (h.ns_raw_le_pair 2 3 n).trans hgt.le
      · exact h.ns_raw_le_pair 3 3 n

/-- Ordinary old native singleheads; this uses the unenvied source whole. -/
theorem Frame.ns_native0 (h : Frame) (p : Fin 5) (hp : p = 0 ∨ p = 1) :
    h.Quote 0 {p} := by
  intro i
  exact (h.P_mono i 0 (by rcases hp with rfl | rfl <;> simp)).trans (h.old0 i)

theorem Frame.ns_native1 (h : Frame) (p : Fin 5) (hp : p = 2 ∨ p = 3) :
    h.Quote 1 {p} := by
  intro i
  exact (h.P_mono i 1 (by rcases hp with rfl | rfl <;> simp)).trans (h.old1 i)

theorem Frame.ns_on_reach (h : Frame) (s i : Agent) (hs : s = 0 ∨ s = 1)
    (K : Finset (Fin 5))
    (hsub : K ⊆ insert 4 (if s = 0 then {0,1} else {2,3}))
    (hcard : K.card ≤ 2) (hpaid : h.Paid s K) (hr : h.Reach s i) :
    h.P i s K ≤ h.R i := by
  by_contra! hd
  exact h.no_own_reach s i hs K hsub hcard hpaid hd hr

theorem Frame.ns_no_source_reach (h : Frame) (s t : Agent) (hst : s ≠ t)
    (ht : t = 0 ∨ t = 1) : ¬ h.Reach s t :=
  fun hr => hst (h.source_reach s t ht hr)

theorem Frame.ns_bare_cap (h : Frame) (i j : Agent) (hj : j = 2 ∨ j = 3)
    (hno : ¬ h.Reach i j) : h.C i j ≤ h.R i := by
  by_contra! hd
  apply hno
  apply Relation.ReflTransGen.single
  rcases hj with rfl | rfl <;>
    simpa [StrictWholeEnvy, Frame.R, Frame.C, h.shape, value] using hd

/-- All fields below are elementary witness/reach facts, constructed by
the two sector theorems. No completion or repair is postulated. -/
private structure NS (h : Frame) : Prop where
  no02 : ¬ h.Reach 0 2
  no13 : ¬ h.Reach 1 3
  freeD : h.Quote 1 {4}
  wantV : h.R 3 < h.P 3 1 {2,4}

private theorem NS.reach12 {h : Frame} (n : NS h) : h.Reach 1 2 := by
  simpa using h.reach_other 0 2 (Or.inl rfl) n.no02

private theorem NS.reach03 {h : Frame} (n : NS h) : h.Reach 0 3 := by
  simpa using h.reach_other 1 3 (Or.inr rfl) n.no13

private theorem NS.gain0 {h : Frame} (n : NS h) : h.R 0 < h.C 0 3 :=
  (h.exclusive_nonsources n.no02 n.no13).1

private theorem NS.gain1 {h : Frame} (n : NS h) : h.R 1 < h.C 1 2 :=
  (h.exclusive_nonsources n.no02 n.no13).2

private theorem NS.paidV {h : Frame} (n : NS h) : h.Paid 1 {2,4} :=
  h.two_paid 1 2 4 (by decide) (h.ns_native1 2 (Or.inl rfl)) n.freeD

private theorem NS.F_buys_G {h : Frame} (n : NS h) : h.C 1 3 ≤ h.C 1 2 :=
  (h.ns_bare_cap 1 3 (Or.inr rfl) n.no13).trans n.gain1.le

private theorem NS.crossC {h : Frame} (n : NS h)
    (K : Finset (Fin 5)) (hdis : Disjoint K {2,4})
    (hsize : K.card + ({2,4} : Finset (Fin 5)).card ≤ 4)
    (hp : h.Paid 0 K) (i : Agent) (hi : i = 1 ∨ i = 2) :
    h.P i 0 K ≤ h.R i := by
  rcases hi with rfl | rfl
  · exact h.force_cross_quote 1 3 (h.reach_refl 1)
      (h.ns_no_source_reach 0 1 (by decide) (Or.inr rfl)) n.reach03 n.no13
      K {2,4} hdis hsize hp n.paidV n.wantV
  · exact h.force_cross_quote 2 3 n.reach12 n.no02 n.reach03 n.no13
      K {2,4} hdis hsize hp n.paidV n.wantV

private theorem NS.crossD {h : Frame} (n : NS h)
    (hL : h.Paid 0 {0,4}) (hw : h.R 2 < h.P 2 0 {0,4})
    (K : Finset (Fin 5)) (hdis : Disjoint {0,4} K)
    (hsize : ({0,4} : Finset (Fin 5)).card + K.card ≤ 4)
    (hp : h.Paid 1 K) (i : Agent) (hi : i = 0 ∨ i = 3) :
    h.P i 1 K ≤ h.R i := by
  rcases hi with rfl | rfl
  · exact h.force_cross_quote_right 2 0 n.reach12 n.no02 (h.reach_refl 0)
      (h.ns_no_source_reach 1 0 (by decide) (Or.inl rfl))
      {0,4} K hdis hsize hL hp hw
  · exact h.force_cross_quote_right 2 3 n.reach12 n.no02 n.reach03 n.no13
      {0,4} K hdis hsize hL hp hw

private theorem NS.d_lt_v {h : Frame} (n : NS h) : h.L 3 3 < h.L 3 4 := by
  have ho := h.old1 3
  have hv := n.wantV
  simp [Frame.P] at ho hv
  linarith

private theorem NS.CfreeJ {h : Frame} (n : NS h) : h.P 3 0 {4} ≤ h.R 3 :=
  h.ns_on_reach 0 3 (Or.inl rfl) {4} (by decide) (by decide)
    (h.one_paid 0 (Or.inl rfl) 4) n.reach03

private theorem NS.offmarkJ {h : Frame} (n : NS h) : h.P 3 0 {3} ≤ h.R 3 := by
  have hd := n.d_lt_v
  have hc := n.CfreeJ
  simp [Frame.P] at hc ⊢
  linarith

private theorem NS.offmarkTI {h : Frame} (n : NS h) (i : Agent)
    (hi : i = 1 ∨ i = 2) : h.P i 0 {3} ≤ h.R i :=
  n.crossC {3} (by decide) (by decide) (h.one_paid 0 (Or.inl rfl) 3) i hi

/-- The two nonbare packets can be billed from the actual bare cores after
turnover, even when the smaller old receipt did not buy a new offmark. -/
theorem Frame.two_heads_at_bare (h : Frame) (i j c d : Agent) (hij : i ≠ j)
    (e : Equiv.Perm Agent) (hei : e i = c) (hej : e j = d)
    (K L : Finset (Fin 5))
    (hijBill : h.Bills i d L (h.P i c K))
    (hjiBill : h.Bills j c K (h.P j d L))
    (hout : ∀ k, k ≠ i → k ≠ j →
      h.Bills k c K (h.C k (e k)) ∧ h.Bills k d L (h.C k (e k))) :
    ∀ k t, h.Bills k (e t) (twoLoads i j K L t)
      (h.P k (e k) (twoLoads i j K L k)) := by
  intro k t
  by_cases hti : t = i
  · subst t
    by_cases hki : k = i
    · subst k
      simpa [twoLoads,hei] using h.bills_self i c K
    · by_cases hkj : k = j
      · subst k
        simpa [twoLoads,hei,hej,hij.symm] using hjiBill
      · simpa [twoLoads,hei,hki,hkj,Frame.P] using (hout k hki hkj).1
  · by_cases htj : t = j
    · subst t
      by_cases hki : k = i
      · subst k
        simpa [twoLoads,hei,hej,hij,hij.symm] using hijBill
      · by_cases hkj : k = j
        · subst k
          simpa [twoLoads,hei,hej,hij.symm] using h.bills_self j d L
        · simpa [twoLoads,hej,hij.symm,hki,hkj,Frame.P] using (hout k hki hkj).2
    · simp [twoLoads,hti,htj,Frame.Bills]

theorem Frame.two_finish_at_bare (h : Frame) (i j c d : Agent) (hij : i ≠ j)
    (e : Equiv.Perm Agent) (hei : e i = c) (hej : e j = d)
    (K L : Finset (Fin 5)) (hKL : Disjoint K L)
    (hc : K.card + L.card = 5)
    (hijBill : h.Bills i d L (h.P i c K))
    (hjiBill : h.Bills j c K (h.P j d L))
    (hout : ∀ k, k ≠ i → k ≠ j →
      h.Bills k c K (h.C k (e k)) ∧ h.Bills k d L (h.C k (e k))) : h.Exit := by
  apply h.finish e (twoLoads i j K L) e.bijective
    (twoLoads_disjoint i j hij K L hKL)
  · simpa only [twoLoads_card i j hij K L] using hc
  · exact h.two_heads_at_bare i j c d hij e hei hej K L hijBill hjiBill hout

theorem Frame.two_reject_later_at_bare (h : Frame) (i j c d : Agent) (hij : i ≠ j)
    (e : Equiv.Perm Agent) (hei : e i = c) (hej : e j = d)
    (K L : Finset (Fin 5)) (hKL : Disjoint K L)
    (hc : K.card + L.card ≤ 4)
    (hbare : ∀ k, k ≠ i → k ≠ j → h.R k ≤ h.C k (e k))
    (hijBill : h.Bills i d L (h.P i c K))
    (hjiBill : h.Bills j c K (h.P j d L))
    (hout : ∀ k, k ≠ i → k ≠ j →
      h.Bills k c K (h.C k (e k)) ∧ h.Bills k d L (h.C k (e k)))
    (ho : h.Before j i) (hjGain : h.R j < h.P j d L) : False := by
  apply h.reject_later e (twoLoads i j K L) e.bijective
    (twoLoads_disjoint i j hij K L hKL)
    (by simpa only [twoLoads_card i j hij K L] using hc)
    (h.two_heads_at_bare i j c d hij e hei hej K L hijBill hjiBill hout) j i ho
  · intro k hki
    by_cases hkj : k = j
    · subst k
      simpa [twoLoads,hej,hij.symm] using hjGain.le
    · simpa [twoLoads,hki,hkj,Frame.P] using hbare k hki hkj
  · simpa [twoLoads,hej,hij.symm] using hjGain

theorem Frame.two_reject_at_bare (h : Frame) (i j c d : Agent) (hij : i ≠ j)
    (e : Equiv.Perm Agent) (hei : e i = c) (hej : e j = d)
    (K L : Finset (Fin 5)) (hKL : Disjoint K L)
    (hc : K.card + L.card ≤ 4)
    (hbare : ∀ k, k ≠ i → k ≠ j → h.R k ≤ h.C k (e k))
    (hijBill : h.Bills i d L (h.P i c K))
    (hjiBill : h.Bills j c K (h.P j d L))
    (hout : ∀ k, k ≠ i → k ≠ j →
      h.Bills k c K (h.C k (e k)) ∧ h.Bills k d L (h.C k (e k)))
    (hiGain : h.R i ≤ h.P i c K) (hjGain : h.R j ≤ h.P j d L)
    (hstrict : h.R i < h.P i c K ∨ h.R j < h.P j d L) : False := by
  apply h.reject e (twoLoads i j K L) e.bijective
    (twoLoads_disjoint i j hij K L hKL)
    (by simpa only [twoLoads_card i j hij K L] using hc)
    (h.two_heads_at_bare i j c d hij e hei hej K L hijBill hjiBill hout)
  · intro k
    by_cases hki : k = i
    · subst k
      simpa [twoLoads,hei] using hiGain
    · by_cases hkj : k = j
      · subst k
        simpa [twoLoads,hej,hij.symm] using hjGain
      · simpa [twoLoads,hki,hkj,Frame.P] using hbare k hki hkj
  · rcases hstrict with hi | hj
    · exact ⟨i,by simpa [twoLoads,hei] using hi⟩
    · exact ⟨j,by simpa [twoLoads,hej,hij.symm] using hj⟩

theorem Frame.ns_pair_bills (h : Frame) (i j : Agent) (a b : Fin 5) (hab : a ≠ b)
    (t : ℝ) (ha : h.P i j {a} ≤ t) (hb : h.P i j {b} ≤ t) :
    h.Bills i j {a,b} t := by
  intro x hx
  rcases Finset.mem_insert.mp hx with hx | hx
  · subst x
    simpa [hab,hab.symm] using hb
  · have hx := Finset.mem_singleton.mp hx
    subst x
    simpa [hab,hab.symm] using ha

theorem Frame.ns_Q_bills (h : Frame) (i : Agent) (t : ℝ)
    (hab : h.P i 0 {0,1} ≤ t)
    (had : h.P i 0 {3,0} ≤ t) (hbd : h.P i 0 {3,1} ≤ t) :
    h.Bills i 0 {0,1,3} t := by
  simp [Frame.Bills,Frame.P] at *
  constructor
  · linarith
  constructor <;> linarith

theorem Frame.ns_Q_failure (h : Frame) (i : Agent) (t : ℝ)
    (hab : h.P i 0 {0,1} ≤ t) (hf : ¬ h.Bills i 0 {0,1,3} t) :
    ∃ p : Fin 5, (p = 0 ∨ p = 1) ∧ t < h.P i 0 {3,p} := by
  by_cases ha : h.P i 0 {3,0} ≤ t
  · by_cases hb : h.P i 0 {3,1} ≤ t
    · exact False.elim (hf (h.ns_Q_bills i t hab ha hb))
    · exact ⟨1,Or.inr rfl,lt_of_not_ge hb⟩
  · exact ⟨0,Or.inl rfl,lt_of_not_ge ha⟩

private theorem NS.thin_no_payment {h : Frame} (n : NS h) (ho : h.Before 3 2)
    (x : Fin 5) (hx : x = 0 ∨ x = 1 ∨ x = 3) :
    ¬ h.Bills 2 1 {2,4} (h.P 2 0 {x}) := by
  intro hp
  let e : Equiv.Perm Agent := Equiv.ofBijective (![3,2,0,1] : Agent → Agent) (by decide)
  apply h.two_reject_later 2 3 0 1 (by decide) e (by rfl) (by rfl)
    {x} {2,4}
  · rcases hx with rfl | rfl | rfl <;> decide
  · simp
  · intro k hk2 hk3
    rcases astraB_row_cases k with rfl | rfl | rfl | rfl
    · exact n.gain0.le
    · exact n.gain1.le
    · exact False.elim (hk2 rfl)
    · exact False.elim (hk3 rfl)
  · exact hp
  · exact h.bills_mono (h.one_paid 0 (Or.inl rfl) x 3) n.wantV.le
  · intro k _ _
    exact ⟨h.one_paid 0 (Or.inl rfl) x k,n.paidV k⟩
  · exact ho
  · exact n.wantV

private theorem NS.V_above_thin {h : Frame} (n : NS h) (ho : h.Before 3 2)
    (x : Fin 5) (hx : x = 0 ∨ x = 1 ∨ x = 3) :
    h.P 2 0 {x} < h.P 2 1 {2,4} :=
  h.bills_le_of_not (n.thin_no_payment ho x hx)

private theorem NS.V_buys_P {h : Frame} (n : NS h) (ho : h.Before 3 2)
    (p : Fin 5) (hp : p = 0 ∨ p = 1) :
    h.Bills 2 0 {3,p} (h.P 2 1 {2,4}) := by
  apply h.ns_pair_bills 2 0 3 p (by rcases hp with rfl | rfl <;> decide)
  · exact (n.V_above_thin ho 3 (Or.inr (Or.inr rfl))).le
  · have hpx : p = 0 ∨ p = 1 ∨ p = 3 := by
      rcases hp with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    exact (n.V_above_thin ho p hpx).le

private theorem NS.P_bills {h : Frame} (n : NS h) (i : Agent) (p : Fin 5)
    (hp : p = 0 ∨ p = 1) (hd : h.P i 0 {3} ≤ h.R i) :
    h.Bills i 0 {3,p} (h.R i) :=
  h.ns_pair_bills i 0 3 p (by rcases hp with rfl | rfl <;> decide)
    (h.R i) hd (h.ns_native0 p hp i)

private theorem NS.P_bills_G {h : Frame} (n : NS h) (p : Fin 5)
    (hp : p = 0 ∨ p = 1) (hd : h.P 0 0 {3} ≤ h.C 0 3) :
    h.Bills 0 0 {3,p} (h.C 0 3) :=
  h.ns_pair_bills 0 0 3 p (by rcases hp with rfl | rfl <;> decide)
    (h.C 0 3) hd ((h.ns_native0 p hp 0).trans n.gain0.le)

/-- Opposite physical crossings, with S paid from the actual moved G.
The possible loss of the old C+d bill at S is not suppressed. -/
private theorem NS.crossC_at_G {h : Frame} (n : NS h)
    (K : Finset (Fin 5)) (hdis : Disjoint K {2,4})
    (hc : K.card + ({2,4} : Finset (Fin 5)).card ≤ 4)
    (hS : h.Bills 0 0 K (h.C 0 3))
    (hother : ∀ k, k ≠ 0 → h.Bills k 0 K (h.R k))
    (i : Agent) (hi : i = 1 ∨ i = 2) : h.P i 0 K ≤ h.R i := by
  by_contra! hw
  rcases hi with rfl | rfl
  · let e : Equiv.Perm Agent := Equiv.ofBijective (![3,0,2,1] : Agent → Agent) (by decide)
    apply h.two_reject_at_bare 1 3 0 1 (by decide) e (by rfl) (by rfl) K {2,4} hdis hc
    · intro k hk1 hk3
      rcases astraB_row_cases k with rfl | rfl | rfl | rfl
      · exact n.gain0.le
      · exact False.elim (hk1 rfl)
      · exact h.R2.le
      · exact False.elim (hk3 rfl)
    · exact h.bills_mono (n.paidV 1) hw.le
    · exact h.bills_mono (hother 3 (by decide)) n.wantV.le
    · intro k hk1 hk3
      rcases astraB_row_cases k with rfl | rfl | rfl | rfl
      · exact ⟨hS,h.bills_mono (n.paidV 0) n.gain0.le⟩
      · exact False.elim (hk1 rfl)
      · exact ⟨h.bills_mono (hother 2 (by decide)) h.R2.le,
          h.bills_mono (n.paidV 2) h.R2.le⟩
      · exact False.elim (hk3 rfl)
    · exact hw.le
    · exact n.wantV.le
    · exact Or.inl hw
  · let e : Equiv.Perm Agent := Equiv.ofBijective (![3,2,0,1] : Agent → Agent) (by decide)
    apply h.two_reject_at_bare 2 3 0 1 (by decide) e (by rfl) (by rfl) K {2,4} hdis hc
    · intro k hk2 hk3
      rcases astraB_row_cases k with rfl | rfl | rfl | rfl
      · exact n.gain0.le
      · exact n.gain1.le
      · exact False.elim (hk2 rfl)
      · exact False.elim (hk3 rfl)
    · exact h.bills_mono (n.paidV 2) hw.le
    · exact h.bills_mono (hother 3 (by decide)) n.wantV.le
    · intro k hk2 hk3
      rcases astraB_row_cases k with rfl | rfl | rfl | rfl
      · exact ⟨hS,h.bills_mono (n.paidV 0) n.gain0.le⟩
      · exact ⟨h.bills_mono (hother 1 (by decide)) n.gain1.le,
          h.bills_mono (n.paidV 1) n.gain1.le⟩
      · exact False.elim (hk2 rfl)
      · exact False.elim (hk3 rfl)
    · exact hw.le
    · exact n.wantV.le
    · exact Or.inl hw

private theorem NS.strong_P_quote {h : Frame} (n : NS h)
    (hd : h.P 0 0 {3} ≤ h.C 0 3) (p : Fin 5) (hp : p = 0 ∨ p = 1)
    (i : Agent) (hi : i = 1 ∨ i = 2) : h.P i 0 {3,p} ≤ h.R i := by
  apply n.crossC_at_G {3,p}
    (by rcases hp with rfl | rfl <;> decide)
    (by rcases hp with rfl | rfl <;> decide)
    (n.P_bills_G p hp hd) ?_ i hi
  intro k hk
  rcases astraB_row_cases k with rfl | rfl | rfl | rfl
  · exact False.elim (hk rfl)
  · exact n.P_bills 1 p hp (n.offmarkTI 1 (Or.inl rfl))
  · exact n.P_bills 2 p hp (n.offmarkTI 2 (Or.inr rfl))
  · exact n.P_bills 3 p hp n.offmarkJ

private theorem NS.strong_QJ {h : Frame} (n : NS h) (ho : h.Before 3 2)
    (hd : h.P 0 0 {3} ≤ h.C 0 3) : h.Bills 3 0 {0,1,3} (h.R 3) := by
  by_contra hf
  obtain ⟨p,hp,hw⟩ := h.ns_Q_failure 3 (h.R 3) (h.old0 3) hf
  let e : Equiv.Perm Agent := Equiv.ofBijective (![3,2,1,0] : Agent → Agent) (by decide)
  apply h.two_reject_later_at_bare 2 3 1 0 (by decide) e (by rfl) (by rfl)
    {2,4} {3,p}
  · rcases hp with rfl | rfl <;> decide
  · rcases hp with rfl | rfl <;> decide
  · intro k hk2 hk3
    rcases astraB_row_cases k with rfl | rfl | rfl | rfl
    · exact n.gain0.le
    · exact n.gain1.le
    · exact False.elim (hk2 rfl)
    · exact False.elim (hk3 rfl)
  · exact n.V_buys_P ho p hp
  · exact h.bills_mono (n.paidV 3) hw.le
  · intro k hk2 hk3
    rcases astraB_row_cases k with rfl | rfl | rfl | rfl
    · exact ⟨h.bills_mono (n.paidV 0) n.gain0.le,n.P_bills_G p hp hd⟩
    · exact ⟨h.bills_mono (n.paidV 1) n.gain1.le,
        h.bills_mono (n.P_bills 1 p hp (n.offmarkTI 1 (Or.inl rfl))) n.gain1.le⟩
    · exact False.elim (hk2 rfl)
    · exact False.elim (hk3 rfl)
  · exact ho
  · exact hw

/-- The two clean complete orientations of Q=C+a+b+d and V=D+c+v.
All five lows are allocated in each orientation. -/
private theorem NS.complete_QV {h : Frame} (n : NS h)
    (hS : h.Bills 0 0 {0,1,3} (h.C 0 3))
    (hT : h.Bills 1 0 {0,1,3} (h.R 1))
    (hJ : h.Bills 3 0 {0,1,3} (h.R 3)) : h.Exit := by
  by_cases hi : h.Bills 2 1 {2,4} (h.P 2 0 {0,1,3})
  · let e : Equiv.Perm Agent := Equiv.ofBijective (![3,2,0,1] : Agent → Agent) (by decide)
    apply h.two_finish_at_bare 2 3 0 1 (by decide) e (by rfl) (by rfl)
      {0,1,3} {2,4} (by decide) (by decide) hi
    · exact h.bills_mono hJ n.wantV.le
    · intro k hk2 hk3
      rcases astraB_row_cases k with rfl | rfl | rfl | rfl
      · exact ⟨hS,h.bills_mono (n.paidV 0) n.gain0.le⟩
      · exact ⟨h.bills_mono hT n.gain1.le,h.bills_mono (n.paidV 1) n.gain1.le⟩
      · exact False.elim (hk2 rfl)
      · exact False.elim (hk3 rfl)
  · have hiv : h.P 2 0 {0,1,3} < h.P 2 1 {2,4} := h.bills_le_of_not hi
    have hs : h.R 0 ≤ h.P 0 0 {0,1,3} := by
      rw [h.R0]
      exact h.P_mono 0 0 (by decide)
    let e : Equiv.Perm Agent := Equiv.ofBijective (![0,2,1,3] : Agent → Agent) (by decide)
    apply h.two_finish_at_bare 0 2 0 1 (by decide) e (by rfl) (by rfl)
      {0,1,3} {2,4} (by decide) (by decide)
    · exact h.bills_mono (n.paidV 0) hs
    · exact h.bills_mono (h.bills_self 2 0 {0,1,3}) hiv.le
    · intro k hk0 hk2
      rcases astraB_row_cases k with rfl | rfl | rfl | rfl
      · exact False.elim (hk0 rfl)
      · exact ⟨h.bills_mono hT n.gain1.le,h.bills_mono (n.paidV 1) n.gain1.le⟩
      · exact False.elim (hk2 rfl)
      · exact ⟨h.bills_mono hJ h.R3.le,h.bills_mono (n.paidV 3) h.R3.le⟩

private theorem NS.paired_spend {h : Frame} (n : NS h)
    (hd : h.P 0 0 {3} ≤ h.C 0 3)
    (p : Fin 5) (hp : p = 0 ∨ p = 1) (hw : h.C 0 3 < h.P 0 0 {3,p}) :
    h.Exit := by
  let q : Fin 5 := if p = 0 then 1 else 0
  apply h.trade_pairs {3,p} {2,4} q
  · rcases hp with rfl | rfl <;> decide
  · decide
  · rcases hp with rfl | rfl <;> decide
  · rcases hp with rfl | rfl <;> simp [q]
  · rcases hp with rfl | rfl <;> simp [q]
  · exact hw
  · simpa only [h.R3] using n.wantV
  · exact n.P_bills_G p hp hd
  · exact h.bills_mono (n.paidV 0) n.gain0.le
  · exact h.bills_mono (n.P_bills 3 p hp n.offmarkJ) h.R3.le
  · exact h.bills_mono (n.paidV 3) h.R3.le
  · exact h.bills_mono (n.P_bills 1 p hp (n.offmarkTI 1 (Or.inl rfl))) n.gain1.le
  · exact h.bills_mono (n.paidV 1) n.gain1.le
  · exact n.F_buys_G

/-- Complete strong-raw 2+2 with opposite nonsource endpoints. The earlier
physical D-depth-one winner is row 3 and the later raw-C debtor is row 2.
No peak condition or bound on relative low prices is used. -/
theorem Frame.strong_both_nonsource (h : Frame)
    (hD : h.Quote 1 {4}) (hI : h.R 2 < h.P 2 0 {4})
    (hJ : h.R 3 < h.P 3 1 {2,4}) (ho : h.Before 3 2) : h.Exit := by
  have hpV : h.Paid 1 {2,4} :=
    h.two_paid 1 2 4 (by decide) (h.ns_native1 2 (Or.inl rfl)) hD
  have n : NS h :=
    ⟨h.no_own_reach 0 2 (Or.inl rfl) {4} (by decide) (by decide)
        (h.one_paid 0 (Or.inl rfl) 4) hI,
      h.no_own_reach 1 3 (Or.inr rfl) {2,4} (by decide) (by decide) hpV hJ,
      hD,hJ⟩
  by_cases hd : h.P 0 0 {3} ≤ h.C 0 3
  · have hT : h.Bills 1 0 {0,1,3} (h.R 1) :=
      h.ns_Q_bills 1 (h.R 1) (h.old0 1)
        (n.strong_P_quote hd 0 (Or.inl rfl) 1 (Or.inl rfl))
        (n.strong_P_quote hd 1 (Or.inr rfl) 1 (Or.inl rfl))
    have hJQ := n.strong_QJ ho hd
    by_cases hS : h.Bills 0 0 {0,1,3} (h.C 0 3)
    · exact n.complete_QV hS hT hJQ
    · obtain ⟨p,hp,hw⟩ := h.ns_Q_failure 0 (h.C 0 3) ((h.old0 0).trans n.gain0.le) hS
      exact n.paired_spend hd p hp hw
  · have hgt : h.C 0 3 < h.P 0 0 {3,0} :=
      (lt_of_not_ge hd).trans_le (h.P_mono 0 0 (by decide))
    apply h.trade_pairs_keep_left {3,0} {2,4} 1
      (by decide) (by decide) (by decide) (by decide) (by decide) hgt
    · simpa only [h.R3] using hJ
    · exact h.bills_mono (n.paidV 0) (n.gain0.le.trans hgt.le)
    · exact h.bills_mono (n.P_bills 3 0 (Or.inl rfl) n.offmarkJ) h.R3.le
    · exact h.bills_mono (n.paidV 3) h.R3.le
    · exact h.bills_mono (n.P_bills 1 0 (Or.inl rfl)
        (n.offmarkTI 1 (Or.inl rfl))) n.gain1.le
    · exact h.bills_mono (n.paidV 1) n.gain1.le
    · exact n.F_buys_G
    · exact n.V_buys_P ho 0 (Or.inl rfl)

/-- In the weak sector at least one cross-source offmark singleton is
universally paid. Simultaneous exceptions would be the two-low physical
improvement [C+d,D+b,F,G]. -/
theorem Frame.weak_nonsource_offmark (h : Frame)
    (hC : h.Quote 0 {4}) (hD : h.Quote 1 {4})
    (hI : h.R 2 < h.P 2 0 {0,4}) (hJ : h.R 3 < h.P 3 1 {2,4}) :
    h.Quote 0 {3} ∨ h.Quote 1 {1} := by
  have hpL : h.Paid 0 {0,4} :=
    h.two_paid 0 0 4 (by decide) (h.ns_native0 0 (Or.inl rfl)) hC
  have hpV : h.Paid 1 {2,4} :=
    h.two_paid 1 2 4 (by decide) (h.ns_native1 2 (Or.inl rfl)) hD
  have n : NS h :=
    ⟨h.no_own_reach 0 2 (Or.inl rfl) {0,4} (by decide) (by decide) hpL hI,
      h.no_own_reach 1 3 (Or.inr rfl) {2,4} (by decide) (by decide) hpV hJ,hD,hJ⟩
  have hD0 := n.crossD hpL hI {1} (by decide) (by decide)
    (h.one_paid 1 (Or.inr rfl) 1) 0 (Or.inl rfl)
  have hD3 := n.crossD hpL hI {1} (by decide) (by decide)
    (h.one_paid 1 (Or.inr rfl) 1) 3 (Or.inr rfl)
  have hD2 : h.P 2 1 {1} ≤ h.R 2 := by
    have ho := h.old0 2
    have hf := hD 2
    have hw := hI
    simp [Frame.P] at ho hf hw ⊢
    linarith
  by_cases hC0 : h.P 0 0 {3} ≤ h.R 0
  · left
    intro i
    rcases astraB_row_cases i with rfl | rfl | rfl | rfl
    · exact hC0
    · exact n.offmarkTI 1 (Or.inl rfl)
    · exact n.offmarkTI 2 (Or.inr rfl)
    · exact n.offmarkJ
  · right
    intro i
    rcases astraB_row_cases i with rfl | rfl | rfl | rfl
    · exact hD0
    · by_contra! hD1
      have hCgain := lt_of_not_ge hC0
      apply h.two_reject 0 1 0 1 (by decide) (Equiv.refl Agent) rfl rfl
        {3} {1} (by decide) (by decide)
      · intro k hk0 hk1
        rcases astraB_row_cases k with rfl | rfl | rfl | rfl
        · exact False.elim (hk0 rfl)
        · exact False.elim (hk1 rfl)
        · exact h.R2.le
        · exact h.R3.le
      · exact h.bills_mono (h.one_paid 1 (Or.inr rfl) 1 0) hCgain.le
      · exact h.bills_mono (h.one_paid 0 (Or.inl rfl) 3 1) hD1.le
      · intro k _ _
        exact ⟨h.one_paid 0 (Or.inl rfl) 3 k,h.one_paid 1 (Or.inr rfl) 1 k⟩
      · exact hCgain.le
      · exact hD1.le
      · exact Or.inl hCgain
    · exact hD2
    · exact hD3

/-- Oriented weak both-nonsource proof. The alternative offmark is handled
by transporting the same preselected priority through `swapSides`. -/
theorem Frame.weak_both_nonsource_oriented (h : Frame)
    (hC : h.Quote 0 {4}) (hD : h.Quote 1 {4})
    (hI : h.R 2 < h.P 2 0 {0,4}) (hJ : h.R 3 < h.P 3 1 {2,4})
    (hOff : h.Quote 0 {3}) : h.Exit := by
  have hpL : h.Paid 0 {0,4} :=
    h.two_paid 0 0 4 (by decide) (h.ns_native0 0 (Or.inl rfl)) hC
  have hpV : h.Paid 1 {2,4} :=
    h.two_paid 1 2 4 (by decide) (h.ns_native1 2 (Or.inl rfl)) hD
  have n : NS h :=
    ⟨h.no_own_reach 0 2 (Or.inl rfl) {0,4} (by decide) (by decide) hpL hI,
      h.no_own_reach 1 3 (Or.inr rfl) {2,4} (by decide) (by decide) hpV hJ,hD,hJ⟩
  have hP (p : Fin 5) (hp : p = 0 ∨ p = 1) : h.Paid 0 {3,p} :=
    h.two_paid 0 3 p (by rcases hp with rfl | rfl <;> decide) hOff (h.ns_native0 p hp)
  have hT : h.Bills 1 0 {0,1,3} (h.R 1) := by
    apply h.ns_Q_bills 1 (h.R 1) (h.old0 1)
    · exact n.crossC {3,0} (by decide) (by decide) (hP 0 (Or.inl rfl)) 1 (Or.inl rfl)
    · exact n.crossC {3,1} (by decide) (by decide) (hP 1 (Or.inr rfl)) 1 (Or.inl rfl)
  have hJ0 : h.P 3 0 {3,0} ≤ h.R 3 := by
    have hm := h.ns_on_reach 0 3 (Or.inl rfl) {0,4} (by decide) (by decide) hpL n.reach03
    have hd := n.d_lt_v
    simp [Frame.P] at hm ⊢
    linarith
  have hJ1 : h.P 3 0 {3,1} ≤ h.R 3 := by
    have hp1 : h.Paid 0 {1,4} :=
      h.two_paid 0 1 4 (by decide) (h.ns_native0 1 (Or.inr rfl)) hC
    have hm := h.ns_on_reach 0 3 (Or.inl rfl) {1,4} (by decide) (by decide) hp1 n.reach03
    have hd := n.d_lt_v
    simp [Frame.P] at hm ⊢
    linarith
  have hJQ : h.Bills 3 0 {0,1,3} (h.R 3) :=
    h.ns_Q_bills 3 (h.R 3) (h.old0 3) hJ0 hJ1
  by_cases hS : h.Bills 0 0 {0,1,3} (h.C 0 3)
  · exact n.complete_QV hS hT hJQ
  · obtain ⟨p,hp,hw⟩ := h.ns_Q_failure 0 (h.C 0 3) ((h.old0 0).trans n.gain0.le) hS
    exact n.paired_spend ((hOff 0).trans n.gain0.le) p hp hw

/-- Complete weak-raw 2+2 with opposite nonsource witnesses. All ordering
choices precede the maximum; this sector in fact uses only Pareto gains. -/
theorem Frame.weak_both_nonsource (h : Frame)
    (hC : h.Quote 0 {4}) (hD : h.Quote 1 {4})
    (hI : h.R 2 < h.P 2 0 {0,4}) (hJ : h.R 3 < h.P 3 1 {2,4}) : h.Exit := by
  rcases h.weak_nonsource_offmark hC hD hI hJ with hOff | hOff
  · exact h.weak_both_nonsource_oriented hC hD hI hJ hOff
  · apply h.swapSides_exit
    apply h.swapSides.weak_both_nonsource_oriented
    · intro i
      simpa [Frame.swapSides,Frame.rename,Frame.P,Frame.C,Frame.L,Frame.R,
        swapSidesRows,swapSidesLows,value] using hD (swapSidesRows i)
    · intro i
      simpa [Frame.swapSides,Frame.rename,Frame.P,Frame.C,Frame.L,Frame.R,
        swapSidesRows,swapSidesLows,value] using hC (swapSidesRows i)
    · simpa [Frame.swapSides,Frame.rename,Frame.P,Frame.C,Frame.L,Frame.R,
        swapSidesRows,swapSidesLows,value] using hJ
    · simpa [Frame.swapSides,Frame.rename,Frame.P,Frame.C,Frame.L,Frame.R,
        swapSidesRows,swapSidesLows,value] using hI
    · intro i
      simpa [Frame.swapSides,Frame.rename,Frame.P,Frame.C,Frame.L,Frame.R,
        swapSidesRows,swapSidesLows,value] using hOff (swapSidesRows i)

end Pro22TwoClans.ScalarOccupancy22Pro


namespace Pro22TwoClans.ScalarOccupancy22Pro

attribute [local simp] astraB_swap_other astraB_erase_pair_right astraB_swap_010 astraB_swap_011 astraB_swap_012 astraB_swap_013 astraB_swap_030 astraB_swap_031 astraB_swap_032 astraB_swap_033 astraB_swap_120 astraB_swap_121 astraB_swap_122 astraB_swap_123 astraB_erase_closed0 astraB_erase_closed1 astraB_erase_closed2 astraB_erase_closed3 astraB_erase_closed4 astraB_erase_closed5 astraB_erase_closed6 astraB_erase_closed7 astraB_erase_closed8 astraB_erase_closed9

open EFXThirdMethod.Foundation EFXFourThird

theorem Frame.no_reach10 (h : Frame) : ¬ h.Reach 1 0 := by
  intro hr
  have he := h.source_reach 1 0 (Or.inl rfl) hr
  exact (by decide : (1 : Agent) ≠ 0) he

theorem Frame.no_reach01 (h : Frame) : ¬ h.Reach 0 1 := by
  intro hr
  have he := h.source_reach 0 1 (Or.inr rfl) hr
  exact (by decide : (0 : Agent) ≠ 1) he

/-- The omitted D pad is physically cheaper than the free low at the
root which strictly wants the indicated D double. -/
theorem Frame.root_omitted_low (h : Frame)
    (hv : h.R 0 < h.P 0 1 {2,4}) : h.L 0 3 < h.L 0 4 := by
  have hh := h.old1 0
  norm_num [Frame.P] at hh hv
  linarith

theorem Frame.weak_root_Q (h : Frame) (hc : h.Quote 0 {4})
    (hv : h.R 0 < h.P 0 1 {2,4}) :
    h.Bills 0 0 {0,1,3} (h.R 0) := by
  obtain ⟨ha,hb⟩ := h.weak_min0 hc
  have hd := h.root_omitted_low hv
  have hr := h.R0
  intro a ha'
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha'
  rcases ha' with rfl | rfl | rfl <;>
    norm_num [Frame.P] at hr ⊢ <;> linarith

theorem Frame.root_offmark_Tcone (h : Frame) (hd : h.Quote 1 {4})
    (hv : h.R 0 < h.P 0 1 {2,4}) (i : Agent) (hi : h.Reach 1 i) :
    h.P i 0 {3} ≤ h.R i := by
  exact h.force_cross_quote_right_exclusive i 0 hi (h.reach_refl 0) h.no_reach10
    {3} {2,4} (by decide) (by decide)
    (h.one_paid 0 (Or.inl rfl) 3)
    (h.two_paid 1 2 4 (by decide) (h.native1 2 (Or.inl rfl)) hd) hv

theorem Frame.root_Q_Tcone (h : Frame) (hd : h.Quote 1 {4})
    (hv : h.R 0 < h.P 0 1 {2,4}) (hq : h.Quote 0 {3})
    (i : Agent) (hi : h.Reach 1 i) : h.Bills i 0 {0,1,3} (h.R i) := by
  have hpv := h.two_paid 1 2 4 (by decide) (h.native1 2 (Or.inl rfl)) hd
  have hqa : h.P i 0 {0,3} ≤ h.R i :=
    h.force_cross_quote_right_exclusive i 0 hi (h.reach_refl 0) h.no_reach10
      {0,3} {2,4} (by decide) (by decide)
      (h.two_paid 0 0 3 (by decide) (h.native0 0 (Or.inl rfl)) hq) hpv hv
  have hqb : h.P i 0 {1,3} ≤ h.R i :=
    h.force_cross_quote_right_exclusive i 0 hi (h.reach_refl 0) h.no_reach10
      {1,3} {2,4} (by decide) (by decide)
      (h.two_paid 0 1 3 (by decide) (h.native0 1 (Or.inr rfl)) hq) hpv hv
  intro a ha
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  · simpa using hqb
  · simpa using hqa
  · simpa using h.old0 i

/-- Both physical bare rows lie in T's old reach.  All heads of Q are
forced there by disjoint crossings against the actual root V. -/
theorem Frame.weak_root_incone (h : Frame) (hc : h.Quote 0 {4})
    (hd : h.Quote 1 {4}) (hv : h.R 0 < h.P 0 1 {2,4})
    (hi : h.Reach 1 2) (hj : h.Reach 1 3) : h.Exit := by
  have allT (i : Agent) (hne : i ≠ 0) : h.Reach 1 i := by
    rcases astraB_row_cases i with rfl | rfl | rfl | rfl
    · exact False.elim (hne rfl)
    · exact h.reach_refl 1
    · exact hi
    · exact hj
  have hq : h.Quote 0 {3} := by
    intro i
    by_cases hi0 : i = 0
    · subst i
      have hh := hc 0
      have hd' := h.root_omitted_low hv
      norm_num [Frame.P] at hh ⊢
      linarith
    · exact h.root_offmark_Tcone hd hv i (allT i hi0)
  apply h.root_finish hi
    (h.two_paid 1 2 4 (by decide) (h.native1 2 (Or.inl rfl)) hd)
    (h.bills_mono (h.weak_root_Q hc hv) hv.le)
  intro i hi0 _
  exact h.root_Q_Tcone hd hv hq i (allT i hi0)

/-- Two root vetoes are inconsistent with the priority selected before
the maximum.  This orientation assumes S is the earlier root. -/
theorem Frame.weak_roots_earlier (h : Frame) (hc : h.Quote 0 {4})
    (hd : h.Quote 1 {4}) (hS : h.R 0 < h.P 0 1 {2,4})
    (hT : h.R 1 < h.P 1 0 {0,4}) (ho : h.Before 0 1) : False := by
  have hV := h.two_paid 1 2 4 (by decide) (h.native1 2 (Or.inl rfl)) hd
  have hC : h.Paid 0 {0,1} := by
    intro i
    exact h.bills_mono (h.bills_self i 0 {0,1}) (h.old0 i)
  have hmin := h.weak_min1 hd
  have htpaid : h.Bills 1 1 {2,4} (h.P 1 0 {0,1}) := by
    have ht0 := hT
    have htR := h.R1
    have hb := h.low_nonneg 1 1
    intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;>
      norm_num [Frame.P] at ht0 htR ⊢ <;> linarith [hmin.1,hmin.2]
  let e : Agent → Agent := ![1,0,2,3]
  let K : Agent → Finset (Fin 5) := ![{2,4},{0,1},∅,∅]
  have hg (i : Agent) (hi : i ≠ 1) : h.R i ≤ h.P i (e i) (K i) := by
    rcases astraB_row_cases i with rfl | rfl | rfl | rfl
    · simpa [e,K] using hS.le
    · exact False.elim (hi rfl)
    · simpa [e,K,Frame.P] using h.R2.le
    · simpa [e,K,Frame.P] using h.R3.le
  apply h.reject_later e K (by decide) (by decide)
    (by norm_num [K,Fin.sum_univ_four]) ?_ 0 1 ho hg
    (by simpa [e,K] using hS)
  intro i j
  by_cases hi : i = 1
  · subst i
    rcases astraB_row_cases j with rfl | rfl | rfl | rfl
    · simpa [e,K] using htpaid
    · simpa [e,K] using h.bills_self 1 0 {0,1}
    · simp [e,K,Frame.Bills]
    · simp [e,K,Frame.Bills]
  · rcases astraB_row_cases j with rfl | rfl | rfl | rfl
    · simpa [e,K] using h.bills_mono (hV i) (hg i hi)
    · simpa [e,K] using h.bills_mono (hC i) (hg i hi)
    · simp [e,K,Frame.Bills]
    · simp [e,K,Frame.Bills]

/-- The exact disjoint weak-root geometry.  These are actual two-pad
vetoes, not assumptions about a future completion or repair. -/
structure WeakRoot (h : Frame) : Prop where
  weakC : h.Quote 0 {4}
  weakD : h.Quote 1 {4}
  crossed : h.Crossed
  left : h.R 2 < h.P 2 0 {0,4}
  root : h.R 0 < h.P 0 1 {2,4}

theorem WeakRoot.paidL {h : Frame} (r : WeakRoot h) : h.Paid 0 {0,4} :=
  h.two_paid 0 0 4 (by decide) (h.native0 0 (Or.inl rfl)) r.weakC

theorem WeakRoot.paidV {h : Frame} (r : WeakRoot h) : h.Paid 1 {2,4} :=
  h.two_paid 1 2 4 (by decide) (h.native1 2 (Or.inl rfl)) r.weakD

theorem WeakRoot.omittedI {h : Frame} (r : WeakRoot h) : h.L 2 1 < h.L 2 4 := by
  have ho := h.old0 2
  have hl := r.left
  norm_num [Frame.P] at ho hl
  linarith

theorem WeakRoot.Db {h : Frame} (r : WeakRoot h) (i : Agent) (hi : i ≠ 1) :
    h.P i 1 {1} ≤ h.R i := by
  obtain ⟨hrI,hnI,hrJ,hnJ⟩ := h.crossed_reach r.crossed
  by_cases hi2 : i = 2
  · subst i
    have hw := r.weakD 2
    have hb := r.omittedI
    norm_num [Frame.P] at hw ⊢
    linarith
  have hre : h.Reach 0 i := by
    rcases astraB_row_cases i with rfl | rfl | rfl | rfl
    · exact h.reach_refl 0
    · exact False.elim (hi rfl)
    · exact False.elim (hi2 rfl)
    · exact hrJ
  exact h.force_cross_quote_left_exclusive 2 i hrI hnI hre
    {0,4} {1} (by decide) (by decide) r.paidL
    (h.one_paid 1 (Or.inr rfl) 1) r.left

theorem WeakRoot.IW {h : Frame} (r : WeakRoot h) :
    h.Bills 2 1 {1,2,3} (h.R 2) := by
  have hr := (h.crossed_reach r.crossed).1
  have hc := h.own_mixed1 r.weakD 2 hr 2 (Or.inl rfl)
  have hd := h.own_mixed1 r.weakD 2 hr 3 (Or.inr rfl)
  have hb := r.omittedI
  have ho := h.old1 2
  intro a ha
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl <;>
    norm_num [Frame.P] at hc hd ho ⊢ <;> linarith

theorem WeakRoot.SW_gain {h : Frame} (r : WeakRoot h) :
    h.R 0 < h.P 0 1 {1,2,3} := by
  have hv := r.root
  have hm := (h.weak_min0 r.weakC).2
  have hd := h.low_nonneg 0 3
  norm_num [Frame.P] at hv ⊢
  linarith

theorem WeakRoot.Cd_quote {h : Frame} (r : WeakRoot h)
    (hJ : h.P 3 0 {3} ≤ h.R 3) : h.Quote 0 {3} := by
  intro i
  rcases astraB_row_cases i with rfl | rfl | rfl | rfl
  · have hw := r.weakC 0
    have hd := h.root_omitted_low r.root
    norm_num [Frame.P] at hw ⊢
    linarith
  · exact h.root_offmark_Tcone r.weakD r.root 1 (h.reach_refl 1)
  · exact h.root_offmark_Tcone r.weakD r.root 2 (h.crossed_reach r.crossed).1
  · exact hJ

/-- The complementary offmark debts are spent on the four literal
packets G+c, D+b+v, F+a, C+d.  All five low goods move explicitly. -/
theorem WeakRoot.two_offmark_exit {h : Frame} (r : WeakRoot h)
    (hT : h.C 1 2 < h.P 1 1 {1}) (hJ : h.R 3 < h.P 3 0 {3}) : h.Exit := by
  obtain ⟨hSG,hTF,hSF,hTG,hIG,hJF⟩ := h.crossed_prices r.crossed
  let e : Agent → Agent := ![3,1,2,0]
  let K : Agent → Finset (Fin 5) := ![{2},{1,4},{0},{3}]
  have hg (i : Agent) : h.R i ≤ h.P i (e i) (K i) := by
    rcases astraB_row_cases i with rfl | rfl | rfl | rfl
    · have hp := h.low_nonneg 0 2
      dsimp [e,K]
      norm_num [Frame.P]
      linarith
    · have hp := h.low_nonneg 1 4
      dsimp [e,K]
      norm_num [Frame.P] at hT ⊢
      linarith
    · have hp := h.low_nonneg 2 0
      dsimp [e,K]
      norm_num [Frame.P]
      rw [h.R2]
      linarith
    · simpa [e,K] using hJ.le
  apply h.finish e K (by decide) (by decide) (by norm_num [K,Fin.sum_univ_four])
  intro i j
  have hC := (h.raw0 i).trans (hg i)
  have hD := (h.raw1 i).trans (hg i)
  have hF : h.C i 2 ≤ h.P i (e i) (K i) := by
    rcases astraB_row_cases i with rfl | rfl | rfl | rfl
    · exact hSF.trans (hg 0)
    · have hp := h.low_nonneg 1 4
      norm_num [e,K,Frame.P] at hT ⊢
      linarith
    · have hp := h.low_nonneg 2 0
      norm_num [e,K,Frame.P]
      linarith
    · exact hJF.trans (hg 3)
  have hG : h.C i 3 ≤ h.P i (e i) (K i) := by
    rcases astraB_row_cases i with rfl | rfl | rfl | rfl
    · have hp := h.low_nonneg 0 2
      norm_num [e,K,Frame.P]
      linarith
    · exact hTG.trans (hg 1)
    · exact hIG.trans (hg 2)
    · rw [← h.R3]
      exact hg 3
  rcases astraB_row_cases j with rfl | rfl | rfl | rfl
  · simpa [e,K,Frame.Bills,Frame.P] using hG
  · by_cases hi : i = 1
    · subst i
      simpa [e,K] using h.bills_self 1 1 {1,4}
    · have hb := (r.Db i hi).trans (hg i)
      have hv := (r.weakD i).trans (hg i)
      intro a ha
      change a ∈ ({1,4} : Finset (Fin 5)) at ha
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · simpa [e,K] using hv
      · simpa [e,K] using hb
  · simpa [e,K,Frame.Bills,Frame.P] using hF
  · simpa [e,K,Frame.Bills,Frame.P] using hC

theorem WeakRoot.W_debt {h : Frame} (r : WeakRoot h) (i : Agent) (t : ℝ)
    (ho : h.P i 1 {2,3} ≤ t) (hn : ¬ h.Bills i 1 {1,2,3} t) :
    ∃ m : Fin 5, (m = 2 ∨ m = 3) ∧ t < h.P i 1 {1,m} := by
  classical
  unfold Frame.Bills at hn
  push_neg at hn
  obtain ⟨a,ha,ha'⟩ := hn
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  · have hh : t < h.P i 1 {2,3} := by simpa using ha'
    exact False.elim ((not_lt_of_ge ho) hh)
  · exact ⟨3,Or.inr rfl,by simpa using ha'⟩
  · exact ⟨2,Or.inl rfl,by simpa using ha'⟩

theorem WeakRoot.Q_debt {h : Frame} (r : WeakRoot h) (i : Agent) (t : ℝ)
    (ho : h.P i 0 {0,1} ≤ t) (hn : ¬ h.Bills i 0 {0,1,3} t) :
    ∃ p : Fin 5, (p = 0 ∨ p = 1) ∧ t < h.P i 0 {3,p} := by
  classical
  unfold Frame.Bills at hn
  push_neg at hn
  obtain ⟨a,ha,ha'⟩ := hn
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  · exact ⟨1,Or.inr rfl,by simpa [Finset.pair_comm] using ha'⟩
  · exact ⟨0,Or.inl rfl,by simpa [Finset.pair_comm] using ha'⟩
  · have hh : t < h.P i 0 {0,1} := by simpa using ha'
    exact False.elim ((not_lt_of_ge ho) hh)

theorem WeakRoot.W_finish {h : Frame} (r : WeakRoot h)
    (hT : h.Bills 1 1 {1,2,3} (h.C 1 2))
    (hJ : h.Bills 3 1 {1,2,3} (h.R 3)) : h.Exit := by
  obtain ⟨hSG,hTF,hSF,hTG,hIG,hJF⟩ := h.crossed_prices r.crossed
  let e : Agent → Agent := ![1,2,0,3]
  let K : Agent → Finset (Fin 5) := ![{1,2,3},∅,{0,4},∅]
  apply h.finish e K (by decide) (by decide) (by norm_num [K,Fin.sum_univ_four])
  intro i j
  rcases astraB_row_cases j with rfl | rfl | rfl | rfl
  · rcases astraB_row_cases i with rfl | rfl | rfl | rfl
    · simpa [e,K] using h.bills_self 0 1 {1,2,3}
    · simpa [e,K,Frame.P] using hT
    · simpa [e,K] using h.bills_mono r.IW r.left.le
    · simpa [e,K,Frame.P,h.R3] using hJ
  · simp [e,K,Frame.Bills]
  · rcases astraB_row_cases i with rfl | rfl | rfl | rfl
    · simpa [e,K] using h.bills_mono (r.paidL 0) r.SW_gain.le
    · simpa [e,K,Frame.P] using h.bills_mono (r.paidL 1) hTF.le
    · simpa [e,K] using h.bills_self 2 0 {0,4}
    · simpa [e,K,Frame.P,h.R3] using r.paidL 3
  · simp [e,K,Frame.Bills]

/-- Heads of D+b+m are paid at S,I,J by their old receipts, and at
T by its prospective physical F.  The latter is the actual cutoff. -/
theorem WeakRoot.offmark_pair_bills {h : Frame} (r : WeakRoot h)
    (hF : h.P 1 1 {1} ≤ h.C 1 2) (m : Fin 5) (hm : m = 2 ∨ m = 3)
    (i : Agent) : h.Bills i 1 {1,m} (if i = 1 then h.C i 2 else h.R i) := by
  have h1m : (1 : Fin 5) ≠ m := by rcases hm with rfl | rfl <;> decide
  have hn := h.native1 m hm i
  have hTF := (h.crossed_prices r.crossed).2.1
  have hb : h.P i 1 {1} ≤ (if i = 1 then h.C i 2 else h.R i) := by
    by_cases hi : i = 1
    · subst i
      simpa using hF
    · simpa [hi] using r.Db i hi
  have hm' : h.P i 1 {m} ≤ (if i = 1 then h.C i 2 else h.R i) := by
    by_cases hi : i = 1
    · subst i
      simpa using hn.trans hTF.le
    · simpa [hi] using hn
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl | ha
  · simpa [h1m,h1m.symm] using hm'
  · have he := Finset.mem_singleton.mp ha
    subst a
    simpa [h1m,h1m.symm] using hb

/-- A genuine J veto of W is spent as J:D+b+m; the remaining D
attachment n pads the physically moved G at S. -/
theorem WeakRoot.W_J_exit {h : Frame} (r : WeakRoot h)
    (hF : h.P 1 1 {1} ≤ h.C 1 2) (m : Fin 5) (hm : m = 2 ∨ m = 3)
    (hJ : h.R 3 < h.P 3 1 {1,m}) : h.Exit := by
  let n : Fin 5 := if m = 2 then 3 else 2
  have hn : n = 2 ∨ n = 3 := by rcases hm with rfl | rfl <;> simp [n]
  have hmn : m ≠ n := by rcases hm with rfl | rfl <;> simp [n]
  obtain ⟨hSG,hTF,hSF,hTG,hIG,hJF⟩ := h.crossed_prices r.crossed
  let e : Agent → Agent := ![3,2,0,1]
  let K : Agent → Finset (Fin 5) := ![{n},∅,{0,4},{1,m}]
  have hg (i : Agent) : h.R i ≤ h.P i (e i) (K i) := by
    rcases astraB_row_cases i with rfl | rfl | rfl | rfl
    · have hp := h.low_nonneg 0 n
      norm_num [e,K,Frame.P]
      linarith
    · simpa [e,K,Frame.P] using hTF.le
    · simpa [e,K] using r.left.le
    · simpa [e,K] using hJ.le
  have hP (i : Agent) : h.Bills i 1 {1,m} (h.P i (e i) (K i)) := by
    have hh := r.offmark_pair_bills hF m hm i
    by_cases hi : i = 1
    · subst i
      simpa [e,K,Frame.P] using hh
    · exact h.bills_mono (by simpa [hi] using hh) (hg i)
  have hG (i : Agent) : h.C i 3 ≤ h.P i (e i) (K i) := by
    rcases astraB_row_cases i with rfl | rfl | rfl | rfl
    · have hp := h.low_nonneg 0 n
      norm_num [e,K,Frame.P]
      linarith
    · exact hTG.trans (hg 1)
    · exact hIG.trans (hg 2)
    · rw [← h.R3]
      exact hg 3
  refine h.finish e K (by decide) ?_ ?_ ?_
  · intro i j hij
    rcases hm with rfl | rfl <;> rcases astraB_row_cases i with rfl | rfl | rfl | rfl <;> rcases astraB_row_cases j with rfl | rfl | rfl | rfl <;> simp_all [K,n]
  · rcases hm with rfl | rfl <;> norm_num [K,n,Fin.sum_univ_four]
  · intro i j
    rcases astraB_row_cases j with rfl | rfl | rfl | rfl
    · simpa [e,K,Frame.Bills,Frame.P] using hG i
    · simp [e,K,Frame.Bills]
    · simpa [e,K] using h.bills_mono (r.paidL i) (hg i)
    · simpa [e,K] using hP i

/-- When prospective F at T fails an actual W head, I and T are the
two strict winners over F. The reserve packet is physically F+n at J. -/
theorem WeakRoot.W_T_exit {h : Frame} (r : WeakRoot h)
    (hF : h.P 1 1 {1} ≤ h.C 1 2) (m : Fin 5) (hm : m = 2 ∨ m = 3)
    (hT : h.C 1 2 < h.P 1 1 {1,m}) : h.Exit := by
  obtain ⟨hSG,hTF,hSF,hTG,hIG,hJF⟩ := h.crossed_prices r.crossed
  have hP0 := h.bills_mono (by simpa using r.offmark_pair_bills hF m hm 0) hSG.le
  have hP1 : h.Bills 1 1 {1,m} (h.C 1 2) := by
    simpa using r.offmark_pair_bills hF m hm 1
  have hP2 : h.Bills 2 1 {1,m} (h.C 2 2) := by
    simpa [h.R2] using r.offmark_pair_bills hF m hm 2
  have hL0 := h.bills_mono (r.paidL 0) hSG.le
  have hL1 := h.bills_mono (r.paidL 1) hTF.le
  have hL2 : h.Bills 2 0 {0,4} (h.C 2 2) := by simpa [h.R2] using r.paidL 2
  have hI : h.C 2 2 < h.P 2 0 {0,4} := by simpa [h.R2] using r.left
  have hSF' : h.C 0 2 ≤ h.C 0 3 := hSF.trans hSG.le
  apply h.swapSides_exit
  rcases hm with rfl | rfl
  · apply h.swapSides.trade_pairs {3,0} {2,4} 1
      (by decide) (by decide) (by decide) (by decide) (by decide)
    all_goals
      simp only [Frame.swapSides,Frame.rename,swapSidesRows,swapSidesLows,
        Equiv.ofBijective_apply,Frame.Bills,Frame.P,Frame.C,Frame.L] at *
      norm_num at *
      first | exact hT | exact hI | exact hP1 | exact hL1 | exact hP2 |
        exact hL2 | exact hP0 | exact hL0 | exact hSF'
  · apply h.swapSides.trade_pairs {3,1} {2,4} 0
      (by decide) (by decide) (by decide) (by decide) (by decide)
    all_goals
      simp only [Frame.swapSides,Frame.rename,swapSidesRows,swapSidesLows,
        Equiv.ofBijective_apply,Frame.Bills,Frame.P,Frame.C,Frame.L] at *
      norm_num at *
      first | exact hT | exact hI | exact hP1 | exact hL1 | exact hP2 |
        exact hL2 | exact hP0 | exact hL0 | exact hSF'

theorem WeakRoot.F_paid_exit {h : Frame} (r : WeakRoot h)
    (hF : h.P 1 1 {1} ≤ h.C 1 2) : h.Exit := by
  by_cases hJ : h.Bills 3 1 {1,2,3} (h.R 3)
  · by_cases hT : h.Bills 1 1 {1,2,3} (h.C 1 2)
    · exact r.W_finish hT hJ
    · have ho := (h.old1 1).trans (h.crossed_prices r.crossed).2.1.le
      obtain ⟨m,hm,hdebt⟩ := r.W_debt 1 (h.C 1 2) ho hT
      exact r.W_T_exit hF m hm hdebt
  · obtain ⟨m,hm,hdebt⟩ := r.W_debt 3 (h.R 3) (h.old1 3) hJ
    exact r.W_J_exit hF m hm hdebt

/-- With F underfunded at T, an actual C+d+a head wanted by J is
spent in [G+c,D+b+v,F,C+d+a]. No low is left over. -/
theorem WeakRoot.last_a_exit {h : Frame} (r : WeakRoot h)
    (hF : h.C 1 2 < h.P 1 1 {1}) (hCd : h.Quote 0 {3})
    (hJ : h.R 3 < h.P 3 0 {3,0}) : h.Exit := by
  obtain ⟨hSG,hTF,hSF,hTG,hIG,hJF⟩ := h.crossed_prices r.crossed
  have hP := h.two_paid 0 3 0 (by decide) hCd (h.native0 0 (Or.inl rfl))
  let e : Agent → Agent := ![3,1,2,0]
  let K : Agent → Finset (Fin 5) := ![{2},{1,4},∅,{3,0}]
  have hg (i : Agent) : h.R i ≤ h.P i (e i) (K i) := by
    rcases astraB_row_cases i with rfl | rfl | rfl | rfl
    · have hn := h.low_nonneg 0 2
      norm_num [e,K,Frame.P]
      linarith
    · have hn := h.low_nonneg 1 4
      norm_num [e,K,Frame.P] at hF ⊢
      linarith
    · simpa [e,K,Frame.P] using h.R2.le
    · simpa [e,K] using hJ.le
  have hG (i : Agent) : h.C i 3 ≤ h.P i (e i) (K i) := by
    rcases astraB_row_cases i with rfl | rfl | rfl | rfl
    · have hn := h.low_nonneg 0 2
      norm_num [e,K,Frame.P]
      linarith
    · exact hTG.trans (hg 1)
    · exact hIG.trans (hg 2)
    · rw [← h.R3]
      exact hg 3
  apply h.finish e K (by decide) (by decide) (by norm_num [K,Fin.sum_univ_four])
  intro i j
  rcases astraB_row_cases j with rfl | rfl | rfl | rfl
  · simpa [e,K,Frame.Bills,Frame.P] using hG i
  · by_cases hi : i = 1
    · subst i
      simpa [e,K] using h.bills_self 1 1 {1,4}
    · have hb := (r.Db i hi).trans (hg i)
      have hv := (r.weakD i).trans (hg i)
      intro a ha
      change a ∈ ({1,4} : Finset (Fin 5)) at ha
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · simpa [e,K] using hv
      · simpa [e,K] using hb
  · simp [e,K,Frame.Bills]
  · simpa [e,K] using h.bills_mono (hP i) (hg i)

/-- The last weak-root mixed head C+d+b uses the original priority.
The two trials respectively use four and two lows; neither is presented
as a complete allocation. Restoration retains the earlier strict gain. -/
theorem WeakRoot.last_b_impossible {h : Frame} (r : WeakRoot h)
    (hF : h.C 1 2 < h.P 1 1 {1}) (hCd : h.Quote 0 {3})
    (hJ : h.R 3 < h.P 3 0 {3,1}) : False := by
  obtain ⟨hSG,hTF,hSF,hTG,hIG,hJF⟩ := h.crossed_prices r.crossed
  have hP := h.two_paid 0 3 1 (by decide) hCd (h.native0 1 (Or.inr rfl))
  have hQ1 := h.root_Q_Tcone r.weakD r.root hCd 1 (h.reach_refl 1)
  have hPb : h.P 1 0 {3,1} ≤ h.R 1 := by
    simpa [Finset.pair_comm] using hQ1 0 (by simp)
  have hTpay : h.Bills 1 0 {3,1} (h.P 1 1 {2,4}) := by
    have hr := h.R1
    have hc := h.low_nonneg 1 2
    have hd := h.low_nonneg 1 3
    have hv := h.low_nonneg 1 4
    intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;>
      norm_num [Frame.P] at hPb hr hF ⊢ <;> linarith
  have hJraw : h.C 3 1 < h.P 3 0 {3} := by
    have hb := r.Db 3 (by decide)
    norm_num [Frame.P] at hb hJ ⊢
    linarith
  let e : Agent → Agent := ![3,1,2,0]
  let K : Agent → Finset (Fin 5) := ![∅,{2,4},∅,{3,1}]
  have hg (i : Agent) (hi : i ≠ 1) : h.R i ≤ h.P i (e i) (K i) := by
    rcases astraB_row_cases i with rfl | rfl | rfl | rfl
    · simpa [e,K,Frame.P] using hSG.le
    · exact False.elim (hi rfl)
    · simpa [e,K,Frame.P] using h.R2.le
    · simpa [e,K] using hJ.le
  have hp : ∀ i j, h.Bills i (e j) (K j) (h.P i (e i) (K i)) := by
    intro i j
    rcases astraB_row_cases j with rfl | rfl | rfl | rfl
    · simp [e,K,Frame.Bills]
    · by_cases hi : i = 1
      · subst i
        simpa [e,K] using h.bills_self 1 1 {2,4}
      · simpa [e,K] using h.bills_mono (r.paidV i) (hg i hi)
    · simp [e,K,Frame.Bills]
    · by_cases hi : i = 1
      · subst i
        simpa [e,K] using hTpay
      · simpa [e,K] using h.bills_mono (hP i) (hg i hi)
  by_cases ho0 : h.Before 0 1
  · exact h.reject_later e K (by decide) (by decide)
      (by norm_num [K,Fin.sum_univ_four]) hp 0 1 ho0 hg
      (by simpa [e,K,Frame.P] using hSG)
  by_cases ho3 : h.Before 3 1
  · exact h.reject_later e K (by decide) (by decide)
      (by norm_num [K,Fin.sum_univ_four]) hp 3 1 ho3 hg
      (by simpa [e,K] using hJ)
  have ho13 : h.Before 1 3 := by
    have hne : h.priority.symm 1 ≠ h.priority.symm 3 :=
      fun he => (by decide : (1 : Agent) ≠ 3) (h.priority.symm.injective he)
    exact (lt_or_gt_of_ne hne).resolve_right ho3
  let M : Agent → Finset (Fin 5) := ![∅,{1},∅,{3}]
  have hgainT : h.R 1 < h.P 1 1 {1} := hTF.trans hF
  have hm (i : Agent) (hi : i ≠ 3) : h.R i ≤ h.P i (e i) (M i) := by
    rcases astraB_row_cases i with rfl | rfl | rfl | rfl
    · simpa [e,M,Frame.P] using hSG.le
    · simpa [e,M] using hgainT.le
    · simpa [e,M,Frame.P] using h.R2.le
    · exact False.elim (hi rfl)
  apply h.reject_later e M (by decide) (by decide)
    (by norm_num [M,Fin.sum_univ_four]) ?_ 1 3 ho13 hm
    (by simpa [e,M] using hgainT)
  intro i j
  have hC : h.C i 0 ≤ h.P i (e i) (M i) := by
    by_cases hi : i = 3
    · subst i
      have hn := h.low_nonneg 3 3
      norm_num [e,M,Frame.P]
      linarith
    · exact (h.raw0 i).trans (hm i hi)
  have hD : h.C i 1 ≤ h.P i (e i) (M i) := by
    by_cases hi : i = 3
    · subst i
      simpa [e,M] using hJraw.le
    · exact (h.raw1 i).trans (hm i hi)
  rcases astraB_row_cases j with rfl | rfl | rfl | rfl
  · simp [e,M,Frame.Bills]
  · simpa [e,M,Frame.Bills,Frame.P] using hD
  · simp [e,M,Frame.Bills]
  · simpa [e,M,Frame.Bills,Frame.P] using hC

theorem WeakRoot.complete {h : Frame} (r : WeakRoot h) : h.Exit := by
  by_cases hF : h.P 1 1 {1} ≤ h.C 1 2
  · exact r.F_paid_exit hF
  have hF' : h.C 1 2 < h.P 1 1 {1} := lt_of_not_ge hF
  by_cases hJcd : h.P 3 0 {3} ≤ h.R 3
  · have hCd := r.Cd_quote hJcd
    by_cases hJ : h.Bills 3 0 {0,1,3} (h.R 3)
    · apply h.root_finish (h.crossed_reach r.crossed).1 r.paidV
        (h.bills_mono (h.weak_root_Q r.weakC r.root) r.root.le)
      intro i hi0 hi2
      rcases astraB_row_cases i with rfl | rfl | rfl | rfl
      · exact False.elim (hi0 rfl)
      · exact h.root_Q_Tcone r.weakD r.root hCd 1 (h.reach_refl 1)
      · exact False.elim (hi2 rfl)
      · exact hJ
    · obtain ⟨p,hp,hdebt⟩ := r.Q_debt 3 (h.R 3) (h.old0 3) hJ
      rcases hp with rfl | rfl
      · exact r.last_a_exit hF' hCd hdebt
      · exact False.elim (r.last_b_impossible hF' hCd hdebt)
  · exact r.two_offmark_exit hF' (lt_of_not_ge hJcd)

/-- Full weak root/nonsource sector.  The actual C witness is I and
the actual D witness is S. Shared reach is settled before exact arcs. -/
theorem Frame.weak_root_complete (h : Frame) (hc : h.Quote 0 {4})
    (hd : h.Quote 1 {4}) (hi : h.R 2 < h.P 2 0 {0,4})
    (hv : h.R 0 < h.P 0 1 {2,4}) : h.Exit := by
  have hnI : ¬ h.Reach 0 2 := h.no_own_reach 0 2 (Or.inl rfl) {0,4}
    (by decide) (by decide)
    (h.two_paid 0 0 4 (by decide) (h.native0 0 (Or.inl rfl)) hc) hi
  have hrI : h.Reach 1 2 := by simpa using h.reach_other 0 2 (Or.inl rfl) hnI
  by_cases hrJ : h.Reach 1 3
  · exact h.weak_root_incone hc hd hv hrI hrJ
  · exact (WeakRoot.mk hc hd (h.crossed_of_exclusive hnI hrJ) hi hv).complete

end Pro22TwoClans.ScalarOccupancy22Pro


namespace Pro22TwoClans.ScalarOccupancy22Pro

attribute [local simp] astraB_swap_other astraB_erase_pair_right astraB_swap_010 astraB_swap_011 astraB_swap_012 astraB_swap_013 astraB_swap_030 astraB_swap_031 astraB_swap_032 astraB_swap_033 astraB_swap_120 astraB_swap_121 astraB_swap_122 astraB_swap_123 astraB_erase_closed0 astraB_erase_closed1 astraB_erase_closed2 astraB_erase_closed3 astraB_erase_closed4 astraB_erase_closed5 astraB_erase_closed6 astraB_erase_closed7 astraB_erase_closed8 astraB_erase_closed9

open EFXThirdMethod.Foundation EFXFourThird

@[simp] theorem Frame.swapSides_R (h : Frame) (i : Agent) :
    h.swapSides.R i = h.R (swapSidesRows i) := rfl
@[simp] theorem Frame.swapSides_C (h : Frame) (i j : Agent) :
    h.swapSides.C i j = h.C (swapSidesRows i) (swapSidesRows j) := rfl
@[simp] theorem Frame.swapSides_L (h : Frame) (i : Agent) (a : Fin 5) :
    h.swapSides.L i a = h.L (swapSidesRows i) (swapSidesLows a) := rfl
@[simp] theorem Frame.swapSides_Before (h : Frame) (i j : Agent) :
    h.swapSides.Before i j ↔ h.Before (swapSidesRows i) (swapSidesRows j) := Iff.rfl

@[simp] theorem Frame.swapBare_R (h : Frame) (i : Agent) :
    h.swapBare.R i = h.R (swapBareRows i) := rfl
@[simp] theorem Frame.swapBare_C (h : Frame) (i j : Agent) :
    h.swapBare.C i j = h.C (swapBareRows i) (swapBareRows j) := rfl
@[simp] theorem Frame.swapBare_L (h : Frame) (i : Agent) (a : Fin 5) :
    h.swapBare.L i a = h.L (swapBareRows i) a := rfl
@[simp] theorem Frame.swapBare_Before (h : Frame) (i j : Agent) :
    h.swapBare.Before i j ↔ h.Before (swapBareRows i) (swapBareRows j) := Iff.rfl

@[simp] theorem Frame.swapLeft_R (h : Frame) (i : Agent) : h.swapLeft.R i = h.R i := rfl
@[simp] theorem Frame.swapLeft_C (h : Frame) (i j : Agent) : h.swapLeft.C i j = h.C i j := rfl
@[simp] theorem Frame.swapLeft_L (h : Frame) (i : Agent) (a : Fin 5) :
    h.swapLeft.L i a = h.L i (swapLeftLows a) := rfl

@[simp] theorem Frame.swapRight_R (h : Frame) (i : Agent) : h.swapRight.R i = h.R i := rfl
@[simp] theorem Frame.swapRight_C (h : Frame) (i j : Agent) : h.swapRight.C i j = h.C i j := rfl
@[simp] theorem Frame.swapRight_L (h : Frame) (i : Agent) (a : Fin 5) :
    h.swapRight.L i a = h.L i (swapRightLows a) := rfl

theorem Frame.swapSides_quote0 (h : Frame) (hd : h.Quote 1 {4}) :
    h.swapSides.Quote 0 {4} := by
  intro i
  simpa [Frame.P,swapSidesRows,swapSidesLows] using hd (swapSidesRows i)

theorem Frame.swapSides_quote1 (h : Frame) (hc : h.Quote 0 {4}) :
    h.swapSides.Quote 1 {4} := by
  intro i
  simpa [Frame.P,swapSidesRows,swapSidesLows] using hc (swapSidesRows i)

theorem Frame.swapBare_quote (h : Frame) (j : Agent) (hj : j = 0 ∨ j = 1)
    (hq : h.Quote j {4}) : h.swapBare.Quote j {4} := by
  intro i
  rcases hj with rfl | rfl <;>
    simpa [Frame.P,swapBareRows] using hq (swapBareRows i)

theorem Frame.swapLeft_quote (h : Frame) (j : Agent)
    (hq : h.Quote j {4}) : h.swapLeft.Quote j {4} := by
  intro i
  simpa [Frame.P,swapLeftLows] using hq i

theorem Frame.swapRight_quote (h : Frame) (j : Agent)
    (hq : h.Quote j {4}) : h.swapRight.Quote j {4} := by
  intro i
  simpa [Frame.P,swapRightLows] using hq i

/-- A failed full source append has an actual physical mixed deletion.
Deleting the newly appended low leaves the old unenvied source whole. -/
theorem Frame.failed_append0 (h : Frame) (hbad : ¬ h.Paid 0 {0,1,4}) :
    ∃ i : Agent, ∃ a : Fin 5, (a = 0 ∨ a = 1) ∧ h.R i < h.P i 0 {a,4} := by
  unfold Frame.Paid Frame.Bills at hbad
  push_neg at hbad
  obtain ⟨i,a,ha,hfail⟩ := hbad
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  · exact ⟨i,1,Or.inr rfl,by simpa using hfail⟩
  · exact ⟨i,0,Or.inl rfl,by simpa using hfail⟩
  · exact False.elim ((not_lt_of_ge (h.old0 i)) (by simpa using hfail))

theorem Frame.failed_append1 (h : Frame) (hbad : ¬ h.Paid 1 {2,3,4}) :
    ∃ i : Agent, ∃ a : Fin 5, (a = 2 ∨ a = 3) ∧ h.R i < h.P i 1 {a,4} := by
  unfold Frame.Paid Frame.Bills at hbad
  push_neg at hbad
  obtain ⟨i,a,ha,hfail⟩ := hbad
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  · exact ⟨i,3,Or.inr rfl,by simpa using hfail⟩
  · exact ⟨i,2,Or.inl rfl,by simpa using hfail⟩
  · exact False.elim ((not_lt_of_ge (h.old1 i)) (by simpa using hfail))

theorem Frame.weak_roots (h : Frame) (hc : h.Quote 0 {4}) (hd : h.Quote 1 {4})
    (hi : h.R 1 < h.P 1 0 {0,4}) (hj : h.R 0 < h.P 0 1 {2,4}) : False := by
  by_cases ho : h.Before 0 1
  · exact h.weak_roots_earlier hc hd hj hi ho
  have hne : h.priority.symm 0 ≠ h.priority.symm 1 := by
    intro he
    have hh := h.priority.symm.injective he
    exact (by decide : (0 : Agent) ≠ 1) hh
  have hrev : h.Before 1 0 := by
    exact (lt_or_gt_of_ne hne).resolve_left ho
  apply h.swapSides.weak_roots_earlier (h.swapSides_quote0 hd) (h.swapSides_quote1 hc)
  · simpa [Frame.P,swapSidesRows,swapSidesLows] using hi
  · simpa [Frame.P,swapSidesRows,swapSidesLows] using hj
  · simpa [swapSidesRows] using hrev

/-- All seven possible opposite weak endpoint placements are covered.
Only physical row names and low index names change; the selected row
priority is transported, never selected again. -/
theorem Frame.weak_endpoints_complete (h : Frame)
    (hc : h.Quote 0 {4}) (hd : h.Quote 1 {4}) (i j : Agent)
    (hi : h.R i < h.P i 0 {0,4}) (hj : h.R j < h.P j 1 {2,4}) : h.Exit := by
  have hni : ¬ h.Reach 0 i := h.no_own_reach 0 i (Or.inl rfl) {0,4}
    (by decide) (by decide) (h.two_paid 0 0 4 (by decide) (h.native0 0 (Or.inl rfl)) hc) hi
  have hnj : ¬ h.Reach 1 j := h.no_own_reach 1 j (Or.inr rfl) {2,4}
    (by decide) (by decide) (h.two_paid 1 2 4 (by decide) (h.native1 2 (Or.inl rfl)) hd) hj
  have hi0 : i ≠ 0 := by intro he; subst i; exact hni (h.reach_refl 0)
  have hj1 : j ≠ 1 := by intro he; subst j; exact hnj (h.reach_refl 1)
  have hjreach : h.Reach 0 j := by simpa using h.reach_other 1 j (Or.inr rfl) hnj
  have hij : i ≠ j := by intro he; subst j; exact hni hjreach
  have hicases : i = 1 ∨ i = 2 ∨ i = 3 := by
    rcases astraB_row_cases i with h0 | h1 | h2 | h3
    · exact False.elim (hi0 h0)
    · exact (Or.inl h1)
    · exact (Or.inr (Or.inl h2))
    · exact (Or.inr (Or.inr h3))
  have hjcases : j = 0 ∨ j = 2 ∨ j = 3 := by
    rcases astraB_row_cases j with h0 | h1 | h2 | h3
    · exact (Or.inl h0)
    · exact False.elim (hj1 h1)
    · exact (Or.inr (Or.inl h2))
    · exact (Or.inr (Or.inr h3))
  rcases hicases with rfl | rfl | rfl
  · rcases hjcases with rfl | rfl | rfl
    · exact False.elim (h.weak_roots hc hd hi hj)
    · apply h.swapSides_exit
      apply h.swapSides.swapBare_exit
      apply h.swapSides.swapBare.weak_root_complete
        (h.swapSides.swapBare_quote 0 (Or.inl rfl) (h.swapSides_quote0 hd))
        (h.swapSides.swapBare_quote 1 (Or.inr rfl) (h.swapSides_quote1 hc))
      · simpa [Frame.P,swapSidesRows,swapSidesLows,swapBareRows] using hj
      · simpa [Frame.P,swapSidesRows,swapSidesLows,swapBareRows] using hi
    · apply h.swapSides_exit
      apply h.swapSides.weak_root_complete (h.swapSides_quote0 hd) (h.swapSides_quote1 hc)
      · simpa [Frame.P,swapSidesRows,swapSidesLows] using hj
      · simpa [Frame.P,swapSidesRows,swapSidesLows] using hi
  · rcases hjcases with rfl | rfl | rfl
    · exact h.weak_root_complete hc hd hi hj
    · exact False.elim (hij rfl)
    · exact h.weak_both_nonsource hc hd hi hj
  · rcases hjcases with rfl | rfl | rfl
    · apply h.swapBare_exit
      apply h.swapBare.weak_root_complete (h.swapBare_quote 0 (Or.inl rfl) hc)
        (h.swapBare_quote 1 (Or.inr rfl) hd)
      · simpa [Frame.P,swapBareRows] using hi
      · simpa [Frame.P,swapBareRows] using hj
    · apply h.swapBare_exit
      apply h.swapBare.weak_both_nonsource (h.swapBare_quote 0 (Or.inl rfl) hc)
        (h.swapBare_quote 1 (Or.inr rfl) hd)
      · simpa [Frame.P,swapBareRows] using hi
      · simpa [Frame.P,swapBareRows] using hj
    · exact False.elim (hij rfl)

theorem Frame.weak_goods_complete (h : Frame)
    (hc : h.Quote 0 {4}) (hd : h.Quote 1 {4}) (i j : Agent) (a b : Fin 5)
    (ha : a = 0 ∨ a = 1) (hb : b = 2 ∨ b = 3)
    (hi : h.R i < h.P i 0 {a,4}) (hj : h.R j < h.P j 1 {b,4}) : h.Exit := by
  rcases ha with rfl | rfl
  · rcases hb with rfl | rfl
    · exact h.weak_endpoints_complete hc hd i j hi hj
    · apply h.swapRight_exit
      apply h.swapRight.weak_endpoints_complete (h.swapRight_quote 0 hc) (h.swapRight_quote 1 hd) i j
      · simpa [Frame.P,swapRightLows] using hi
      · simpa [Frame.P,swapRightLows] using hj
  · rcases hb with rfl | rfl
    · apply h.swapLeft_exit
      apply h.swapLeft.weak_endpoints_complete (h.swapLeft_quote 0 hc) (h.swapLeft_quote 1 hd) i j
      · simpa [Frame.P,swapLeftLows] using hi
      · simpa [Frame.P,swapLeftLows] using hj
    · apply h.swapLeft_exit
      apply h.swapLeft.swapRight_exit
      apply h.swapLeft.swapRight.weak_endpoints_complete
        (h.swapLeft.swapRight_quote 0 (h.swapLeft_quote 0 hc))
        (h.swapLeft.swapRight_quote 1 (h.swapLeft_quote 1 hd)) i j
      · simpa [Frame.P,swapRightLows,swapLeftLows] using hi
      · simpa [Frame.P,swapRightLows,swapLeftLows] using hj

theorem Frame.weak_complete (h : Frame) (hc : h.Quote 0 {4}) (hd : h.Quote 1 {4}) :
    h.Exit := by
  by_cases ha : h.Paid 0 {0,1,4}
  · exact h.append0 ha
  by_cases hb : h.Paid 1 {2,3,4}
  · exact h.append1 hb
  obtain ⟨i,a,ha',hi⟩ := h.failed_append0 ha
  obtain ⟨j,b,hb',hj⟩ := h.failed_append1 hb
  exact h.weak_goods_complete hc hd i j a b ha' hb' hi hj

/-- Once the hard C endpoint and the desired D pad have fixed names,
the only opposing endpoint is root 0 or the other bare row 3. -/
theorem Frame.strong_normalized_goods (h : Frame) (hd : h.Quote 1 {4})
    (hhard : h.R 2 < h.P 2 0 {4}) (j : Agent)
    (hv : h.R j < h.P j 1 {2,4}) : h.Exit := by
  have hni : ¬ h.Reach 0 2 := h.no_own_reach 0 2 (Or.inl rfl) {4}
    (by decide) (by decide) (h.one_paid 0 (Or.inl rfl) 4) hhard
  have hi : h.Reach 1 2 := by simpa using h.reach_other 0 2 (Or.inl rfl) hni
  have hnj : ¬ h.Reach 1 j := h.no_own_reach 1 j (Or.inr rfl) {2,4}
    (by decide) (by decide) (h.two_paid 1 2 4 (by decide) (h.native1 2 (Or.inl rfl)) hd) hv
  have hj1 : j ≠ 1 := by intro he; subst j; exact hnj (h.reach_refl 1)
  have hj2 : j ≠ 2 := by intro he; subst j; exact hnj hi
  have ho := h.strong_witness_before 2 j 2 (Or.inl rfl) hhard hd hv
  have hjcases : j = 0 ∨ j = 3 := by
    rcases astraB_row_cases j with h0 | h1 | h2 | h3
    · exact (Or.inl h0)
    · exact False.elim (hj1 h1)
    · exact False.elim (hj2 h2)
    · exact (Or.inr h3)
  rcases hjcases with rfl | rfl
  · exact h.root_complete hi hni ho hd hv
  · exact h.strong_both_nonsource hd hhard hv ho

theorem Frame.strong_normalized_row (h : Frame) (hd : h.Quote 1 {4})
    (hhard : h.R 2 < h.P 2 0 {4}) (j : Agent) (a : Fin 5)
    (ha : a = 2 ∨ a = 3) (hv : h.R j < h.P j 1 {a,4}) : h.Exit := by
  rcases ha with rfl | rfl
  · exact h.strong_normalized_goods hd hhard j hv
  · apply h.swapRight_exit
    refine h.swapRight.strong_normalized_goods (h.swapRight_quote 1 hd) ?_ j ?_
    · simpa [Frame.P,swapRightLows] using hhard
    · simpa [Frame.P,swapRightLows] using hv

theorem Frame.strong_witnesses_complete (h : Frame) (hd : h.Quote 1 {4})
    (i j : Agent) (a : Fin 5) (ha : a = 2 ∨ a = 3)
    (hhard : h.R i < h.P i 0 {4}) (hv : h.R j < h.P j 1 {a,4}) : h.Exit := by
  have hi1 := h.strong_hard_not_root i j a ha hhard hd hv
  have hi0 : i ≠ 0 := by
    intro he
    subst i
    exact (not_lt_of_ge (h.own_raw0 0 (h.reach_refl 0))) hhard
  have hicases : i = 2 ∨ i = 3 := by
    rcases astraB_row_cases i with h0 | h1 | h2 | h3
    · exact False.elim (hi0 h0)
    · exact False.elim (hi1 h1)
    · exact (Or.inl h2)
    · exact (Or.inr h3)
  rcases hicases with rfl | rfl
  · exact h.strong_normalized_row hd hhard j a ha hv
  · apply h.swapBare_exit
    refine h.swapBare.strong_normalized_row (h.swapBare_quote 1 (Or.inr rfl) hd)
      ?_ (swapBareRows j) a ha ?_
    · simpa [Frame.P,swapBareRows] using hhard
    · rcases astraB_row_cases j with rfl | rfl | rfl | rfl <;> simpa [Frame.P,swapBareRows] using hv

theorem Frame.strong_complete (h : Frame) (hd : h.Quote 1 {4})
    (hhard : ∃ i, h.R i < h.P i 0 {4}) : h.Exit := by
  by_cases hb : h.Paid 1 {2,3,4}
  · exact h.append1 hb
  obtain ⟨j,a,ha,hv⟩ := h.failed_append1 hb
  obtain ⟨i,hi⟩ := hhard
  exact h.strong_witnesses_complete hd i j a ha hi hv

/-- Complete exact two-source 2+2 occupancy.  The weak and strong raw
orientations use the same preselected lexicographic priority. -/
theorem Frame.complete (h : Frame) : h.Exit := by
  classical
  by_cases hc : h.Quote 0 {4}
  · by_cases hd : h.Quote 1 {4}
    · exact h.weak_complete hc hd
    · have hh : ∃ i, h.R i < h.P i 1 {4} := by
        unfold Frame.Quote at hd
        push_neg at hd
        exact hd
      obtain ⟨i,hi⟩ := hh
      apply h.swapSides_exit
      apply h.swapSides.strong_complete (h.swapSides_quote1 hc)
      refine ⟨swapSidesRows i,?_⟩
      rcases astraB_row_cases i with rfl | rfl | rfl | rfl <;> simpa [Frame.P,swapSidesRows,swapSidesLows] using hi
  · have hd : h.Quote 1 {4} := (h.raw_normalization).resolve_left hc
    have hh : ∃ i, h.R i < h.P i 0 {4} := by
      unfold Frame.Quote at hc
      push_neg at hc
      exact hc
    exact h.strong_complete hd hh

/-- The normalized 2+2 low-good occupancy endpoint.  `priority` is an
input to the already selected maximum, and every physical good remains
the checkpoint's original `Good`, with its fixed physical tie order. -/
theorem complete_scalar_occupancy22
    (w : Valuation) (B : Finset Good) (priority : Equiv.Perm Agent)
    (base : Agent → Good) (low : Fin 5 → Good) (X : Agent → Finset Good)
    (hn : Nonnegative w)
    (hpremium : ∀ i c, c ∈ B → ∀ q, q ∉ B → w i q ≤ w i c)
    (hinventory : ScalarInventory B base low)
    (hshape : X = ![{base 0,low 0,low 1},{base 1,low 2,low 3},{base 2},{base 3}])
    (hm : ScalarLexMaximum w B priority X) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  rcases sources_or_exit w B priority base low X hn hpremium hinventory hshape hm with he | hs
  · exact he
  · let h : Frame := {
      w := w
      B := B
      priority := priority
      base := base
      low := low
      X := X
      nonnegative := hn
      premium := hpremium
      inventory := hinventory
      shape := hshape
      maximum := hm
      source0 := hs.1
      source1 := hs.2.1
      onlySources := hs.2.2 }
    exact h.complete

/-- Arbitrary row placement of the physical 2+2 occupancy.  The row
permutation transports the original priority to `priority.trans e.symm`;
the actual goods and the original tie order are unchanged. -/
theorem complete_scalar_occupancy22_reindexed
    (w : Valuation) (B : Finset Good) (priority : Equiv.Perm Agent)
    (X : Agent → Finset Good) (hn : Nonnegative w)
    (hpremium : ∀ i c, c ∈ B → ∀ q, q ∉ B → w i q ≤ w i c)
    (hm : ScalarLexMaximum w B priority X)
    (e : Equiv.Perm Agent) (base : Agent → Good) (low : Fin 5 → Good)
    (hinventory : ScalarInventory B base low)
    (hshape : (fun i => X (e i)) =
      ![{base 0,low 0,low 1},{base 1,low 2,low 3},{base 2},{base 3}]) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  apply unpermute_complete_scalar e
  exact complete_scalar_occupancy22 (fun i g => w (e i) g) B (priority.trans e.symm)
    base low (fun i => X (e i)) (fun i => hn (e i)) (fun i => hpremium (e i))
    hinventory hshape (hm.reindex e)

/-- Exactly two rows contain two low goods each, and the other two
contain no low good.  This is a physical low-good occupancy condition;
it does not refer to multiplicities of favorite goods. -/
def ScalarOccupancy22 (B : Finset Good) (X : Agent → Finset Good) : Prop :=
  ∃ (e : Equiv.Perm Agent) (base : Agent → Good) (low : Fin 5 → Good),
    ScalarInventory B base low ∧
      (fun i => X (e i)) =
        ![{base 0,low 0,low 1},{base 1,low 2,low 3},{base 2},{base 3}]

/-- Public occupancy endpoint for the existing finite eight-good
maximum.  Its only hypotheses are the scalar entrance, the already
selected priority maximum, and the exact physical 2+2 occupancy.  The
result assigns all nine physical goods and tests every deletion. -/
theorem complete_of_scalar_occupancy22
    (w : Valuation) (B : Finset Good) (priority : Equiv.Perm Agent)
    (X : Agent → Finset Good) (hn : Nonnegative w)
    (hpremium : ∀ i c, c ∈ B → ∀ q, q ∉ B → w i q ≤ w i c)
    (hm : ScalarLexMaximum w B priority X)
    (hocc : ScalarOccupancy22 B X) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  obtain ⟨e,base,low,hinventory,hshape⟩ := hocc
  exact complete_scalar_occupancy22_reindexed w B priority X hn hpremium hm
    e base low hinventory hshape

end Pro22TwoClans.ScalarOccupancy22Pro

-- These commands have not been executed in this source-only environment.
#print Pro22TwoClans.ScalarOccupancy22Pro.complete_of_scalar_occupancy22
#print axioms Pro22TwoClans.ScalarOccupancy22Pro.complete_scalar_occupancy22
#print axioms Pro22TwoClans.ScalarOccupancy22Pro.complete_of_scalar_occupancy22

end
