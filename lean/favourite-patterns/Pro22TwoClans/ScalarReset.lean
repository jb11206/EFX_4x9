import Pro22TwoClans.ScalarTransfer
import Pro22TwoClans.PureRecuts
import EFXFourThird.EnvyGraph

/-!
# Literal minimal-depth scalar resets

The source reset and physical path move in the pinned
five-low-tail-four-used-restoration.md. This module checks the actual
head budgets and inventory changes. It does not assert the full
two-source/three-source restoration argument.

                                                          
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

/-- Every observer buys every physical head of this proposed packet from
its old receipt. There is no positive-price test on the deleted label. -/
def OldPaidHeads (w : Valuation) (X : Agent → Finset Good) (Q : Finset Good) : Prop :=
  ∀ i g, g ∈ Q → value w i (Q.erase g) ≤ value w i (X i)

/-- A blocked append at a scalar source has a smaller-depth desired packet
whose every literal head is already paid. The core may be priced equal to
the incoming low, and any of the physical lows may have price zero. -/
theorem exists_literal_source_reset
    (w : Valuation) (hn : Nonnegative w) (X : Agent → Finset Good)
    (s : Agent) (c q : Good) (A : Finset Good)
    (hpacket : X s = insert c A) (hcA : c ∉ A) (hqA : q ∉ A) (hqc : q ≠ c)
    (hcore : ∀ i, w i q ≤ w i c)
    (hsource : ∀ i, value w i (X s) ≤ value w i (X i))
    (hblocked : ∃ i g, g ∈ insert q (X s) ∧
      value w i (X i) < value w i ((insert q (X s)).erase g)) :
    ∃ Z : Finset Good, Z ⊆ A ∧ Z.card < A.card ∧
      (∃ i, value w i (X i) < value w i (insert c (insert q Z))) ∧
      OldPaidHeads w X (insert c (insert q Z)) := by
  classical
  have source (i : Agent) : value w i (insert c A) ≤ value w i (X i) := by
    simpa [hpacket] using hsource i
  have hqpacket : q ∉ insert c A := by simp [hqc,hqA]
  obtain ⟨i,g,hg,hbad⟩ := hblocked
  rw [hpacket] at hg hbad
  have hga : g ∈ A := by
    rcases Finset.mem_insert.mp hg with hgq | hg'
    · subst g
      rw [Finset.erase_insert hqpacket] at hbad
      exact False.elim ((not_lt_of_ge (source i)) hbad)
    rcases Finset.mem_insert.mp hg' with hgc | hgA
    · subst g
      have he : (insert q (insert c A)).erase c = insert q A := by
        ext t
        simp only [Finset.mem_erase,Finset.mem_insert]
        aesop
      rw [he,value_insert w i q A hqA] at hbad
      have hs := source i
      rw [value_insert w i c A hcA] at hs
      exact False.elim (by linarith [hcore i])
    · exact hgA
  have hgc : g ≠ c := fun he => hcA (he ▸ hga)
  have hgq : g ≠ q := fun he => hqA (he ▸ hga)
  have hhead : (insert q (insert c A)).erase g = insert c (insert q (A.erase g)) := by
    ext t
    simp only [Finset.mem_erase,Finset.mem_insert]
    aesop
  rw [hhead] at hbad
  let C := A.powerset.filter (fun Z : Finset Good =>
    ∃ i, value w i (X i) < value w i (insert c (insert q Z)))
  have hC (Z : Finset Good) : Z ∈ C ↔ Z ⊆ A ∧
      ∃ i, value w i (X i) < value w i (insert c (insert q Z)) := by
    simp [C]
  have hseed : A.erase g ∈ C :=
    (hC _).mpr ⟨Finset.erase_subset _ _,i,hbad⟩
  obtain ⟨Z,hZ,hmin⟩ := Finset.exists_min_image C Finset.card ⟨A.erase g,hseed⟩
  obtain ⟨hZA,hdesire⟩ := (hC Z).mp hZ
  have hsmall : Z.card < A.card := by
    have hb := hmin (A.erase g) hseed
    rw [Finset.card_erase_of_mem hga] at hb
    have hpos := Finset.card_pos.mpr ⟨g,hga⟩
    omega
  have hcZ : c ∉ Z := fun hm => hcA (hZA hm)
  have hqZ : q ∉ Z := fun hm => hqA (hZA hm)
  have lower (a : Good) (ha : a ∈ Z) (j : Agent) :
      value w j (insert c (insert q (Z.erase a))) ≤ value w j (X j) := by
    by_contra! hbad'
    have hmem : Z.erase a ∈ C := (hC _).mpr
      ⟨(Finset.erase_subset _ _).trans hZA,j,hbad'⟩
    have hmin' := hmin (Z.erase a) hmem
    rw [Finset.card_erase_of_mem ha] at hmin'
    have hpos := Finset.card_pos.mpr ⟨a,ha⟩
    omega
  refine ⟨Z,hZA,hsmall,hdesire,?_⟩
  intro j a ha
  rcases Finset.mem_insert.mp ha with hac | ha'
  · subst a
    have he : (insert c (insert q Z)).erase c = insert q Z := by
      simp [hqc.symm,hcZ]
    rw [he,value_insert w j q Z hqZ]
    have hz := value_subset_monotone hn j hZA
    have hs := source j
    rw [value_insert w j c A hcA] at hs
    linarith [hcore j]
  rcases Finset.mem_insert.mp ha' with haq | haZ
  · subst a
    have he : (insert c (insert q Z)).erase q = insert c Z := by
      rw [Finset.erase_insert_of_ne hqc.symm, Finset.erase_insert hqZ]
    rw [he]
    exact (value_subset_monotone hn j (Finset.insert_subset_insert c hZA)).trans (source j)
  · have hac : a ≠ c := fun he => hcZ (he ▸ haZ)
    have haq : a ≠ q := fun he => hqZ (he ▸ haZ)
    have he : (insert c (insert q Z)).erase a = insert c (insert q (Z.erase a)) := by
      ext t
      simp only [Finset.mem_erase,Finset.mem_insert]
      aesop
    rw [he]
    exact lower a haZ j

/-- A partial scalar state has one core at every row, no repeated physical
good, and retains every physical core. All unassigned goods are lows. -/
structure PartialCoreState (B : Finset Good) (X : Agent → Finset Good) : Prop where
  cores : oneCore B X
  disjoint : ∀ i j, i ≠ j → Disjoint (X i) (X j)
  coreOwned : ∀ g ∈ B, ∃ i, g ∈ X i

/-- The total number of assigned physical labels. Disjointness makes this
equal to the cardinality of the assigned physical union. -/
def physicalLoad (X : Agent → Finset Good) : ℕ := ∑ i : Agent, (X i).card

theorem physicalLoad_permute (X : Agent → Finset Good) (e : Equiv.Perm Agent) :
    physicalLoad (fun i => X (e i)) = physicalLoad X := by
  unfold physicalLoad
  exact Equiv.sum_comp e (fun i => (X i).card)

theorem PartialCoreState.permute {B : Finset Good} {X : Agent → Finset Good}
    (hX : PartialCoreState B X) (e : Equiv.Perm Agent) :
    PartialCoreState B (fun i => X (e i)) := by
  refine ⟨fun i => hX.cores (e i),?_,?_⟩
  · intro i j hij
    exact hX.disjoint (e i) (e j) (fun he => hij (e.injective he))
  · intro g hg
    obtain ⟨i,hi⟩ := hX.coreOwned g hg
    exact ⟨e.symm i,by simpa using hi⟩

/-- Deliver Q to the terminal while all other rows receive their successor's
old physical packet. -/
def deliverPacket (X : Agent → Finset Good) (e : Equiv.Perm Agent)
    (i : Agent) (Q : Finset Good) : Agent → Finset Good :=
  fun j => if j = i then Q else X (e j)

theorem deliverPacket_state
    {B : Finset Good} {X : Agent → Finset Good} (hX : PartialCoreState B X)
    (s i : Agent) (e : Equiv.Perm Agent) (he : e i = s) (Q : Finset Good) (q : Good)
    (hq : ∀ j, q ∉ X j) (hQ : Q ⊆ insert q (X s))
    (hQcore : ∃! c, c ∈ B ∧ c ∈ Q)
    (hkeep : ∀ g ∈ B, g ∈ X s → g ∈ Q) :
    PartialCoreState B (deliverPacket X e i Q) := by
  classical
  have other_source (j : Agent) (hj : j ≠ i) : e j ≠ s := by
    intro hh
    exact hj (e.injective (hh.trans he.symm))
  have qDisjoint (j : Agent) (hj : j ≠ i) : Disjoint Q (X (e j)) := by
    apply Finset.disjoint_left.mpr
    intro g hg hg'
    rcases Finset.mem_insert.mp (hQ hg) with hgq | hgs
    · exact hq (e j) (hgq ▸ hg')
    · exact Finset.disjoint_left.mp (hX.disjoint s (e j) (other_source j hj).symm) hgs hg'
  constructor
  · intro j
    by_cases hj : j = i
    · subst j
      simpa [deliverPacket] using hQcore
    · simpa [deliverPacket,hj] using hX.cores (e j)
  · intro j k hjk
    by_cases hj : j = i
    · subst j
      simpa [deliverPacket,hjk.symm] using qDisjoint k hjk.symm
    by_cases hk : k = i
    · subst k
      simpa [deliverPacket,hj] using (qDisjoint j hj).symm
    simpa [deliverPacket,hj,hk] using
      hX.disjoint (e j) (e k) (fun hh => hjk (e.injective hh))
  · intro g hg
    obtain ⟨j,hj⟩ := hX.coreOwned g hg
    by_cases hjs : j = s
    · subst j
      exact ⟨i,by simpa [deliverPacket] using hkeep g hg hj⟩
    · have hji : e.symm j ≠ i := by
        intro hh
        apply hjs
        have hp := congrArg e hh
        simpa [he] using hp
      exact ⟨e.symm j,by simpa [deliverPacket,hji] using hj⟩

theorem deliverPacket_load
    (X : Agent → Finset Good) (s i : Agent) (e : Equiv.Perm Agent)
    (he : e i = s) (Q : Finset Good) (hQ : Q.card ≤ (X s).card) :
    physicalLoad (deliverPacket X e i Q) ≤ physicalLoad X := by
  rw [← physicalLoad_permute X e]
  unfold physicalLoad
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : j = i
  · subst j
    simpa [deliverPacket,he] using hQ
  · simp [deliverPacket,hj]

/-- Literal heads of the one changed packet are old-paid, while every
other old packet moves intact. Receipt gains therefore preserve literal EFX. -/
theorem deliverPacket_literalEFX
    (w : Valuation) (X : Agent → Finset Good) (hE : LiteralEFX w X)
    (e : Equiv.Perm Agent) (i : Agent) (Q : Finset Good)
    (hheads : OldPaidHeads w X Q)
    (hgains : ∀ j, value w j (X j) ≤ value w j (deliverPacket X e i Q j)) :
    LiteralEFX w (deliverPacket X e i Q) := by
  intro j k g hg
  by_cases hk : k = i
  · subst k
    have hm : g ∈ Q := by simpa [deliverPacket] using hg
    simpa [deliverPacket] using (hheads j g hm).trans (hgains j)
  · have hm : g ∈ X (e k) := by simpa [deliverPacket,hk] using hg
    simpa [deliverPacket,hk] using (hE j (e k) g hm).trans (hgains j)

/-- A minimal reset can travel along any actual simple whole-envy path,
including a path of length zero. All cores stay assigned, the physical
load does not increase, and the terminal strictly gains. -/
theorem literal_source_reset_along_path
    (w : Valuation) (B : Finset Good) (X : Agent → Finset Good)
    (hX : PartialCoreState B X) (hE : LiteralEFX w X)
    (s i : Agent) (c q : Good) (A Z : Finset Good)
    (hpacket : X s = insert c A) (hcA : c ∉ A) (hqc : q ≠ c)
    (hcB : c ∈ B) (hq : ∀ j, q ∉ X j) (hqB : q ∉ B)
    (hZA : Z ⊆ A) (hsmall : Z.card < A.card)
    (hdesire : value w i (X i) < value w i (insert c (insert q Z)))
    (hheads : OldPaidHeads w X (insert c (insert q Z)))
    (L : List Agent) (hnd : (s :: L).Nodup)
    (hchain : List.IsChain (StrictWholeEnvy w X) (s :: L))
    (hlast : L.getLastD s = i) :
    ∃ Y, PartialCoreState B Y ∧ LiteralEFX w Y ∧ physicalLoad Y ≤ physicalLoad X ∧
      (∀ j, value w j (X j) ≤ value w j (Y j)) ∧
      value w i (X i) < value w i (Y i) := by
  classical
  let Q := insert c (insert q Z)
  let e := pathPerm s L
  let Y := deliverPacket X e i Q
  have he : e i = s := by
    dsimp [e]
    rw [← hlast,pathPerm_last]
  have hqA : q ∉ A := by
    intro h
    exact hq s (by rw [hpacket]; exact Finset.mem_insert_of_mem h)
  have hcZ : c ∉ Z := fun h => hcA (hZA h)
  have hqZ : q ∉ Z := fun h => hqA (hZA h)
  have hQstock : Q ⊆ insert q (X s) := by
    intro g hg
    rw [hpacket]
    simp only [Q,Finset.mem_insert] at hg ⊢
    rcases hg with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (hZA h))
  have hQcore : ∃! a, a ∈ B ∧ a ∈ Q := by
    refine ⟨c,⟨hcB,by simp [Q]⟩,?_⟩
    intro a ha
    have haOld : a ∈ X s := by
      rcases Finset.mem_insert.mp (hQstock ha.2) with h | h
      · exact False.elim (hqB (h ▸ ha.1))
      · exact h
    exact (hX.cores s).unique ⟨ha.1,haOld⟩ ⟨hcB,by simp [hpacket]⟩
  have hkeep : ∀ g ∈ B, g ∈ X s → g ∈ Q := by
    intro g hg hgX
    have heq : g = c := (hX.cores s).unique ⟨hg,hgX⟩ ⟨hcB,by simp [hpacket]⟩
    simp [Q,heq]
  have hQsize : Q.card ≤ (X s).card := by
    rw [hpacket,Finset.card_insert_of_notMem hcA]
    dsimp [Q]
    rw [Finset.card_insert_of_notMem (by simp [hqc.symm,hcZ]),
      Finset.card_insert_of_notMem hqZ]
    omega
  have hYstate : PartialCoreState B Y :=
    deliverPacket_state hX s i e he Q q hq hQstock hQcore hkeep
  have hgains (j : Agent) : value w j (X j) ≤ value w j (Y j) := by
    by_cases hj : j = i
    · subst j
      simpa [Y,deliverPacket,Q] using hdesire.le
    by_cases hm : j ∈ s :: L
    · have hne : j ≠ L.getLastD s := fun hh => hj (hh.trans hlast)
      have hgain := pathPerm_strict_before_last w X s L hnd hchain j hm hne
      simpa [Y,deliverPacket,hj,e] using hgain.le
    · have hfix := pathPerm_fix_outside s L j hm
      simp [Y,deliverPacket,hj,e,hfix]
  refine ⟨Y,hYstate,deliverPacket_literalEFX w X hE e i Q hheads hgains,
    deliverPacket_load X s i e he Q hQsize,hgains,?_⟩
  simpa [Y,deliverPacket,Q] using hdesire

/-- Admissible partial scalar states retaining a supplied receipt vector. -/
def CoreEligible (w : Valuation) (B : Finset Good) (lower : Agent → ℝ)
    (bound : ℕ) (X : Agent → Finset Good) : Prop :=
  PartialCoreState B X ∧ LiteralEFX w X ∧ physicalLoad X ≤ bound ∧
    ∀ i, lower i ≤ value w i (X i)

/-- The restoration selector: first total receipt, then the number of
physical assigned labels. The second coordinate makes zero additions strict. -/
structure CoreBoundedMaximum (w : Valuation) (B : Finset Good)
    (lower : Agent → ℝ) (bound : ℕ) (X : Agent → Finset Good) : Prop where
  eligible : CoreEligible w B lower bound X
  total : ∀ Y, CoreEligible w B lower bound Y → totalReceipt w Y ≤ totalReceipt w X
  load : ∀ Y, CoreEligible w B lower bound Y →
    totalReceipt w Y = totalReceipt w X → physicalLoad Y ≤ physicalLoad X

theorem exists_core_bounded_maximum
    (w : Valuation) (B : Finset Good) (lower : Agent → ℝ) (bound : ℕ)
    (seed : ∃ X, CoreEligible w B lower bound X) :
    ∃ X, CoreBoundedMaximum w B lower bound X := by
  classical
  letI : Fintype (Agent → Finset Good) := Fintype.ofFinite _
  let E := (Finset.univ : Finset (Agent → Finset Good)).filter
    (CoreEligible w B lower bound)
  have hmem (X : Agent → Finset Good) :
      X ∈ E ↔ CoreEligible w B lower bound X := by simp [E]
  have hE : E.Nonempty := by
    obtain ⟨X,hX⟩ := seed
    exact ⟨X,(hmem X).mpr hX⟩
  obtain ⟨X0,hX0,hmax⟩ := Finset.exists_max_image E (totalReceipt w) hE
  let F := E.filter (fun X => totalReceipt w X = totalReceipt w X0)
  have hF : F.Nonempty := ⟨X0,by simp [F,hX0]⟩
  obtain ⟨X,hX,hload⟩ := Finset.exists_max_image F physicalLoad hF
  have hx : X ∈ E ∧ totalReceipt w X = totalReceipt w X0 := Finset.mem_filter.mp hX
  refine ⟨X,(hmem X).mp hx.1,?_,?_⟩
  · intro Y hY
    rw [hx.2]
    exact hmax Y ((hmem Y).mpr hY)
  · intro Y hY he
    exact hload Y (Finset.mem_filter.mpr ⟨(hmem Y).mpr hY,he.trans hx.2⟩)

theorem CoreBoundedMaximum.no_strict_receipt
    {w : Valuation} {B : Finset Good} {lower : Agent → ℝ}
    {bound : ℕ} {X Y : Agent → Finset Good}
    (hm : CoreBoundedMaximum w B lower bound X)
    (hY : PartialCoreState B Y) (hE : LiteralEFX w Y) (hload : physicalLoad Y ≤ bound)
    (hgains : ∀ i, value w i (X i) ≤ value w i (Y i))
    (hstrict : ∃ i, value w i (X i) < value w i (Y i)) : False := by
  have heligible : CoreEligible w B lower bound Y :=
    ⟨hY,hE,hload,fun i => (hm.eligible.2.2.2 i).trans (hgains i)⟩
  have htotal := hm.total Y heligible
  have hlt : totalReceipt w X < totalReceipt w Y := by
    unfold totalReceipt
    apply Finset.sum_lt_sum (fun i _ => hgains i)
    obtain ⟨i,hi⟩ := hstrict
    exact ⟨i,Finset.mem_univ i,hi⟩
  exact (not_lt_of_ge htotal) hlt

theorem CoreBoundedMaximum.no_more_labels
    {w : Valuation} {B : Finset Good} {lower : Agent → ℝ}
    {bound : ℕ} {X Y : Agent → Finset Good}
    (hm : CoreBoundedMaximum w B lower bound X)
    (hY : PartialCoreState B Y) (hE : LiteralEFX w Y) (hload : physicalLoad Y ≤ bound)
    (hgains : ∀ i, value w i (X i) ≤ value w i (Y i))
    (hstrict : physicalLoad X < physicalLoad Y) : False := by
  have heligible : CoreEligible w B lower bound Y :=
    ⟨hY,hE,hload,fun i => (hm.eligible.2.2.2 i).trans (hgains i)⟩
  have hle : totalReceipt w X ≤ totalReceipt w Y := by
    unfold totalReceipt
    exact Finset.sum_le_sum (fun i _ => hgains i)
  exact (not_lt_of_ge (hm.load Y heligible (le_antisymm (hm.total Y heligible) hle))) hstrict

theorem CoreBoundedMaximum.no_whole_permutation
    {w : Valuation} {B : Finset Good} {lower : Agent → ℝ}
    {bound : ℕ} {X : Agent → Finset Good}
    (hm : CoreBoundedMaximum w B lower bound X) (e : Equiv.Perm Agent)
    (hgains : ∀ i, value w i (X i) ≤ value w i (X (e i)))
    (hstrict : ∃ i, value w i (X i) < value w i (X (e i))) : False := by
  apply hm.no_strict_receipt (hm.eligible.1.permute e) _ _ hgains hstrict
  · intro i j g hg
    exact (hm.eligible.2.1 i (e j) g hg).trans (hgains i)
  · rw [physicalLoad_permute]
    exact hm.eligible.2.2.1

theorem CoreBoundedMaximum.envy_acyclic
    {w : Valuation} {B : Finset Good} {lower : Agent → ℝ}
    {bound : ℕ} {X : Agent → Finset Good}
    (hm : CoreBoundedMaximum w B lower bound X) :
    ∀ i, ¬ Relation.TransGen (StrictWholeEnvy w X) i i := by
  intro i h
  cases h with
  | single he => exact lt_irrefl _ he
  | @tail j _ hr he =>
    have hij : i ≠ j := by intro hh; subst j; exact lt_irrefl _ he
    obtain ⟨L,hnd,hchain,hlast⟩ := simple_chain_of_transGen hr hij
    let e := pathPerm i L
    have gains (k : Agent) : value w k (X k) ≤ value w k (X (e k)) := by
      by_cases hlastk : k = L.getLastD i
      · subst k
        have hclose : StrictWholeEnvy w X (L.getLastD i) i := by simpa only [hlast] using he
        simpa only [e,pathPerm_last] using hclose.le
      by_cases hmem : k ∈ i :: L
      · exact (pathPerm_strict_before_last w X i L hnd hchain k hmem hlastk).le
      · have hfix := pathPerm_fix_outside i L k hmem
        simp [e,hfix]
    apply hm.no_whole_permutation e gains
    refine ⟨L.getLastD i,?_⟩
    have hclose : StrictWholeEnvy w X (L.getLastD i) i := by simpa only [hlast] using he
    simpa only [e,pathPerm_last,StrictWholeEnvy] using hclose

theorem CoreBoundedMaximum.some_source_reaches
    {w : Valuation} {B : Finset Good} {lower : Agent → ℝ}
    {bound : ℕ} {X : Agent → Finset Good}
    (hm : CoreBoundedMaximum w B lower bound X) (i : Agent) :
    ∃ s, SeedSource w X s ∧ Relation.ReflTransGen (StrictWholeEnvy w X) s i := by
  classical
  let E := StrictWholeEnvy w X
  let R := Relation.TransGen E
  have : IsTrans Agent R := ⟨fun _ _ _ h1 h2 => h1.trans h2⟩
  have : Std.Irrefl R := ⟨hm.envy_acyclic⟩
  have hw : WellFounded R := Finite.wellFounded_of_trans_of_irrefl R
  refine hw.induction
    (C := fun i => ∃ s, SeedSource w X s ∧ Relation.ReflTransGen E s i) i ?_
  intro j ih
  by_cases hsource : SeedSource w X j
  · exact ⟨j,hsource,Relation.ReflTransGen.refl⟩
  · have hex : ∃ k, E k j := by
      by_contra! h
      exact hsource h
    obtain ⟨k,hk⟩ := hex
    obtain ⟨s,hs,hr⟩ := ih k (Relation.TransGen.single hk)
    exact ⟨s,hs,Relation.ReflTransGen.tail hr hk⟩

/-- A desired minimal reset is never reachable from its own source at
the bounded maximum. The count bound covers strictly smaller reset states. -/
theorem CoreBoundedMaximum.no_reachable_reset
    {w : Valuation} {B : Finset Good} {lower : Agent → ℝ}
    {bound : ℕ} {X : Agent → Finset Good}
    (hm : CoreBoundedMaximum w B lower bound X)
    (s i : Agent) (c q : Good) (A Z : Finset Good)
    (hpacket : X s = insert c A) (hcA : c ∉ A) (hqc : q ≠ c)
    (hcB : c ∈ B) (hq : ∀ j, q ∉ X j) (hqB : q ∉ B)
    (hZA : Z ⊆ A) (hsmall : Z.card < A.card)
    (hdesire : value w i (X i) < value w i (insert c (insert q Z)))
    (hheads : OldPaidHeads w X (insert c (insert q Z)))
    (hreach : Relation.ReflTransGen (StrictWholeEnvy w X) s i) : False := by
  have finish (L : List Agent) (hnd : (s :: L).Nodup)
      (hchain : List.IsChain (StrictWholeEnvy w X) (s :: L))
      (hlast : L.getLastD s = i) : False := by
    obtain ⟨Y,hY,hE,hload,hgains,hstrict⟩ := literal_source_reset_along_path
      w B X hm.eligible.1 hm.eligible.2.1 s i c q A Z hpacket hcA hqc
      hcB hq hqB hZA hsmall hdesire hheads L hnd hchain hlast
    exact hm.no_strict_receipt hY hE (hload.trans hm.eligible.2.2.1) hgains ⟨i,hstrict⟩
  by_cases hsi : s = i
  · subst i
    exact finish [] (by simp) (by simp) (by simp)
  · rcases Relation.reflTransGen_iff_eq_or_transGen.mp hreach with he | hp
    · exact hsi he.symm
    · obtain ⟨L,hnd,hchain,hlast⟩ := simple_chain_of_transGen hp hsi
      exact finish L hnd hchain hlast

theorem PartialCoreState.free_not_core
    {B : Finset Good} {X : Agent → Finset Good} (hX : PartialCoreState B X)
    {q : Good} (hq : ∀ i, q ∉ X i) : q ∉ B := by
  intro hqB
  obtain ⟨i,hi⟩ := hX.coreOwned q hqB
  exact hq i hi

theorem PartialCoreState.union_card
    {B : Finset Good} {X : Agent → Finset Good} (hX : PartialCoreState B X) :
    ((Finset.univ : Finset Agent).biUnion X).card = physicalLoad X := by
  rw [Finset.card_biUnion (fun i _ j _ hij => hX.disjoint i j hij)]
  rfl

theorem PartialCoreState.exists_free
    {B : Finset Good} {X : Agent → Finset Good} (hX : PartialCoreState B X)
    (hload : physicalLoad X < 9) : ∃ q, ∀ i, q ∉ X i := by
  classical
  let U := (Finset.univ : Finset Agent).biUnion X
  have hU : U.card = physicalLoad X := hX.union_card
  have hpos : 0 < ((Finset.univ : Finset Good) \ U).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ U),hU]
    simp only [Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨q,hq⟩ := Finset.card_pos.mp hpos
  refine ⟨q,?_⟩
  intro i hi
  exact (Finset.mem_sdiff.mp hq).2 (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,hi⟩)

theorem PartialCoreState.complete
    {B : Finset Good} {X : Agent → Finset Good} (hX : PartialCoreState B X)
    (hload : physicalLoad X = 9) : Complete X :=
  complete_of_disjoint_card X hX.disjoint hload

theorem PartialCoreState.append
    {B : Finset Good} {X : Agent → Finset Good} (hX : PartialCoreState B X)
    (s : Agent) (q : Good) (hq : ∀ i, q ∉ X i) :
    PartialCoreState B (appendFree X s q) := by
  have hqB : q ∉ B := hX.free_not_core hq
  have hQc : ∃! c, c ∈ B ∧ c ∈ insert q (X s) := by
    obtain ⟨c,hc,hu⟩ := hX.cores s
    refine ⟨c,⟨hc.1,Finset.mem_insert_of_mem hc.2⟩,?_⟩
    intro d hd
    rcases Finset.mem_insert.mp hd.2 with he | hdX
    · exact False.elim (hqB (he ▸ hd.1))
    · exact hu d ⟨hd.1,hdX⟩
  exact deliverPacket_state hX s s (Equiv.refl Agent) rfl (insert q (X s)) q hq
    (fun _ h => h) hQc (fun _ _ hg => Finset.mem_insert_of_mem hg)

theorem physicalLoad_append
    (X : Agent → Finset Good) (s : Agent) (q : Good) (hq : q ∉ X s) :
    physicalLoad (appendFree X s q) = physicalLoad X + 1 := by
  classical
  have hcard (i : Agent) :
      (appendFree X s q i).card = (X i).card + if i = s then 1 else 0 := by
    by_cases hi : i = s
    · subst i
      simp [appendFree,Finset.card_insert_of_notMem hq]
    · simp [appendFree,hi]
  unfold physicalLoad
  simp_rw [hcard]
  rw [Finset.sum_add_distrib]
  simp

theorem append_receipt_mono
    (w : Valuation) (hn : Nonnegative w) (X : Agent → Finset Good)
    (s : Agent) (q : Good) (hq : q ∉ X s) :
    ∀ i, value w i (X i) ≤ value w i (appendFree X s q i) := by
  intro i
  by_cases hi : i = s
  · subst i
    simp only [appendFree,ite_true]
    rw [value_insert w s q (X s) hq]
    linarith [hn s q]
  · simp [appendFree,hi]

theorem append_literalEFX_of_old_paid_heads
    (w : Valuation) (hn : Nonnegative w) (X : Agent → Finset Good)
    (hE : LiteralEFX w X) (s : Agent) (q : Good) (hq : q ∉ X s)
    (hheads : OldPaidHeads w X (insert q (X s))) :
    LiteralEFX w (appendFree X s q) :=
  deliverPacket_literalEFX w X hE (Equiv.refl Agent) s (insert q (X s))
    hheads (append_receipt_mono w hn X s q hq)

/-- At a bounded scalar maximum with exactly one strict whole-envy source,
every head of an appended physical low is already bought at the old prices. -/
theorem CoreBoundedMaximum.unique_source_append_heads
    {w : Valuation} {B : Finset Good} {lower : Agent → ℝ}
    {bound : ℕ} {X : Agent → Finset Good}
    (hm : CoreBoundedMaximum w B lower bound X) (hn : Nonnegative w)
    (hpremium : ∀ i c, c ∈ B → ∀ q, q ∉ B → w i q ≤ w i c)
    (s : Agent) (hs : SeedSource w X s)
    (honly : ∀ t, SeedSource w X t → t = s)
    (q : Good) (hq : ∀ i, q ∉ X i) :
    OldPaidHeads w X (insert q (X s)) := by
  intro j g hg
  by_contra! hbad
  obtain ⟨c,hc,_⟩ := hm.eligible.1.cores s
  let A := (X s).erase c
  have hpacket : X s = insert c A := (Finset.insert_erase hc.2).symm
  have hcA : c ∉ A := Finset.notMem_erase _ _
  have hqA : q ∉ A := fun h => hq s (Finset.mem_of_mem_erase h)
  have hqc : q ≠ c := fun h => hq s (h.symm ▸ hc.2)
  have hqB : q ∉ B := hm.eligible.1.free_not_core hq
  have hsource (i : Agent) : value w i (X s) ≤ value w i (X i) :=
    le_of_not_gt (hs i)
  obtain ⟨Z,hZA,hsmall,hdesire,hheads⟩ := exists_literal_source_reset
    w hn X s c q A hpacket hcA hqA hqc (fun i => hpremium i c hc.1 q hqB)
    hsource ⟨j,g,hg,hbad⟩
  obtain ⟨i,hi⟩ := hdesire
  obtain ⟨t,ht,hreach⟩ := hm.some_source_reaches i
  have hts : t = s := honly t ht
  subst t
  exact hm.no_reachable_reset s i c q A Z hpacket hcA hqc hc.1 hq hqB
    hZA hsmall hi hheads hreach

/-- Full completion of the unique-source sector when the selector admits
at most four used lows (eight total physical goods). The smaller minimal
reset stays inside this same selector, so no restoration callback is needed. -/
theorem CoreBoundedMaximum.unique_source_complete
    {w : Valuation} {B : Finset Good} {lower : Agent → ℝ}
    {X : Agent → Finset Good}
    (hm : CoreBoundedMaximum w B lower 8 X) (hn : Nonnegative w)
    (hpremium : ∀ i c, c ∈ B → ∀ q, q ∉ B → w i q ≤ w i c)
    (hs : ∃! s, SeedSource w X s) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y ∧
      ∀ i, value w i (X i) ≤ value w i (Y i) := by
  obtain ⟨s,hs,honly⟩ := hs
  obtain ⟨q,hq⟩ := hm.eligible.1.exists_free (by have := hm.eligible.2.2.1; omega)
  have hheads := hm.unique_source_append_heads hn hpremium s hs honly q hq
  have hstate := hm.eligible.1.append s q hq
  have hefx := append_literalEFX_of_old_paid_heads w hn X hm.eligible.2.1 s q (hq s) hheads
  have hload := physicalLoad_append X s q (hq s)
  have hgains := append_receipt_mono w hn X s q (hq s)
  have height : physicalLoad X = 8 := by
    by_contra hne
    have hl : physicalLoad (appendFree X s q) ≤ 8 := by
      have := hm.eligible.2.2.1
      omega
    exact hm.no_more_labels hstate hefx hl hgains (by omega)
  have hnine : physicalLoad (appendFree X s q) = 9 := by omega
  exact ⟨appendFree X s q,hstate.complete hnine,hefx,hstate.cores,hgains⟩

end Pro22TwoClans
