import Pro22TwoClans.StaffedSetup
import Pro22TwoClans.CommonPaidEdge

/-!
The pinned both-clans/disjoint-pair-markets route.  Physical outside labels
are retained through every crop and switch, including zero-price deletions.
UNCHECKED pending replay with Lean 4.36.0 and the pinned Mathlib commit.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

namespace BothClanMarkets

structure Context (v : Valuation) (x y : Good) (B : Agent → Finset Good) : Prop where
  nonnegative : Nonnegative v
  distinct : x ≠ y
  favorite : ∀ i, Favorite v i (twoClanAnchors x y i)
  paid : ∀ i, NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i (B i)
  disjointX : Disjoint (B 0) (B 1)
  disjointY : Disjoint (B 2) (B 3)

def core (B : Agent → Finset Good) : Finset Good := B 0 ∪ B 1

def outside (x y : Good) (B : Agent → Finset Good) : Finset Good :=
  pureGoods x y \ core B

private theorem pure_comm (x y : Good) : pureGoods y x = pureGoods x y := by
  ext g
  simp only [mem_pureGoods]
  tauto

theorem Context.core_card {v : Valuation} {x y : Good} {B : Agent → Finset Good}
    (h : Context v x y B) : (core B).card = 4 := by
  rw [core,Finset.card_union_of_disjoint h.disjointX,(h.paid 0).2.1,(h.paid 1).2.1]

theorem Context.core_pure {v : Valuation} {x y : Good} {B : Agent → Finset Good}
    (h : Context v x y B) : core B ⊆ pureGoods x y :=
  Finset.union_subset (h.paid 0).1 (h.paid 1).1

theorem Context.outside_card {v : Valuation} {x y : Good} {B : Agent → Finset Good}
    (h : Context v x y B) : (outside x y B).card = 3 := by
  rw [outside,Finset.card_sdiff_of_subset h.core_pure,pureGoods_card h.distinct,h.core_card]

theorem opposite_pair_exit {v : Valuation} {x y : Good} {B : Agent → Finset Good}
    (h : Context v x y B) {i j : Agent}
    (hcross : twoClanAnchors x y i ≠ twoClanAnchors x y j)
    {T U : Finset Good}
    (hT : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i T)
    (hU : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) j U)
    (hd : Disjoint T U) : HasCompleteEFX v := by
  fin_cases i <;> fin_cases j
  all_goals first
    | exact False.elim (hcross rfl)
    | exact opposite_paid_pairs h.nonnegative x y h.distinct h.favorite
        (Or.inl rfl) (Or.inl rfl) hT hU hd
    | exact opposite_paid_pairs h.nonnegative x y h.distinct h.favorite
        (Or.inl rfl) (Or.inr rfl) hT hU hd
    | exact opposite_paid_pairs h.nonnegative x y h.distinct h.favorite
        (Or.inr rfl) (Or.inl rfl) hT hU hd
    | exact opposite_paid_pairs h.nonnegative x y h.distinct h.favorite
        (Or.inr rfl) (Or.inr rfl) hT hU hd
    | exact opposite_paid_pairs h.nonnegative x y h.distinct h.favorite
        (Or.inl rfl) (Or.inl rfl) hU hT hd.symm
    | exact opposite_paid_pairs h.nonnegative x y h.distinct h.favorite
        (Or.inl rfl) (Or.inr rfl) hU hT hd.symm
    | exact opposite_paid_pairs h.nonnegative x y h.distinct h.favorite
        (Or.inr rfl) (Or.inl rfl) hU hT hd.symm
    | exact opposite_paid_pairs h.nonnegative x y h.distinct h.favorite
        (Or.inr rfl) (Or.inr rfl) hU hT hd.symm

theorem Context.other_core {v : Valuation} {x y : Good} {B : Agent → Finset Good}
    (h : Context v x y B) (hno : ¬ HasCompleteEFX v) : B 2 ∪ B 3 = core B := by
  have h2 := staffed_opposite_paid_subset_core h.nonnegative h.distinct h.favorite hno
    (h.paid 0) (h.paid 1) h.disjointX 2 (Or.inl rfl) (h.paid 2)
  have h3 := staffed_opposite_paid_subset_core h.nonnegative h.distinct h.favorite hno
    (h.paid 0) (h.paid 1) h.disjointX 3 (Or.inr rfl) (h.paid 3)
  apply Finset.eq_of_subset_of_card_le (Finset.union_subset h2 h3)
  rw [Finset.card_union_of_disjoint h.disjointY,(h.paid 2).2.1,(h.paid 3).2.1,
    ]
  exact h.core_card.le

theorem Context.mate_disjoint {v : Valuation} {x y : Good} {B : Agent → Finset Good}
    (h : Context v x y B) (i : Agent) : Disjoint (B i) (B (clanMate i)) := by
  fin_cases i
  · exact h.disjointX
  · exact h.disjointX.symm
  · exact h.disjointY
  · exact h.disjointY.symm

theorem Context.mate_core {v : Valuation} {x y : Good} {B : Agent → Finset Good}
    (h : Context v x y B) (hno : ¬ HasCompleteEFX v) (i : Agent) :
    B i ∪ B (clanMate i) = core B := by
  fin_cases i
  · rfl
  · exact Finset.union_comm _ _
  · exact h.other_core hno
  · exact (Finset.union_comm _ _).trans (h.other_core hno)

theorem Context.bank_core {v : Valuation} {x y : Good} {B : Agent → Finset Good}
    (h : Context v x y B) (hno : ¬ HasCompleteEFX v) (i : Agent) : B i ⊆ core B := by
  rw [← h.mate_core hno i]
  exact Finset.subset_union_left

private def otherRow : Agent → Agent := ![2,2,0,0]

private theorem otherRow_cross {x y : Good} (hxy : x ≠ y) (i : Agent) :
    twoClanAnchors x y i ≠ twoClanAnchors x y (otherRow i) := by
  fin_cases i <;> first | exact hxy | exact hxy.symm

theorem paid_subset_core {v : Valuation} {x y : Good} {B : Agent → Finset Good}
    (h : Context v x y B) (hno : ¬ HasCompleteEFX v) (i : Agent)
    {T : Finset Good}
    (hT : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i T) :
    T ⊆ core B := by
  let j := otherRow i
  have hc : twoClanAnchors x y i ≠ twoClanAnchors x y j := otherRow_cross h.distinct i
  have hc' : twoClanAnchors x y i ≠ twoClanAnchors x y (clanMate j) := by
    simpa only [clanMate_native] using hc
  have meet (k : Agent) (hk : twoClanAnchors x y i ≠ twoClanAnchors x y k) :
      ∃ a, a ∈ T ∧ a ∈ B k := by
    apply Finset.not_disjoint_iff.mp
    exact fun hd => hno (opposite_pair_exit h hk hT (h.paid k) hd)
  obtain ⟨a,ha,haB⟩ := meet j hc
  obtain ⟨b,hb,hbB⟩ := meet (clanMate j) hc'
  have hab : a ≠ b := fun he =>
    Finset.disjoint_left.mp (h.mate_disjoint j) haB (he.symm ▸ hbB)
  have heq : T = {a,b} := by
    symm
    apply Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨ha,Finset.singleton_subset_iff.mpr hb⟩)
    simp [Finset.card_insert_of_notMem,hab,hT.2.1]
  rw [heq]
  exact Finset.insert_subset_iff.mpr ⟨h.bank_core hno j haB,
    Finset.singleton_subset_iff.mpr (h.bank_core hno (clanMate j) hbB)⟩

theorem exterior_pair_cap {v : Valuation} {x y : Good} {B : Agent → Finset Good}
    (h : Context v x y B) (hno : ¬ HasCompleteEFX v) (i : Agent)
    {T : Finset Good} (hT : T ⊆ pureGoods x y) (hcT : T.card = 2)
    {t : Good} (ht : t ∈ T) (htO : t ∈ outside x y B) :
    value v i T < v i (twoClanAnchors x y i) := by
  by_contra! hpay
  exact (Finset.mem_sdiff.mp htO).2 (paid_subset_core h hno i ⟨hT,hcT,hpay⟩ ht)

theorem opposite_raw_cap {v : Valuation} {x y : Good} {B : Agent → Finset Good}
    (h : Context v x y B) (hno : ¬ HasCompleteEFX v) (i j : Agent)
    (hc : twoClanAnchors x y i ≠ twoClanAnchors x y j) :
    value v i (B j) < v i (twoClanAnchors x y i) := by
  by_contra! hpay
  have hc' : twoClanAnchors x y i ≠ twoClanAnchors x y (clanMate j) := by
    simpa only [clanMate_native] using hc
  exact hno (opposite_pair_exit h hc' ⟨(h.paid j).1,(h.paid j).2.1,hpay⟩
    (h.paid (clanMate j)) (h.mate_disjoint j))

theorem mate_raw_cap {v : Valuation} {x y : Good} {B : Agent → Finset Good}
    (h : Context v x y B) (hno : ¬ HasCompleteEFX v) (i : Agent) :
    value v i (B (clanMate i)) < v i (twoClanAnchors x y i) := by
  let j := otherRow i
  have hc : twoClanAnchors x y i ≠ twoClanAnchors x y j := otherRow_cross h.distinct i
  have hc' : twoClanAnchors x y i ≠ twoClanAnchors x y (clanMate j) := by
    simpa only [clanMate_native] using hc
  have h0 := opposite_raw_cap h hno i j hc
  have h1 := opposite_raw_cap h hno i (clanMate j) hc'
  have hv (k : Agent) : value v i (B k) + value v i (B (clanMate k)) =
      value v i (core B) := by
    rw [← h.mate_core hno k]
    exact (Finset.sum_union (h.mate_disjoint k)).symm
  have hpay := (h.paid i).2.2
  linarith [hv i,hv j]

private def flipRows : Equiv.Perm Agent := (Equiv.swap 0 2).trans (Equiv.swap 1 3)

theorem Context.flip {v : Valuation} {x y : Good} {B : Agent → Finset Good}
    (h : Context v x y B) :
    Context (fun i g => v (flipRows i) g) y x (fun i => B (flipRows i)) := by
  refine ⟨fun i g => h.nonnegative (flipRows i) g,h.distinct.symm,?_,?_,?_,?_⟩
  · intro i
    fin_cases i
    · simpa [flipRows,twoClanAnchors,Favorite,Equiv.swap_apply_def] using h.favorite 2
    · simpa [flipRows,twoClanAnchors,Favorite,Equiv.swap_apply_def] using h.favorite 3
    · simpa [flipRows,twoClanAnchors,Favorite,Equiv.swap_apply_def] using h.favorite 0
    · simpa [flipRows,twoClanAnchors,Favorite,Equiv.swap_apply_def] using h.favorite 1
  · intro i
    fin_cases i
    · simpa [flipRows,twoClanAnchors,NativePaidPair,pure_comm,value,Equiv.swap_apply_def] using h.paid 2
    · simpa [flipRows,twoClanAnchors,NativePaidPair,pure_comm,value,Equiv.swap_apply_def] using h.paid 3
    · simpa [flipRows,twoClanAnchors,NativePaidPair,pure_comm,value,Equiv.swap_apply_def] using h.paid 0
    · simpa [flipRows,twoClanAnchors,NativePaidPair,pure_comm,value,Equiv.swap_apply_def] using h.paid 1
  · simpa [flipRows,Equiv.swap_apply_def] using h.disjointY
  · simpa [flipRows,Equiv.swap_apply_def] using h.disjointX

theorem foreign_pad_cap {v : Valuation} {x y : Good} {B : Agent → Finset Good}
    (h : Context v x y B) (hno : ¬ HasCompleteEFX v) (i : Agent)
    {t : Good} (ht : t ∈ outside x y B) :
    v i (twoClanAnchors y x i) + v i t < v i (twoClanAnchors x y i) := by
  have hO : outside y x (fun i => B (flipRows i)) = outside x y B := by
    change pureGoods y x \ (B 2 ∪ B 3) = pureGoods x y \ core B
    rw [pure_comm,h.other_core hno]
  have ht' : t ∈ bankExterior y x (B (flipRows 0)) (B (flipRows 1)) := by
    change t ∈ outside y x (fun i => B (flipRows i))
    rw [hO]
    exact ht
  have hno' : ¬ HasCompleteEFX (fun i g => v (flipRows i) g) :=
    fun hh => hno (unpermute_rows_complete_efx flipRows hh)
  fin_cases i
  · have hh := staffed_opposite_foreign_pad_cap h.flip.nonnegative h.flip.distinct
      h.flip.favorite hno' (h.flip.paid 0) (h.flip.paid 1) h.flip.disjointX
      2 (Or.inl rfl) (t := t) ht'
    simpa [flipRows,twoClanAnchors,Equiv.swap_apply_def] using hh
  · have hh := staffed_opposite_foreign_pad_cap h.flip.nonnegative h.flip.distinct
      h.flip.favorite hno' (h.flip.paid 0) (h.flip.paid 1) h.flip.disjointX
      3 (Or.inr rfl) (t := t) ht'
    simpa [flipRows,twoClanAnchors,Equiv.swap_apply_def] using hh
  · exact staffed_opposite_foreign_pad_cap h.nonnegative h.distinct h.favorite hno
      (h.paid 0) (h.paid 1) h.disjointX 2 (Or.inl rfl) ht
  · exact staffed_opposite_foreign_pad_cap h.nonnegative h.distinct h.favorite hno
      (h.paid 0) (h.paid 1) h.disjointX 3 (Or.inr rfl) ht

/-- Two actual atoms cannot both lie in a core intersection of size at most one. -/
theorem sparse_pair_has_outside {x y : Good} {B : Agent → Finset Good}
    {T S : Finset Good} (hT : T ⊆ pureGoods x y) (hS : S ⊆ T)
    (hcS : S.card = 2) (hcore : (T ∩ core B).card ≤ 1) :
    ∃ t, t ∈ S ∧ t ∈ outside x y B := by
  have hn : ¬ S ⊆ core B := by
    intro hs
    have hh : S ⊆ T ∩ core B := Finset.subset_inter hS hs
    have hh' := Finset.card_le_card hh
    omega
  obtain ⟨t,ht,htc⟩ : ∃ t ∈ S, t ∉ core B := by
    by_contra! hw
    exact hn hw
  exact ⟨t,ht,Finset.mem_sdiff.mpr ⟨hT (hS ht),htc⟩⟩

theorem sparse_avoids_opposite_bank
    {v : Valuation} {x y : Good} {B : Agent → Finset Good}
    (h : Context v x y B) (hno : ¬ HasCompleteEFX v) (i : Agent)
    {T : Finset Good} (hsparse : (T ∩ core B).card ≤ 1) :
    ∃ j, twoClanAnchors x y i ≠ twoClanAnchors x y j ∧ Disjoint T (B j) := by
  let j := otherRow i
  have hc : twoClanAnchors x y i ≠ twoClanAnchors x y j := otherRow_cross h.distinct i
  by_cases hd : Disjoint T (B j)
  · exact ⟨j,hc,hd⟩
  have hc' : twoClanAnchors x y i ≠ twoClanAnchors x y (clanMate j) := by
    simpa only [clanMate_native] using hc
  refine ⟨clanMate j,hc',?_⟩
  by_contra hd'
  obtain ⟨a,ha,haB⟩ := Finset.not_disjoint_iff.mp hd
  obtain ⟨b,hb,hbB⟩ := Finset.not_disjoint_iff.mp hd'
  have hab : a ≠ b := fun he =>
    Finset.disjoint_left.mp (h.mate_disjoint j) haB (he.symm ▸ hbB)
  have hsub : ({a,b} : Finset Good) ⊆ T ∩ core B :=
    Finset.insert_subset_iff.mpr
      ⟨Finset.mem_inter.mpr ⟨ha,h.bank_core hno j haB⟩,
       Finset.singleton_subset_iff.mpr
        (Finset.mem_inter.mpr ⟨hb,h.bank_core hno (clanMate j) hbB⟩)⟩
  have hcard := Finset.card_le_card hsub
  have htwo : ({a,b} : Finset Good).card = 2 := by
    simp [Finset.card_insert_of_notMem,hab]
  omega

/-- A funded pure triple with at most one core atom is an actual complete exit. -/
theorem sparse_triple_exit
    {v : Valuation} {x y : Good} {B : Agent → Finset Good}
    (h : Context v x y B) (hno : ¬ HasCompleteEFX v) (i : Agent)
    {T : Finset Good} (hT : T ⊆ pureGoods x y) (hcT : T.card = 3)
    (hsparse : (T ∩ core B).card ≤ 1)
    (hpay : v i (twoClanAnchors x y i) ≤ value v i T) : HasCompleteEFX v := by
  obtain ⟨j,hcross,hd⟩ := sparse_avoids_opposite_bank h hno i hsparse
  obtain ⟨hij,hiM,hiMj,hjMi,hjM,hMM⟩ := opposite_clan_roles hcross
  have hTU : T ∪ B j ⊆ pureGoods x y := Finset.union_subset hT (h.paid j).1
  have hpc := native_not_in_pure (clanMate i) hTU
  have hpd := native_not_in_pure (clanMate j) hTU
  have hpdiff : twoClanAnchors x y (clanMate i) ≠
      twoClanAnchors x y (clanMate j) := by
    simpa only [clanMate_native] using hcross
  apply complete_two_funded_banks h.nonnegative h.favorite hij hiM hiMj hjMi hjM hMM
    T (B j) (by rw [hcT,(h.paid j).2.1]) hd hpay (h.paid j).2.2
    hpc hpd hpdiff
  · intro k g hg
    have hcard : (T.erase g).card = 2 := by rw [Finset.card_erase_of_mem hg,hcT]
    obtain ⟨t,ht,htO⟩ := sparse_pair_has_outside hT (Finset.erase_subset g T)
      hcard hsparse
    exact (exterior_pair_cap h hno k ((Finset.erase_subset g T).trans hT)
      hcard ht htO).le
  · intro k g hg
    exact small_bundle_head_le_favorite v h.nonnegative k _ (h.favorite k) (B j)
      (by rw [(h.paid j).2.1]) g hg

theorem sparse_triple_cap
    {v : Valuation} {x y : Good} {B : Agent → Finset Good}
    (h : Context v x y B) (hno : ¬ HasCompleteEFX v) (i : Agent)
    {T : Finset Good} (hT : T ⊆ pureGoods x y) (hcT : T.card = 3)
    (hsparse : (T ∩ core B).card ≤ 1) :
    value v i T < v i (twoClanAnchors x y i) := by
  by_contra! hpay
  exact hno (sparse_triple_exit h hno i hT hcT hsparse hpay)

theorem quartet_heads
    {v : Valuation} {x y : Good} {B : Agent → Finset Good}
    (h : Context v x y B) (hno : ¬ HasCompleteEFX v)
    {c : Good} (hc : c ∈ core B) (i : Agent) :
    HeadBound v i (insert c (outside x y B)) (v i (twoClanAnchors x y i)) := by
  have hcO : c ∉ outside x y B := fun hh => (Finset.mem_sdiff.mp hh).2 hc
  have hQp : insert c (outside x y B) ⊆ pureGoods x y :=
    Finset.insert_subset_iff.mpr ⟨h.core_pure hc,fun _ hh => (Finset.mem_sdiff.mp hh).1⟩
  have hQc : (insert c (outside x y B)).card = 4 := by
    rw [Finset.card_insert_of_notMem hcO,h.outside_card]
  intro g hg
  have hcH : ((insert c (outside x y B)).erase g).card = 3 := by
    rw [Finset.card_erase_of_mem hg,hQc]
  have hsparse : (((insert c (outside x y B)).erase g) ∩ core B).card ≤ 1 := by
    have hsub : ((insert c (outside x y B)).erase g) ∩ core B ⊆ {c} := by
      intro a ha
      obtain ⟨haQ,haC⟩ := Finset.mem_inter.mp ha
      rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase haQ) with he | he
      · exact Finset.mem_singleton.mpr he
      · exact False.elim ((Finset.mem_sdiff.mp he).2 haC)
    simpa using Finset.card_le_card hsub
  exact (sparse_triple_cap h hno i
    ((Finset.erase_subset _ _).trans hQp) hcH hsparse).le

private noncomputable def rowPerm (a b c d : Agent)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : Equiv.Perm Agent := by
  let f : Agent → Agent := ![a,b,c,d]
  apply Equiv.ofBijective f
  constructor
  · intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [f,hab.symm,hac.symm,had.symm,
      hbc.symm,hbd.symm,hcd.symm]
  · intro i
    rcases four_rows_cover a b c d hab hac had hbc hbd hcd i with he | he | he | he
    · exact ⟨0,by simpa [f] using he.symm⟩
    · exact ⟨1,by simpa [f] using he.symm⟩
    · exact ⟨2,by simpa [f] using he.symm⟩
    · exact ⟨3,by simpa [f] using he.symm⟩

private theorem rowPerm_apply (a b c d : Agent)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (i : Agent) :
    rowPerm a b c d hab hac had hbc hbd hcd i = (![a,b,c,d] : Agent → Agent) i := rfl

private theorem four_role_completion
    {v : Valuation} {a b c d : Agent}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {P : Agent → Finset Good} (hc : Complete P)
    (hheads : ∀ i j, HeadBound v ((![a,b,c,d] : Agent → Agent) i)
      (P j) (value v ((![a,b,c,d] : Agent → Agent) i) (P i))) : HasCompleteEFX v := by
  let e := rowPerm a b c d hab hac had hbc hbd hcd
  apply unpermute_rows_complete_efx e
  refine ⟨P,hc,?_⟩
  intro i j g hg
  change value v (e i) ((P j).erase g) ≤ value v (e i) (P i)
  simpa only [e,rowPerm_apply] using hheads i j g hg

private theorem small_heads_of_atom_caps
    {v : Valuation} (i : Agent) {S : Finset Good} (hc : S.card ≤ 2)
    {b : ℝ} (hb : 0 ≤ b) (hatoms : ∀ g ∈ S, v i g ≤ b) : HeadBound v i S b := by
  intro g hg
  have hh : (S.erase g).card ≤ 1 := by
    rw [Finset.card_erase_of_mem hg]
    omega
  by_cases he : (S.erase g).card = 0
  · rw [Finset.card_eq_zero.mp he,value_empty]
    exact hb
  · have he' : (S.erase g).card = 1 := by omega
    obtain ⟨t,ht⟩ := Finset.card_eq_one.mp he'
    have htS : t ∈ S := Finset.mem_of_mem_erase (by rw [ht]; simp)
    rw [ht]
    simpa [value] using hatoms t htS

private theorem quartet_pair_stock
    {x y d : Good} (hxy : x ≠ y) {Q U : Finset Good}
    (hQ : Q ⊆ pureGoods x y) (hU : U ⊆ pureGoods x y)
    (hcQ : Q.card = 4) (hcU : U.card = 2) (hd : Disjoint Q U)
    (hdp : d ∈ pureGoods x y) (hdQ : d ∉ Q) (hdU : d ∉ U) :
    Complete (![Q,{x},U,{y,d}] : Agent → Finset Good) := by
  have hxQ : x ∉ Q := fun hh => (mem_pureGoods.mp (hQ hh)).1 rfl
  have hyQ : y ∉ Q := fun hh => (mem_pureGoods.mp (hQ hh)).2 rfl
  have hxU : x ∉ U := fun hh => (mem_pureGoods.mp (hU hh)).1 rfl
  have hyU : y ∉ U := fun hh => (mem_pureGoods.mp (hU hh)).2 rfl
  have hdx := (mem_pureGoods.mp hdp).1
  have hdy := (mem_pureGoods.mp hdp).2
  have hQx : Disjoint Q ({x} : Finset Good) := by simpa using hxQ
  have hUx : Disjoint U ({x} : Finset Good) := by simpa using hxU
  have hQD : Disjoint Q ({y,d} : Finset Good) := by simp [hyQ,hdQ]
  have hUD : Disjoint U ({y,d} : Finset Good) := by simp [hyU,hdU]
  have hxD : Disjoint ({x} : Finset Good) {y,d} := by simp [hxy,hdx.symm]
  apply complete_of_disjoint_card
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | contradiction
      | exact hd
      | exact hd.symm
      | exact hQx
      | exact hQx.symm
      | exact hUx
      | exact hUx.symm
      | exact hQD
      | exact hQD.symm
      | exact hUD
      | exact hUD.symm
      | exact hxD
      | exact hxD.symm
  · rw [Fin.sum_univ_four]
    change Q.card + ({x} : Finset Good).card + U.card + ({y,d} : Finset Good).card = 9
    simp [hcQ,hcU,Finset.card_insert_of_notMem,hdy.symm]

private theorem cross_foreign {x y : Good} {i j : Agent}
    (hc : twoClanAnchors x y i ≠ twoClanAnchors x y j) :
    twoClanAnchors x y j = twoClanAnchors y x i := by
  fin_cases i <;> fin_cases j
  all_goals first | rfl | exact False.elim (hc rfl)

/-- Spend a one-core quartet whenever it covers the foreign favorite.
Its native mate is bare, so this test does not require a native-funded quartet. -/
theorem quartet_exit
    {v : Valuation} {x y : Good} {B : Agent → Finset Good}
    (h : Context v x y B) (hno : ¬ HasCompleteEFX v) (i : Agent)
    {c : Good} (hc : c ∈ core B) (hmax : ∀ a ∈ core B, v i a ≤ v i c)
    (hpay : v i (twoClanAnchors y x i) ≤ value v i (insert c (outside x y B))) :
    HasCompleteEFX v := by
  classical
  have hsparse : (({c} : Finset Good) ∩ core B).card ≤ 1 := by
    simpa using Finset.card_le_card (Finset.inter_subset_left :
      ({c} : Finset Good) ∩ core B ⊆ {c})
  obtain ⟨j,hcross,hdis⟩ := sparse_avoids_opposite_bank h hno i hsparse
  have hcB : c ∉ B j := fun hh => Finset.disjoint_left.mp hdis (by simp) hh
  have hsub : insert c (B j) ⊆ core B :=
    Finset.insert_subset_iff.mpr ⟨hc,h.bank_core hno j⟩
  have hrem : (core B \ insert c (B j)).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub,h.core_card,
      Finset.card_insert_of_notMem hcB,(h.paid j).2.1]
  obtain ⟨d,hd⟩ := Finset.card_eq_one.mp hrem
  have hdm : d ∈ core B \ insert c (B j) := by rw [hd]; simp
  have hdcore := (Finset.mem_sdiff.mp hdm).1
  have hdn := (Finset.mem_sdiff.mp hdm).2
  have hdc : d ≠ c := fun he => hdn (by simp [he])
  have hdB : d ∉ B j := fun hh => hdn (Finset.mem_insert_of_mem hh)
  let Q := insert c (outside x y B)
  have hcO : c ∉ outside x y B := fun hh => (Finset.mem_sdiff.mp hh).2 hc
  have hQpure : Q ⊆ pureGoods x y := Finset.insert_subset_iff.mpr
    ⟨h.core_pure hc,fun _ hh => (Finset.mem_sdiff.mp hh).1⟩
  have hQcard : Q.card = 4 := by
    rw [Finset.card_insert_of_notMem hcO,h.outside_card]
  have hdQ : d ∉ Q := by
    intro hh
    rcases Finset.mem_insert.mp hh with he | he
    · exact hdc he
    · exact (Finset.mem_sdiff.mp he).2 hdcore
  have hQB : Disjoint Q (B j) := by
    apply Finset.disjoint_left.mpr
    intro g hg hgB
    rcases Finset.mem_insert.mp hg with he | he
    · exact hcB (he ▸ hgB)
    · exact (Finset.mem_sdiff.mp he).2 (h.bank_core hno j hgB)
  let n := twoClanAnchors x y i
  let f := twoClanAnchors y x i
  have hnf : n ≠ f := by fin_cases i <;> first | exact h.distinct | exact h.distinct.symm
  have hL : pureGoods n f = pureGoods x y := by
    fin_cases i <;> simp [n,f,twoClanAnchors,pure_comm]
  have hstock : Complete (![Q,{n},B j,{f,d}] : Agent → Finset Good) :=
    quartet_pair_stock hnf (by simpa only [hL] using hQpure)
      (by simpa only [hL] using (h.paid j).1) hQcard (h.paid j).2.1 hQB
      (by simpa only [hL] using h.core_pure hdcore) hdQ hdB
  have hjn : twoClanAnchors x y j = f := cross_foreign hcross
  have hdN : d ≠ f := by
    have hh := mem_pureGoods.mp (show d ∈ pureGoods n f by
      simpa only [hL] using h.core_pure hdcore)
    exact hh.2
  have hcv : v i c ≤ value v i Q := by
    rw [value_insert v i c (outside x y B) hcO]
    linarith [value_nonnegative v h.nonnegative i (outside x y B)]
  obtain ⟨hij,hiM,hiMj,hjMi,hjM,hMM⟩ := opposite_clan_roles hcross
  apply four_role_completion hiM hij hiMj hjMi.symm hMM hjM hstock
  let P : Agent → Finset Good := ![Q,{n},B j,{f,d}]
  let rows : Agent → Agent := ![i,clanMate i,j,clanMate j]
  have floors (r : Agent) (hr : r ≠ 0) :
      v (rows r) (twoClanAnchors x y (rows r)) ≤ value v (rows r) (P r) := by
    fin_cases r
    · exact False.elim (hr rfl)
    · simp [rows,P,n,clanMate_native,value]
    · exact (h.paid j).2.2
    · change v (clanMate j) (twoClanAnchors x y (clanMate j)) ≤
        value v (clanMate j) ({f,d} : Finset Good)
      rw [clanMate_native,hjn]
      simp only [value,Finset.sum_pair hdN.symm]
      linarith [h.nonnegative (clanMate j) d]
  have small (s : Agent) (hs : s ≠ 0) : (P s).card ≤ 2 := by
    fin_cases s
    · exact False.elim (hs rfl)
    · simp [P]
    · exact (h.paid j).2.1.le
    · exact Finset.card_le_two
  intro r s
  change HeadBound v (rows r) (P s) (value v (rows r) (P r))
  by_cases hr : r = 0
  · subst r
    fin_cases s
    · exact fun g hg => value_erase_le v h.nonnegative i Q g hg
    · intro g hg
      have he : g = n := Finset.mem_singleton.mp hg
      subst g
      simpa [P,rows] using value_nonnegative v h.nonnegative i Q
    · apply small_heads_of_atom_caps i (h.paid j).2.1.le
        (value_nonnegative v h.nonnegative i Q)
      intro g hg
      exact (hmax g (h.bank_core hno j hg)).trans hcv
    · apply small_heads_of_atom_caps i Finset.card_le_two
        (value_nonnegative v h.nonnegative i Q)
      intro g hg
      rcases Finset.mem_insert.mp hg with he | he
      · simpa only [he] using hpay
      · have he' : g = d := Finset.mem_singleton.mp he
        subst g
        exact (hmax d hdcore).trans hcv
  · by_cases hs : s = 0
    · subst s
      exact fun g hg => (quartet_heads h hno hc (rows r) g hg).trans (floors r hr)
    · exact fun g hg =>
        (small_bundle_head_le_favorite v h.nonnegative (rows r) _ (h.favorite (rows r))
          (P s) (small s hs) g hg).trans (floors r hr)

/-- In the final switch sector, every core atom plus all three outside
labels lies strictly below the foreign favorite at every row. -/
theorem foreign_high
    {v : Valuation} {x y : Good} {B : Agent → Finset Good}
    (h : Context v x y B) (hno : ¬ HasCompleteEFX v) (i : Agent)
    (a : Good) (ha : a ∈ core B) :
    v i a + value v i (outside x y B) < v i (twoClanAnchors y x i) := by
  obtain ⟨c,hc,hmax⟩ := Finset.exists_max_image (core B) (v i)
    (Finset.card_pos.mp (by rw [h.core_card]; decide))
  have hcO : c ∉ outside x y B := fun hh => (Finset.mem_sdiff.mp hh).2 hc
  have hstrict : value v i (insert c (outside x y B)) <
      v i (twoClanAnchors y x i) := by
    by_contra! hpay
    exact hno (quartet_exit h hno i hc hmax hpay)
  rw [value_insert v i c (outside x y B) hcO] at hstrict
  linarith [hmax a ha]

theorem outside_below_foreign
    {v : Valuation} {x y : Good} {B : Agent → Finset Good}
    (h : Context v x y B) (hno : ¬ HasCompleteEFX v) (i : Agent) :
    value v i (outside x y B) < v i (twoClanAnchors y x i) := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (by rw [h.core_card]; decide : 0 < (core B).card)
  linarith [foreign_high h hno i a ha,h.nonnegative i a]

private theorem atom_le_value {v : Valuation} (hn : Nonnegative v) (i : Agent)
    {S : Finset Good} {g : Good} (hg : g ∈ S) : v i g ≤ value v i S := by
  simpa [value] using value_subset_monotone hn i (Finset.singleton_subset_iff.mpr hg)

theorem nonowner_raw_cap
    {v : Valuation} {x y : Good} {B : Agent → Finset Good}
    (h : Context v x y B) (hno : ¬ HasCompleteEFX v) (i j : Agent) (hij : i ≠ j) :
    value v i (B j) < v i (twoClanAnchors x y i) := by
  by_cases hc : twoClanAnchors x y i = twoClanAnchors x y j
  · have hj : j = clanMate i := by
      fin_cases i <;> fin_cases j <;> simp_all [clanMate,twoClanAnchors,h.distinct,h.distinct.symm]
    simpa only [hj] using mate_raw_cap h hno i
  · exact opposite_raw_cap h hno i j hc

theorem padded_bank_cap
    {v : Valuation} {x y : Good} {B : Agent → Finset Good}
    (h : Context v x y B) (hno : ¬ HasCompleteEFX v) (i j : Agent) (hij : i ≠ j)
    {t : Good} (ht : t ∈ outside x y B) :
    HeadBound v i (insert t (B j)) (v i (twoClanAnchors x y i)) := by
  have htB : t ∉ B j := fun hh => (Finset.mem_sdiff.mp ht).2 (h.bank_core hno j hh)
  apply head_insert_pair_le i (h.paid j).2.1 t htB _ (nonowner_raw_cap h hno i j hij).le
  intro a ha
  have hta : t ≠ a := fun he => htB (he.symm ▸ ha)
  have hpure : ({t,a} : Finset Good) ⊆ pureGoods x y :=
    Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp ht).1,
      Finset.singleton_subset_iff.mpr ((h.paid j).1 ha)⟩
  have hcard : ({t,a} : Finset Good).card = 2 := by
    simp [Finset.card_insert_of_notMem,hta]
  simpa [value,hta] using
    (exterior_pair_cap h hno i hpure hcard (Finset.mem_insert_self t {a}) ht).le

theorem padded_bank_from_foreign
    {v : Valuation} {x y : Good} {B : Agent → Finset Good}
    (h : Context v x y B) (hno : ¬ HasCompleteEFX v) (i j : Agent)
    {t : Good} (ht : t ∈ outside x y B) {b : ℝ}
    (hraw : value v i (B j) ≤ b) (hforeign : v i (twoClanAnchors y x i) ≤ b) :
    HeadBound v i (insert t (B j)) b := by
  have htB : t ∉ B j := fun hh => (Finset.mem_sdiff.mp ht).2 (h.bank_core hno j hh)
  apply head_insert_pair_le i (h.paid j).2.1 t htB b hraw
  intro a ha
  have hm := foreign_high h hno i a (h.bank_core hno j ha)
  have htval := atom_le_value h.nonnegative i ht
  linarith

theorem foreign_two_heads
    {v : Valuation} {x y : Good} {B : Agent → Finset Good}
    (h : Context v x y B) (hno : ¬ HasCompleteEFX v) (i : Agent)
    {S : Finset Good} (hS : S ⊆ outside x y B) (hcS : S.card = 2) :
    HeadBound v i (insert (twoClanAnchors y x i) S) (v i (twoClanAnchors x y i)) := by
  have hSp : S ⊆ pureGoods x y := fun _ hs => (Finset.mem_sdiff.mp (hS hs)).1
  have hfS : twoClanAnchors y x i ∉ S := by
    intro hh
    have hn := mem_pureGoods.mp (hSp hh)
    fin_cases i <;> simp [twoClanAnchors] at hn
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (by rw [hcS]; decide : 0 < S.card)
  apply head_insert_pair_le i hcS _ hfS _
    (exterior_pair_cap h hno i hSp hcS ht (hS ht)).le
  intro a ha
  exact (foreign_pad_cap h hno i (hS ha)).le

private theorem buys_singleton {v : Valuation} (hn : Nonnegative v)
    (i : Agent) (S : Finset Good) (a : Good) : Buys v i S {a} := by
  intro g hg
  have he : g = a := Finset.mem_singleton.mp hg
  subst g
  simpa using value_nonnegative v hn i S

private theorem padded_bank_floor
    {v : Valuation} {x y : Good} {B : Agent → Finset Good}
    (h : Context v x y B) (hno : ¬ HasCompleteEFX v) (i : Agent)
    {t : Good} (ht : t ∈ outside x y B) :
    v i (twoClanAnchors x y i) ≤ value v i (insert t (B i)) := by
  have htB : t ∉ B i := fun hh => (Finset.mem_sdiff.mp ht).2 (h.bank_core hno i hh)
  rw [value_insert v i t (B i) htB]
  linarith [(h.paid i).2.2,h.nonnegative i t]

private theorem opposite_exterior_eq
    {v : Valuation} {x y : Good} {B : Agent → Finset Good}
    (h : Context v x y B) (hno : ¬ HasCompleteEFX v) :
    bankExterior y x (B 2) (B 3) = outside x y B := by
  change pureGoods y x \ (B 2 ∪ B 3) = pureGoods x y \ core B
  rw [pure_comm,h.other_core hno]

/-- First final switch: sell y and the first row's largest outside atom;
both y-owners keep their own funded physical pairs, with the other two pads. -/
theorem final_low_switch
    {v : Valuation} {x y : Good} {B : Agent → Finset Good}
    (h : Context v x y B) (hno : ¬ HasCompleteEFX v)
    (horder : value v 0 (B 3) ≤ value v 0 (B 2))
    {t : Good} (ht : t ∈ outside x y B)
    (hbuy : value v 0 (B 2) ≤ v 0 y + v 0 t) : HasCompleteEFX v := by
  classical
  have hrem : ((outside x y B).erase t).card = 2 := by
    rw [Finset.card_erase_of_mem ht,h.outside_card]
  obtain ⟨u,w,huw,hremEq⟩ := Finset.card_eq_two.mp hrem
  have huE : u ∈ (outside x y B).erase t := by rw [hremEq]; simp
  have hwE : w ∈ (outside x y B).erase t := by rw [hremEq]; simp
  have hu := Finset.mem_of_mem_erase huE
  have hw := Finset.mem_of_mem_erase hwE
  have htu : t ≠ u := (Finset.mem_erase.mp huE).1.symm
  have htw : t ≠ w := (Finset.mem_erase.mp hwE).1.symm
  have hO : outside x y B = {t,u,w} := by
    calc
      outside x y B = insert t ((outside x y B).erase t) := (Finset.insert_erase ht).symm
      _ = {t,u,w} := by rw [hremEq]
  have hstock0 := staffed_padded_split_partition h.distinct.symm
    (E := B 2) (F := B 3)
    (by simpa only [pure_comm] using (h.paid 2).1)
    (by simpa only [pure_comm] using (h.paid 3).1)
    (h.paid 2).2.1 (h.paid 3).2.1 h.disjointY
    (by simpa only [opposite_exterior_eq h hno] using ht)
    (by simpa only [opposite_exterior_eq h hno] using hu)
    (by simpa only [opposite_exterior_eq h hno] using hw)
    htu htw huw (by simpa only [opposite_exterior_eq h hno] using hO)
  have hstock : Complete (![{y,t},{x},insert u (B 2),insert w (B 3)] :
      Agent → Finset Good) := complete_rotate_pairs hstock0
  have hty : t ≠ y := (mem_pureGoods.mp (Finset.mem_sdiff.mp ht).1).2
  have hpair (i : Agent) : value v i ({y,t} : Finset Good) = v i y + v i t := by
    simp [value,hty.symm]
  have hfy : v 0 y ≤ value v 0 ({y,t} : Finset Good) := by
    rw [hpair]
    linarith [h.nonnegative 0 t]
  have h0H : HeadBound v 0 (insert u (B 2)) (value v 0 ({y,t} : Finset Good)) :=
    padded_bank_from_foreign h hno 0 2 hu (by simpa only [hpair] using hbuy) hfy
  have h0J : HeadBound v 0 (insert w (B 3)) (value v 0 ({y,t} : Finset Good)) :=
    padded_bank_from_foreign h hno 0 3 hw
      (horder.trans (by simpa only [hpair] using hbuy)) hfy
  have hf2 := padded_bank_floor h hno 2 hu
  have hf3 := padded_bank_floor h hno 3 hw
  refine ⟨![{y,t},{x},insert u (B 2),insert w (B 3)],hstock,?_⟩
  intro i j g hg
  fin_cases i <;> fin_cases j
  · exact value_erase_le v h.nonnegative 0 {y,t} g hg
  · exact buys_singleton h.nonnegative 0 {y,t} x g hg
  · exact h0H g hg
  · exact h0J g hg
  · simpa [value] using small_bundle_head_le_favorite v h.nonnegative 1 x
      (h.favorite 1) {y,t} Finset.card_le_two g hg
  · exact value_erase_le v h.nonnegative 1 {x} g hg
  · simpa [value] using padded_bank_cap h hno 1 2 (by decide) hu g hg
  · simpa [value] using padded_bank_cap h hno 1 3 (by decide) hw g hg
  · exact (small_bundle_head_le_favorite v h.nonnegative 2 y (h.favorite 2)
      {y,t} Finset.card_le_two g hg).trans hf2
  · exact buys_singleton h.nonnegative 2 (insert u (B 2)) x g hg
  · exact value_erase_le v h.nonnegative 2 (insert u (B 2)) g hg
  · exact (padded_bank_cap h hno 2 3 (by decide) hw g hg).trans hf2
  · exact (small_bundle_head_le_favorite v h.nonnegative 3 y (h.favorite 3)
      {y,t} Finset.card_le_two g hg).trans hf3
  · exact buys_singleton h.nonnegative 3 (insert w (B 3)) x g hg
  · exact (padded_bank_cap h hno 3 2 (by decide) hu g hg).trans hf3
  · exact value_erase_le v h.nonnegative 3 (insert w (B 3)) g hg

/-- Second final switch: the first row takes its preferred y-bank; the
other y-owner keeps its own bank plus its greatest outside atom, and the
former preferred-bank owner takes y with both remaining outside labels. -/
theorem final_high_switch
    {v : Valuation} {x y : Good} {B : Agent → Finset Good}
    (h : Context v x y B) (hno : ¬ HasCompleteEFX v)
    (horder : value v 0 (B 3) ≤ value v 0 (B 2))
    (hbuy : ∀ a ∈ outside x y B, v 0 y + v 0 a ≤ value v 0 (B 2)) :
    HasCompleteEFX v := by
  classical
  obtain ⟨t,ht,hmax⟩ := Finset.exists_max_image (outside x y B) (v 3)
    (Finset.card_pos.mp (by rw [h.outside_card]; decide))
  let S := (outside x y B).erase t
  have hSc : S.card = 2 := by rw [Finset.card_erase_of_mem ht,h.outside_card]
  have hS : S ⊆ outside x y B := Finset.erase_subset _ _
  have hSp : S ⊆ pureGoods x y := fun _ hs => (Finset.mem_sdiff.mp (hS hs)).1
  have hyS : y ∉ S := fun hh => (mem_pureGoods.mp (hSp hh)).2 rfl
  have hty : t ≠ y := (mem_pureGoods.mp (Finset.mem_sdiff.mp ht).1).2
  have htB : t ∉ B 3 := fun hh => (Finset.mem_sdiff.mp ht).2 (h.bank_core hno 3 hh)
  have hstock0 : Complete (![B 2,B 3,insert y (outside x y B),{x}] :
      Agent → Finset Good) := by
    simpa only [opposite_exterior_eq h hno] using
      staffed_bank_partition h.distinct.symm
        (by simpa only [pure_comm] using (h.paid 2).1)
        (by simpa only [pure_comm] using (h.paid 3).1)
        (h.paid 2).2.1 (h.paid 3).2.1 h.disjointY
  have hstep := complete_move_middle_atom hstock0 (Finset.mem_insert_of_mem ht)
  have hrest : (insert y (outside x y B)).erase t = insert y S := by
    ext a
    simp only [S,Finset.mem_erase,Finset.mem_insert]
    aesop
  have hstock : Complete (![B 2,{x},insert y S,insert t (B 3)] :
      Agent → Finset Good) := by
    simpa only [hrest] using complete_swap_last
      (complete_swap_middle (complete_swap_last hstep))
  have hy0 : v 0 y ≤ value v 0 (B 2) := by
    linarith [hbuy t ht,h.nonnegative 0 t]
  have h0N : HeadBound v 0 (insert y S) (value v 0 (B 2)) := by
    apply head_insert_pair_le 0 hSc y hyS _
    · have hsval := value_subset_monotone h.nonnegative 0 hS
      have ho := outside_below_foreign h hno 0
      change value v 0 (outside x y B) < v 0 y at ho
      linarith
    · intro a ha
      exact hbuy a (hS ha)
  have h0J : HeadBound v 0 (insert t (B 3)) (value v 0 (B 2)) :=
    padded_bank_from_foreign h hno 0 3 ht horder hy0
  have hf2 : v 2 y ≤ value v 2 (insert y S) := by
    rw [value_insert v 2 y S hyS]
    linarith [value_nonnegative v h.nonnegative 2 S]
  have hf3 := padded_bank_floor h hno 3 ht
  have h3N : HeadBound v 3 (insert y S) (value v 3 (insert t (B 3))) := by
    apply anchor_two_heads_of_margin 3 y (h.favorite 3) hSc hyS _
    intro a ha
    rw [value_insert v 3 t (B 3) htB]
    have hpay := (h.paid 3).2.2
    change v 3 y ≤ value v 3 (B 3) at hpay
    linarith [hmax a (hS ha)]
  refine ⟨![B 2,{x},insert y S,insert t (B 3)],hstock,?_⟩
  intro i j g hg
  fin_cases i <;> fin_cases j
  · exact value_erase_le v h.nonnegative 0 (B 2) g hg
  · exact buys_singleton h.nonnegative 0 (B 2) x g hg
  · exact h0N g hg
  · exact h0J g hg
  · simpa [value] using small_bundle_head_le_favorite v h.nonnegative 1 x
      (h.favorite 1) (B 2) (h.paid 2).2.1.le g hg
  · exact value_erase_le v h.nonnegative 1 {x} g hg
  · simpa [value] using foreign_two_heads h hno 1 hS hSc g hg
  · simpa [value] using padded_bank_cap h hno 1 3 (by decide) ht g hg
  · exact (small_bundle_head_le_favorite v h.nonnegative 2 y (h.favorite 2)
      (B 2) (h.paid 2).2.1.le g hg).trans hf2
  · exact buys_singleton h.nonnegative 2 (insert y S) x g hg
  · exact value_erase_le v h.nonnegative 2 (insert y S) g hg
  · exact (padded_bank_cap h hno 2 3 (by decide) ht g hg).trans hf2
  · exact (small_bundle_head_le_favorite v h.nonnegative 3 y (h.favorite 3)
      (B 2) (h.paid 2).2.1.le g hg).trans hf3
  · exact buys_singleton h.nonnegative 3 (insert t (B 3)) x g hg
  · exact h3N g hg
  · exact value_erase_le v h.nonnegative 3 (insert t (B 3)) g hg

theorem ordered_complete
    {v : Valuation} {x y : Good} {B : Agent → Finset Good}
    (h : Context v x y B) (hno : ¬ HasCompleteEFX v)
    (horder : value v 0 (B 3) ≤ value v 0 (B 2)) : HasCompleteEFX v := by
  obtain ⟨t,ht,hmax⟩ := Finset.exists_max_image (outside x y B) (v 0)
    (Finset.card_pos.mp (by rw [h.outside_card]; decide))
  by_cases hbuy : value v 0 (B 2) ≤ v 0 y + v 0 t
  · exact final_low_switch h hno horder ht hbuy
  · apply final_high_switch h hno horder
    intro a ha
    have hstrict := lt_of_not_ge hbuy
    linarith [hmax a ha]

theorem Context.swapY {v : Valuation} {x y : Good} {B : Agent → Finset Good}
    (h : Context v x y B) :
    Context (fun i g => v (Equiv.swap 2 3 i) g) x y
      (fun i => B (Equiv.swap 2 3 i)) := by
  refine ⟨fun i g => h.nonnegative (Equiv.swap 2 3 i) g,h.distinct,?_,?_,?_,?_⟩
  · intro i
    fin_cases i
    · simpa [twoClanAnchors,Favorite,Equiv.swap_apply_def] using h.favorite 0
    · simpa [twoClanAnchors,Favorite,Equiv.swap_apply_def] using h.favorite 1
    · simpa [twoClanAnchors,Favorite,Equiv.swap_apply_def] using h.favorite 3
    · simpa [twoClanAnchors,Favorite,Equiv.swap_apply_def] using h.favorite 2
  · intro i
    fin_cases i
    · simpa [twoClanAnchors,NativePaidPair,value,Equiv.swap_apply_def] using h.paid 0
    · simpa [twoClanAnchors,NativePaidPair,value,Equiv.swap_apply_def] using h.paid 1
    · simpa [twoClanAnchors,NativePaidPair,value,Equiv.swap_apply_def] using h.paid 3
    · simpa [twoClanAnchors,NativePaidPair,value,Equiv.swap_apply_def] using h.paid 2
  · simpa [Equiv.swap_apply_def] using h.disjointX
  · simpa [Equiv.swap_apply_def] using h.disjointY.symm

/-- Both native clans have disjoint physical paid banks.  Every exit and
both final switches are proved above; this endpoint has no theorem callback. -/
theorem complete
    {v : Valuation} {x y : Good} {B : Agent → Finset Good}
    (h : Context v x y B) : HasCompleteEFX v := by
  classical
  by_contra hno
  by_cases horder : value v 0 (B 3) ≤ value v 0 (B 2)
  · exact hno (ordered_complete h hno horder)
  · let e : Equiv.Perm Agent := Equiv.swap 2 3
    have hno' : ¬ HasCompleteEFX (fun i g => v (e i) g) :=
      fun hh => hno (unpermute_rows_complete_efx e hh)
    have horder' : value (fun i g => v (e i) g) 0 (B (e 3)) ≤
        value (fun i g => v (e i) g) 0 (B (e 2)) := by
      simpa [e,value,Equiv.swap_apply_def] using (lt_of_not_ge horder).le
    exact hno (unpermute_rows_complete_efx e
      (ordered_complete h.swapY hno' horder'))

end BothClanMarkets

/-- The pinned both-disjoint-pair-markets completion, with actual staffed
native owners in each clan and literal EFX for all nine physical goods. -/
theorem complete_both_clan_pair_markets
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    {E F H J : Finset Good}
    (hE : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 0 E)
    (hF : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 1 F)
    (hH : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 2 H)
    (hJ : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 3 J)
    (hEF : Disjoint E F) (hHJ : Disjoint H J) : HasCompleteEFX v := by
  apply BothClanMarkets.complete (B := ![E,F,H,J])
  refine ⟨hn,hxy,hp,?_,hEF,hHJ⟩
  intro i
  fin_cases i
  · exact hE
  · exact hF
  · exact hH
  · exact hJ

/-- The opposite clan's union matching automatically has two different
native owners: otherwise its two paid pair values contradict the two
strict opposite raw-bank caps on the same four physical labels. -/
theorem complete_both_clan_union_markets
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    {E F H J : Finset Good}
    (hE : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 0 E)
    (hF : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 1 F)
    (hEF : Disjoint E F) {i j : Agent} (hi : i = 2 ∨ i = 3) (hj : j = 2 ∨ j = 3)
    (hH : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i H)
    (hJ : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) j J)
    (hHJ : Disjoint H J) : HasCompleteEFX v := by
  classical
  by_contra hno
  have hHsub := staffed_opposite_paid_subset_core hn hxy hp hno hE hF hEF i hi hH
  have hJsub := staffed_opposite_paid_subset_core hn hxy hp hno hE hF hEF j hj hJ
  have hcore : H ∪ J = E ∪ F := by
    apply Finset.eq_of_subset_of_card_le (Finset.union_subset hHsub hJsub)
    simp [Finset.card_union_of_disjoint hEF,Finset.card_union_of_disjoint hHJ,
      hE.2.1,hF.2.1,hH.2.1,hJ.2.1]
  have hij : i ≠ j := by
    intro he
    subst j
    obtain ⟨hEc,hFc⟩ := staffed_opposite_raw_caps hn hxy hp hno hE hF hEF i hi
    have hnative : twoClanAnchors x y i = y := by rcases hi with rfl | rfl <;> rfl
    have hHp := hH.2.2
    have hJp := hJ.2.2
    rw [hnative] at hHp hJp
    have hsum : value v i H + value v i J = value v i E + value v i F := by
      calc
        value v i H + value v i J = value v i (H ∪ J) :=
          (Finset.sum_union hHJ).symm
        _ = value v i (E ∪ F) := by rw [hcore]
        _ = value v i E + value v i F := Finset.sum_union hEF
    linarith
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact hij rfl
  · exact hno (complete_both_clan_pair_markets hn hxy hp hE hF hH hJ hEF hHJ)
  · exact hno (complete_both_clan_pair_markets hn hxy hp hE hF hJ hH hEF hHJ.symm)
  · exact hij rfl

end Pro22TwoClans




