import Pro22TwoClans.StaffedSetup

/-!
Actual high-margin staffed recuts from the pinned two-clan hand route.
Source: two-clans-staffed-both-high-native-margins.md, Section 2.
These endpoints prove their displayed sectors; they are not the full StaffedCase.
                                                
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

/-- Both margins cover every exterior, the second is at most its two
dearer exteriors, and the first native row prefers its own raw bank.
This is the complete Section 2a recut, with the possible failed trial
resolved by the proved raw-bank market exchange. -/
theorem staffed_high_middle_own
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    {E F : Finset Good}
    (hE : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 0 E)
    (hF : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 1 F)
    (hd : Disjoint E F)
    (hhigh0 : ∀ t ∈ bankExterior x y E F, v 0 x + v 0 t ≤ value v 0 E)
    (hhigh1 : ∀ t ∈ bankExterior x y E F, v 1 x + v 1 t ≤ value v 1 F)
    (hown : value v 0 F ≤ value v 0 E)
    (t : Good) (ht : t ∈ bankExterior x y E F)
    (hmin : ∀ u ∈ bankExterior x y E F, v 1 t ≤ v 1 u)
    (hmiddle : value v 1 F ≤ v 1 x + value v 1 ((bankExterior x y E F).erase t)) :
    HasCompleteEFX v := by
  classical
  by_contra hno
  let O := bankExterior x y E F
  let S := O.erase t
  let Q := insert t F
  let N := insert x S
  have hp0 : Favorite v 0 x := hp 0
  have hp1 : Favorite v 1 x := hp 1
  have hp3 : Favorite v 3 y := hp 3
  have hOc : O.card = 3 := staffed_exterior_card hxy hE.1 hF.1 hE.2.1 hF.2.1 hd
  have hSc : S.card = 2 := by rw [Finset.card_erase_of_mem ht,hOc]
  have hSO : S ⊆ O := Finset.erase_subset t O
  have hOS : O ⊆ pureGoods x y := fun _ h => (Finset.mem_sdiff.mp h).1
  have hxO : x ∉ O := fun h => (mem_pureGoods.mp (hOS h)).1 rfl
  have hxS : x ∉ S := fun h => hxO (hSO h)
  have htx : t ≠ x := (mem_pureGoods.mp (hOS ht)).1
  have htF : t ∉ F := fun h => (Finset.mem_sdiff.mp ht).2 (Finset.mem_union_right E h)
  have qvalue (i : Agent) : value v i Q = v i t + value v i F :=
    value_insert v i t F htF
  have nvalue (i : Agent) : value v i N = v i x + value v i S :=
    value_insert v i x S hxS
  have hNF (i : Agent) : v i x ≤ value v i N := by
    rw [nvalue]
    exact le_add_of_nonneg_right (value_nonnegative v hn i S)
  have hFQ : value v 1 F ≤ value v 1 Q := by
    rw [qvalue]
    linarith [hn 1 t]
  have hQfloor : v 1 x ≤ value v 1 Q := hF.2.2.trans hFQ
  have hc : Complete (![E,Q,N,{y}] : Agent → Finset Good) := by
    have old := staffed_bank_partition hxy hE.1 hF.1 hE.2.1 hF.2.1 hd
    have moved := complete_move_middle_atom old (Finset.mem_insert_of_mem ht)
    have he : (insert x O).erase t = insert x (O.erase t) := by
      ext g
      simp only [Finset.mem_erase,Finset.mem_insert]
      aesop
    change (insert x (bankExterior x y E F)).erase t = insert x (O.erase t) at he
    simpa only [Q,N,he] using moved
  have h0EQ : Buys v 0 E Q := by
    apply head_insert_pair_le 0 hF.2.1 t htF (value v 0 E) hown
    intro a ha
    linarith [hp0 a,hhigh0 t ht]
  have h0EN : Buys v 0 E N :=
    anchor_two_heads_of_margin 0 x hp0 hSc hxS (value v 0 E)
      (fun a ha => hhigh0 a (hSO ha))
  have h1FN : HeadBound v 1 N (value v 1 F) :=
    anchor_two_heads_of_margin 1 x hp1 hSc hxS (value v 1 F)
      (fun a ha => hhigh1 a (hSO ha))
  have h1QN : Buys v 1 Q N := fun g hg => (h1FN g hg).trans hFQ
  have htSprice : v 1 t ≤ value v 1 S := by
    obtain ⟨u,hu⟩ := Finset.card_pos.mp (by rw [hSc]; decide : 0 < S.card)
    exact (hmin u (hSO hu)).trans (Finset.single_le_sum (fun a _ => hn 1 a) hu)
  have h1NQ : Buys v 1 N Q := by
    apply head_insert_pair_le 1 hF.2.1 t htF (value v 1 N)
    · simpa only [nvalue] using hmiddle
    · intro a ha
      rw [nvalue]
      linarith [hp1 a]
  have hDP : HeadBound v 3 E (v 3 y) :=
    small_bundle_head_le_favorite v hn 3 y hp3 E (by rw [hE.2.1])
  have hDQ : HeadBound v 3 Q (v 3 y) :=
    (staffed_opposite_padded_bank_caps hn hxy hp hno hE hF hd 3 (Or.inr rfl) ht).2
  have hDN : HeadBound v 3 N (v 3 y) :=
    staffed_opposite_mixed_triple_cap hn hxy hp hno hE hF hd 3 (Or.inr rfl) hSO hSc
  exact hno (raw_bank_market hn E Q N y hc h0EQ h0EN
    (buys_pair_from_native_floor hn 0 x hp0 (by rw [hE.2.1]) (hNF 0))
    h1QN h1NQ
    (buys_pair_from_native_floor hn 1 x hp1 (by rw [hE.2.1]) hQfloor)
    (buys_pair_from_native_floor hn 1 x hp1 (by rw [hE.2.1]) (hNF 1))
    hDP hDQ hDN)

/-- Section 2b: the first row covets the raw mate bank and the second
weakly prefers its own. All three actual chooser selections are constructed. -/
theorem staffed_high_middle_mate
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    {E F : Finset Good}
    (hE : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 0 E)
    (hF : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 1 F)
    (hd : Disjoint E F)
    (hhigh0 : ∀ t ∈ bankExterior x y E F, v 0 x + v 0 t ≤ value v 0 E)
    (hhigh1 : ∀ t ∈ bankExterior x y E F, v 1 x + v 1 t ≤ value v 1 F)
    (hmate : value v 0 E < value v 0 F) (hown1 : value v 1 E ≤ value v 1 F)
    (t : Good) (ht : t ∈ bankExterior x y E F)
    (hmin : ∀ u ∈ bankExterior x y E F, v 1 t ≤ v 1 u)
    (hmiddle : value v 1 F ≤ v 1 x + value v 1 ((bankExterior x y E F).erase t)) :
    HasCompleteEFX v := by
  classical
  by_contra hno
  let O := bankExterior x y E F
  let S := O.erase t
  let P := insert t E
  let N := insert x S
  have hp0 : Favorite v 0 x := hp 0
  have hp1 : Favorite v 1 x := hp 1
  have hp3 : Favorite v 3 y := hp 3
  have hOc : O.card = 3 := staffed_exterior_card hxy hE.1 hF.1 hE.2.1 hF.2.1 hd
  have hSc : S.card = 2 := by rw [Finset.card_erase_of_mem ht,hOc]
  have hSO : S ⊆ O := Finset.erase_subset t O
  have hOS : O ⊆ pureGoods x y := fun _ h => (Finset.mem_sdiff.mp h).1
  have hxO : x ∉ O := fun h => (mem_pureGoods.mp (hOS h)).1 rfl
  have hxS : x ∉ S := fun h => hxO (hSO h)
  have htx : t ≠ x := (mem_pureGoods.mp (hOS ht)).1
  have htE : t ∉ E := fun h => (Finset.mem_sdiff.mp ht).2 (Finset.mem_union_left F h)
  have pvalue (i : Agent) : value v i P = v i t + value v i E :=
    value_insert v i t E htE
  have nvalue (i : Agent) : value v i N = v i x + value v i S :=
    value_insert v i x S hxS
  have hNF (i : Agent) : v i x ≤ value v i N := by
    rw [nvalue]
    exact le_add_of_nonneg_right (value_nonnegative v hn i S)
  have hEP : value v 0 E ≤ value v 0 P := by
    rw [pvalue]
    linarith [hn 0 t]
  have hPfloor : v 0 x ≤ value v 0 P := hE.2.2.trans hEP
  have hFfloor0 : v 0 x ≤ value v 0 F := hE.2.2.trans hmate.le
  have hc : Complete (![P,F,N,{y}] : Agent → Finset Good) := by
    have old := staffed_bank_partition hxy hE.1 hF.1 hE.2.1 hF.2.1 hd
    have moved := complete_swap_first (complete_move_middle_atom
      (complete_swap_first old) (Finset.mem_insert_of_mem ht))
    have he : (insert x O).erase t = insert x (O.erase t) := by
      ext g
      simp only [Finset.mem_erase,Finset.mem_insert]
      aesop
    change (insert x (bankExterior x y E F)).erase t = insert x (O.erase t) at he
    simpa only [P,N,he] using moved
  have h0EN : HeadBound v 0 N (value v 0 E) :=
    anchor_two_heads_of_margin 0 x hp0 hSc hxS (value v 0 E)
      (fun a ha => hhigh0 a (hSO ha))
  have h0PN : Buys v 0 P N := fun g hg => (h0EN g hg).trans hEP
  have h0FN : Buys v 0 F N := fun g hg => (h0EN g hg).trans hmate.le
  have h0FP : Buys v 0 F P := by
    apply head_insert_pair_le 0 hE.2.1 t htE (value v 0 F) hmate.le
    intro a ha
    linarith [hp0 a,hhigh0 t ht]
  have h1FP : Buys v 1 F P := by
    apply head_insert_pair_le 1 hE.2.1 t htE (value v 1 F) hown1
    intro a ha
    linarith [hp1 a,hhigh1 t ht]
  have h1FN : Buys v 1 F N :=
    anchor_two_heads_of_margin 1 x hp1 hSc hxS (value v 1 F)
      (fun a ha => hhigh1 a (hSO ha))
  have htSprice : v 1 t ≤ value v 1 S := by
    obtain ⟨u,hu⟩ := Finset.card_pos.mp (by rw [hSc]; decide : 0 < S.card)
    exact (hmin u (hSO hu)).trans (Finset.single_le_sum (fun a _ => hn 1 a) hu)
  have h1NP : Buys v 1 N P := by
    apply head_insert_pair_le 1 hE.2.1 t htE (value v 1 N)
    · rw [nvalue]
      exact hown1.trans hmiddle
    · intro a ha
      rw [nvalue]
      linarith [hp1 a]
  have h0PF : Buys v 0 P F :=
    buys_pair_from_native_floor hn 0 x hp0 (by rw [hF.2.1]) hPfloor
  have h1NF : Buys v 1 N F :=
    buys_pair_from_native_floor hn 1 x hp1 (by rw [hF.2.1]) (hNF 1)
  have hDP : HeadBound v 3 P (v 3 y) :=
    (staffed_opposite_padded_bank_caps hn hxy hp hno hE hF hd 3 (Or.inr rfl) ht).1
  have hDF : HeadBound v 3 F (v 3 y) :=
    small_bundle_head_le_favorite v hn 3 y hp3 F (by rw [hF.2.1])
  have hDN : HeadBound v 3 N (v 3 y) :=
    staffed_opposite_mixed_triple_cap hn hxy hp hno hE hF hd 3 (Or.inr rfl) hSO hSc
  exact hno (three_packet_market hn P F N y hc
    (Or.inl ⟨h0FN,h0FP,h1NF,h1NP⟩)
    (Or.inl ⟨h0PN,h0PF,h1NP,h1NF⟩)
    (Or.inl ⟨h0PF,h0PN,h1FP,h1FN⟩) hDP hDF hDN)

/-- Entire ordinary middle-margin sector at a Pareto staffed selector;
both raw-preference orientations are discharged by the physical recuts. -/
theorem staffed_high_middle_pareto
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    {E F : Finset Good}
    (h : ParetoStaffedBanks v (twoClanAnchors x y) (pureGoods x y) 0 1 E F)
    (hhigh0 : ∀ t ∈ bankExterior x y E F, v 0 x + v 0 t ≤ value v 0 E)
    (hhigh1 : ∀ t ∈ bankExterior x y E F, v 1 x + v 1 t ≤ value v 1 F)
    (t : Good) (ht : t ∈ bankExterior x y E F)
    (hmin : ∀ u ∈ bankExterior x y E F, v 1 t ≤ v 1 u)
    (hmiddle : value v 1 F ≤ v 1 x + value v 1 ((bankExterior x y E F).erase t)) :
    HasCompleteEFX v := by
  by_cases hown : value v 0 F ≤ value v 0 E
  · exact staffed_high_middle_own hn hxy hp h.1 h.2.1 h.2.2.1
      hhigh0 hhigh1 hown t ht hmin hmiddle
  · have hmate := lt_of_not_ge hown
    have hown1 : value v 1 E ≤ value v 1 F := by
      by_contra! hbad
      exact pareto_not_both_prefer_exchange h ⟨hmate,hbad⟩
    exact staffed_high_middle_mate hn hxy hp h.1 h.2.1 h.2.2.1
      hhigh0 hhigh1 hmate hown1 t ht hmin hmiddle

/-- Complete nonsteep single-high native-margin market. The displayed
two scalar gates are exactly the hand proof's nonsteep entrance; the
Pareto selector supplies the actual native F-atom ranking internally. -/
theorem staffed_high_nonsteep_own
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    {E F : Finset Good}
    (h : ParetoStaffedBanks v (twoClanAnchors x y) (pureGoods x y) 0 1 E F)
    (hhigh : ∀ t ∈ bankExterior x y E F, v 0 x + v 0 t ≤ value v 0 E)
    (hown : value v 0 F ≤ value v 0 E)
    (t : Good) (ht : t ∈ bankExterior x y E F)
    (hN : value v 1 F ≤ v 1 x + value v 1 ((bankExterior x y E F).erase t))
    (hQ : ∀ u ∈ (bankExterior x y E F).erase t,
      v 1 x + v 1 u ≤ value v 1 F + v 1 t) : HasCompleteEFX v := by
  classical
  by_contra hno
  have hE := h.1
  have hF := h.2.1
  have hd := h.2.2.1
  let O := bankExterior x y E F
  let S := O.erase t
  let Q := insert t F
  let N := insert x S
  have hp0 : Favorite v 0 x := hp 0
  have hp1 : Favorite v 1 x := hp 1
  have hp3 : Favorite v 3 y := hp 3
  have hOc : O.card = 3 := staffed_exterior_card hxy hE.1 hF.1 hE.2.1 hF.2.1 hd
  have hSc : S.card = 2 := by rw [Finset.card_erase_of_mem ht,hOc]
  have hSO : S ⊆ O := Finset.erase_subset t O
  have hOS : O ⊆ pureGoods x y := fun _ hh => (Finset.mem_sdiff.mp hh).1
  have hxO : x ∉ O := fun hh => (mem_pureGoods.mp (hOS hh)).1 rfl
  have hxS : x ∉ S := fun hh => hxO (hSO hh)
  have htx : t ≠ x := (mem_pureGoods.mp (hOS ht)).1
  have htE : t ∉ E := fun hh => (Finset.mem_sdiff.mp ht).2 (Finset.mem_union_left F hh)
  have htF : t ∉ F := fun hh => (Finset.mem_sdiff.mp ht).2 (Finset.mem_union_right E hh)
  have qvalue (i : Agent) : value v i Q = v i t + value v i F :=
    value_insert v i t F htF
  have nvalue (i : Agent) : value v i N = v i x + value v i S :=
    value_insert v i x S hxS
  have hNF (i : Agent) : v i x ≤ value v i N := by
    rw [nvalue]
    exact le_add_of_nonneg_right (value_nonnegative v hn i S)
  have hFQ : value v 1 F ≤ value v 1 Q := by rw [qvalue]; linarith [hn 1 t]
  have hc : Complete (![E,Q,N,{y}] : Agent → Finset Good) := by
    have moved := complete_move_middle_atom
      (staffed_bank_partition hxy hE.1 hF.1 hE.2.1 hF.2.1 hd)
      (Finset.mem_insert_of_mem ht)
    have he : (insert x O).erase t = insert x (O.erase t) := by
      ext g
      simp only [Finset.mem_erase,Finset.mem_insert]
      aesop
    change (insert x (bankExterior x y E F)).erase t = insert x (O.erase t) at he
    simpa only [Q,N,he] using moved
  have h0EQ : Buys v 0 E Q := by
    apply head_insert_pair_le 0 hF.2.1 t htF (value v 0 E) hown
    intro a ha
    linarith [hp0 a,hhigh t ht]
  have h0EN : Buys v 0 E N :=
    anchor_two_heads_of_margin 0 x hp0 hSc hxS (value v 0 E)
      (fun a ha => hhigh a (hSO ha))
  have h1QN : Buys v 1 Q N := by
    apply anchor_two_heads_of_margin 1 x hp1 hSc hxS (value v 1 Q)
    intro a ha
    rw [qvalue]
    linarith [hQ a ha]
  have hQhead : HeadBound v 1 Q (value v 1 F) :=
    native_pair_pad_heads 1 hF.2.1 t htF
      (fun a ha => pareto_staffed_atom_ge_spare h.swap (hOS ht) htF htE ha)
  have h1NQ : Buys v 1 N Q := by
    intro g hg
    have hf : value v 1 F ≤ value v 1 N := by simpa only [nvalue] using hN
    exact (hQhead g hg).trans hf
  have hDP : HeadBound v 3 E (v 3 y) :=
    small_bundle_head_le_favorite v hn 3 y hp3 E (by rw [hE.2.1])
  have hDQ : HeadBound v 3 Q (v 3 y) :=
    (staffed_opposite_padded_bank_caps hn hxy hp hno hE hF hd 3 (Or.inr rfl) ht).2
  have hDN : HeadBound v 3 N (v 3 y) :=
    staffed_opposite_mixed_triple_cap hn hxy hp hno hE hF hd 3 (Or.inr rfl) hSO hSc
  exact hno (raw_bank_market hn E Q N y hc h0EQ h0EN
    (buys_pair_from_native_floor hn 0 x hp0 (by rw [hE.2.1]) (hNF 0))
    h1QN h1NQ
    (buys_pair_from_native_floor hn 1 x hp1 (by rw [hE.2.1]) (hF.2.2.trans hFQ))
    (buys_pair_from_native_floor hn 1 x hp1 (by rw [hE.2.1]) (hNF 1))
    hDP hDQ hDN)

/-- A high raw-own bank with two literal head gates at its partner.
This version does not require Pareto maximality of the displayed banks,
so it also applies after the high-coveted route exchanges native banks. -/
theorem staffed_high_own_actual_gates
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    {E F : Finset Good}
    (hE : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 0 E)
    (hF : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 1 F)
    (hd : Disjoint E F)
    (hhigh : ∀ t ∈ bankExterior x y E F, v 0 x + v 0 t ≤ value v 0 E)
    (hown : value v 0 F ≤ value v 0 E)
    (t : Good) (ht : t ∈ bankExterior x y E F)
    (hQN : Buys v 1 (insert t F) (insert x ((bankExterior x y E F).erase t)))
    (hNQ : Buys v 1 (insert x ((bankExterior x y E F).erase t)) (insert t F)) :
    HasCompleteEFX v := by
  classical
  by_contra hno
  let O := bankExterior x y E F
  let S := O.erase t
  let Q := insert t F
  let N := insert x S
  have hOc : O.card = 3 := staffed_exterior_card hxy hE.1 hF.1 hE.2.1 hF.2.1 hd
  have hSc : S.card = 2 := by rw [Finset.card_erase_of_mem ht,hOc]
  have hSO : S ⊆ O := Finset.erase_subset t O
  have hOS : O ⊆ pureGoods x y := fun _ hh => (Finset.mem_sdiff.mp hh).1
  have hxS : x ∉ S := fun hh => (mem_pureGoods.mp (hOS (hSO hh))).1 rfl
  have htx : t ≠ x := (mem_pureGoods.mp (hOS ht)).1
  have htF : t ∉ F := fun hh => (Finset.mem_sdiff.mp ht).2 (Finset.mem_union_right E hh)
  have nfloor (i : Agent) : v i x ≤ value v i N :=
    Finset.single_le_sum (fun a _ => hn i a) (Finset.mem_insert_self _ _)
  have hQfloor : v 1 x ≤ value v 1 Q := by
    rw [value_insert v 1 t F htF]
    have hF1 : v 1 x ≤ value v 1 F := hF.2.2
    linarith [hF1,hn 1 t]
  have hc : Complete (![E,Q,N,{y}] : Agent → Finset Good) := by
    have moved := complete_move_middle_atom
      (staffed_bank_partition hxy hE.1 hF.1 hE.2.1 hF.2.1 hd)
      (Finset.mem_insert_of_mem ht)
    have he : (insert x O).erase t = insert x S := by
      ext a
      simp only [S,Finset.mem_erase,Finset.mem_insert]
      aesop
    change (insert x (bankExterior x y E F)).erase t = insert x S at he
    simpa only [Q,N,he] using moved
  have h0EQ : Buys v 0 E Q := by
    apply head_insert_pair_le 0 hF.2.1 t htF (value v 0 E) hown
    intro a ha
    have hpx : v 0 a ≤ v 0 x := hp 0 a
    linarith [hpx,hhigh t ht]
  have h0EN : Buys v 0 E N :=
    anchor_two_heads_of_margin 0 x (hp 0) hSc hxS (value v 0 E)
      (fun a ha => hhigh a (hSO ha))
  exact hno (raw_bank_market hn E Q N y hc h0EQ h0EN
    (buys_pair_from_native_floor hn 0 x (hp 0) (by rw [hE.2.1]) (nfloor 0))
    hQN hNQ
    (buys_pair_from_native_floor hn 1 x (hp 1) (by rw [hE.2.1]) hQfloor)
    (buys_pair_from_native_floor hn 1 x (hp 1) (by rw [hE.2.1]) (nfloor 1))
    (small_bundle_head_le_favorite v hn 3 y (hp 3) E (by rw [hE.2.1]))
    (staffed_opposite_padded_bank_caps hn hxy hp hno hE hF hd 3 (Or.inr rfl) ht).2
    (staffed_opposite_mixed_triple_cap hn hxy hp hno hE hF hd 3 (Or.inr rfl) hSO hSc))

end Pro22TwoClans
