import Pro22TwoClans.PureRecuts

/-!
Literal three-packet markets used by the staffed two-clan hand route.
The last row keeps its physical native singleton; the third row chooses
a greatest whole packet. Every physical deletion remains in the predicates.
                                                
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

def Buys (v : Valuation) (i : Agent) (R S : Finset Good) : Prop :=
  HeadBound v i S (value v i R)

theorem buys_self {v : Valuation} (hn : Nonnegative v) (i : Agent)
    (R : Finset Good) : Buys v i R R := fun g hg => value_erase_le v hn i R g hg

theorem buys_of_whole_le {v : Valuation} (hn : Nonnegative v) (i : Agent)
    {R S : Finset Good} (h : value v i S ≤ value v i R) : Buys v i R S :=
  fun g hg => (value_erase_le v hn i S g hg).trans h

theorem buys_mono_receipt {v : Valuation} {i : Agent} {R S T : Finset Good}
    (h : Buys v i R S) (hle : value v i R ≤ value v i T) : Buys v i T S :=
  fun g hg => (h g hg).trans hle

theorem failed_head_strict_whole {v : Valuation} (hn : Nonnegative v)
    {i : Agent} {R S : Finset Good} (h : ¬ Buys v i R S) :
    value v i R < value v i S := by
  by_contra! hle
  exact h (buys_of_whole_le hn i hle)

/-- Cycle the first three actual packets; the fourth physical packet stays. -/
theorem complete_cycle_three {A B C D : Finset Good}
    (hc : Complete (![A,B,C,D] : Agent → Finset Good)) :
    Complete (![B,C,A,D] : Agent → Finset Good) := by
  let e : Equiv.Perm Agent := (Equiv.swap 0 1).trans (Equiv.swap 0 2)
  have he : (![B,C,A,D] : Agent → Finset Good) =
      (fun i => (![A,B,C,D] : Agent → Finset Good) (e i)) := by
    funext i
    fin_cases i <;> (first | rfl | simp [e,Equiv.swap_apply_def])
  rw [he]
  exact complete_row_permutation hc e

/-- Exact certificate for one of the market's three chooser outcomes. -/
theorem complete_row_disjoint {X : Agent → Finset Good} (hc : Complete X)
    {i j : Agent} (hij : i ≠ j) : Disjoint (X i) (X j) := by
  apply Finset.disjoint_left.mpr
  intro g hi hj
  exact hij ((hc g).unique hi hj)

/-- Recut the two middle physical packets while retaining both outside packets. -/
theorem complete_recut_middle {A B C D S U V : Finset Good}
    (hc : Complete (![A,B,C,D] : Agent → Finset Good))
    (hold : ScalarStock S B C) (hnew : ScalarStock S U V) :
    Complete (![A,U,V,D] : Agent → Finset Good) := by
  exact complete_cycle_three (complete_cycle_three
    (complete_recut_first_two (complete_cycle_three hc) hold hnew))

/-- Move one actual label from the third packet to the second. -/
theorem complete_move_middle_atom {A B C D : Finset Good}
    (hc : Complete (![A,B,C,D] : Agent → Finset Good))
    {g : Good} (hg : g ∈ C) :
    Complete (![A,insert g B,C.erase g,D] : Agent → Finset Good) := by
  have hdis : Disjoint B C := complete_row_disjoint hc (by decide : (1 : Agent) ≠ 2)
  have hs : ScalarStock (B ∪ C) B C := ⟨hdis,rfl⟩
  exact complete_recut_middle hc hs (hs.transfer hg)

/-- Exact certificate for one of the market's three chooser outcomes. -/
theorem complete_market_layout
    {v : Valuation} (hn : Nonnegative v) (A B C : Finset Good) (y : Good)
    (hc : Complete (![A,B,C,{y}] : Agent → Finset Good))
    (hAB : Buys v 0 A B) (hAC : Buys v 0 A C)
    (hBA : Buys v 1 B A) (hBC : Buys v 1 B C)
    (hCA : value v 2 A ≤ value v 2 C) (hCB : value v 2 B ≤ value v 2 C)
    (hDA : HeadBound v 3 A (v 3 y)) (hDB : HeadBound v 3 B (v 3 y))
    (hDC : HeadBound v 3 C (v 3 y)) : HasCompleteEFX v := by
  refine ⟨![A,B,C,{y}],hc,?_⟩
  intro i j g hg
  fin_cases i <;> fin_cases j
  · exact value_erase_le v hn 0 A g hg
  · exact hAB g hg
  · exact hAC g hg
  · have he : g = y := Finset.mem_singleton.mp hg
    subst g
    simpa using value_nonnegative v hn 0 A
  · exact hBA g hg
  · exact value_erase_le v hn 1 B g hg
  · exact hBC g hg
  · have he : g = y := Finset.mem_singleton.mp hg
    subst g
    simpa using value_nonnegative v hn 1 B
  · exact (value_erase_le v hn 2 A g hg).trans hCA
  · exact (value_erase_le v hn 2 B g hg).trans hCB
  · exact value_erase_le v hn 2 C g hg
  · have he : g = y := Finset.mem_singleton.mp hg
    subst g
    simpa using value_nonnegative v hn 2 C
  · simpa [value] using hDA g hg
  · simpa [value] using hDB g hg
  · simpa [value] using hDC g hg
  · exact value_erase_le v hn 3 {y} g hg

/-- The two native rows have an actual assignment after packet C is sold. -/
def MarketOwners (v : Valuation) (A B C : Finset Good) : Prop :=
  (Buys v 0 A B ∧ Buys v 0 A C ∧ Buys v 1 B A ∧ Buys v 1 B C) ∨
  (Buys v 0 B A ∧ Buys v 0 B C ∧ Buys v 1 A B ∧ Buys v 1 A C)

private theorem market_selected
    {v : Valuation} (hn : Nonnegative v) (A B C : Finset Good) (y : Good)
    (hc : Complete (![A,B,C,{y}] : Agent → Finset Good))
    (howners : MarketOwners v A B C)
    (hCA : value v 2 A ≤ value v 2 C) (hCB : value v 2 B ≤ value v 2 C)
    (hDA : HeadBound v 3 A (v 3 y)) (hDB : HeadBound v 3 B (v 3 y))
    (hDC : HeadBound v 3 C (v 3 y)) : HasCompleteEFX v := by
  rcases howners with ⟨hAB,hAC,hBA,hBC⟩ | ⟨hBA,hBC,hAB,hAC⟩
  · exact complete_market_layout hn A B C y hc hAB hAC hBA hBC hCA hCB hDA hDB hDC
  · exact complete_market_layout hn B A C y (complete_swap_first hc)
      hBA hBC hAB hAC hCB hCA hDB hDA hDC

/-- A greatest whole chooser completes a three-packet market once each
of its three possible physical selections leaves a proved native assignment.
Weak comparisons and all ties are retained. -/
theorem three_packet_market
    {v : Valuation} (hn : Nonnegative v) (P Q N : Finset Good) (y : Good)
    (hc : Complete (![P,Q,N,{y}] : Agent → Finset Good))
    (hP : MarketOwners v Q N P)
    (hQ : MarketOwners v P N Q)
    (hN : MarketOwners v P Q N)
    (hDP : HeadBound v 3 P (v 3 y)) (hDQ : HeadBound v 3 Q (v 3 y))
    (hDN : HeadBound v 3 N (v 3 y)) : HasCompleteEFX v := by
  by_cases hpq : value v 2 Q ≤ value v 2 P
  · by_cases hpn : value v 2 N ≤ value v 2 P
    · exact market_selected hn Q N P y (complete_cycle_three hc)
        hP hpq hpn hDQ hDN hDP
    · have hnp : value v 2 P ≤ value v 2 N := (lt_of_not_ge hpn).le
      exact market_selected hn P Q N y hc hN hnp (hpq.trans hnp) hDP hDQ hDN
  · have hqp : value v 2 P ≤ value v 2 Q := (lt_of_not_ge hpq).le
    by_cases hqn : value v 2 N ≤ value v 2 Q
    · exact market_selected hn P N Q y
        (complete_swap_first (complete_cycle_three (complete_cycle_three hc)))
        hQ hqp hqn hDP hDN hDQ
    · have hnq : value v 2 Q ≤ value v 2 N := (lt_of_not_ge hqn).le
      exact market_selected hn P Q N y hc hN (hqp.trans hnq) hnq hDP hDQ hDN

/-- The native raw-bank market in the staffed high/low route. The only
unchecked allocation trial is resolved by spending its actual failed head
and exchanging the two remaining physical packets. -/
theorem raw_bank_market
    {v : Valuation} (hn : Nonnegative v) (P Q N : Finset Good) (y : Good)
    (hc : Complete (![P,Q,N,{y}] : Agent → Finset Good))
    (h0PQ : Buys v 0 P Q) (h0PN : Buys v 0 P N)
    (h0NP : Buys v 0 N P)
    (h1QN : Buys v 1 Q N) (h1NQ : Buys v 1 N Q)
    (h1QP : Buys v 1 Q P) (h1NP : Buys v 1 N P)
    (hDP : HeadBound v 3 P (v 3 y)) (hDQ : HeadBound v 3 Q (v 3 y))
    (hDN : HeadBound v 3 N (v 3 y)) : HasCompleteEFX v := by
  apply three_packet_market hn P Q N y hc
  · by_cases h0NQ : Buys v 0 N Q
    · exact Or.inr ⟨h0NQ,h0NP,h1QN,h1QP⟩
    · have hNQ := (failed_head_strict_whole hn h0NQ).le
      exact Or.inl ⟨buys_of_whole_le hn 0 hNQ,
        buys_mono_receipt h0NP hNQ,h1NQ,h1NP⟩
  · exact Or.inl ⟨h0PN,h0PQ,h1NP,h1NQ⟩
  · exact Or.inl ⟨h0PQ,h0PN,h1QP,h1QN⟩
  · exact hDP
  · exact hDQ
  · exact hDN

/-- Literal heads of a pair with one additional physical label consist of
the old pair and the two actual mixed pairs. -/
theorem head_insert_pair_le
    {v : Valuation} (i : Agent) {S : Finset Good} (hS : S.card = 2)
    (a : Good) (ha : a ∉ S) (b : ℝ)
    (hraw : value v i S ≤ b)
    (hmixed : ∀ t ∈ S, v i a + v i t ≤ b) :
    HeadBound v i (insert a S) b := by
  intro g hg
  by_cases he : g = a
  · subst g
    simpa [ha] using hraw
  · have hgS : g ∈ S := (Finset.mem_insert.mp hg).resolve_left he
    have hheadcard : (S.erase g).card = 1 := by
      rw [Finset.card_erase_of_mem hgS,hS]
    obtain ⟨t,ht⟩ := Finset.card_eq_one.mp hheadcard
    have htS : t ∈ S := Finset.mem_of_mem_erase (by rw [ht]; simp)
    have hstock : (insert a S).erase g = insert a (S.erase g) := by
      ext z
      simp only [Finset.mem_erase,Finset.mem_insert]
      aesop
    rw [hstock,value_insert v i a (S.erase g)
      (fun hh => ha (Finset.mem_of_mem_erase hh)),ht]
    simpa [value] using hmixed t htS

/-- A two-good pure whole is bounded by one favorite and an atom cap. -/
theorem pair_value_le_favorite_add
    {v : Valuation} (i : Agent) (f : Good) (hf : Favorite v i f)
    {S : Finset Good} (hS : S.card = 2) (q : ℝ)
    (hcap : ∀ t ∈ S, v i t ≤ q) : value v i S ≤ v i f + q := by
  obtain ⟨a,b,hab,hs⟩ := Finset.card_eq_two.mp hS
  have ha : a ∈ S := by simp [hs]
  have hb : b ∈ S := by simp [hs]
  have hprice := hcap b hb
  have hprice' := hf a
  rw [hs]
  simp only [value,Finset.sum_pair hab]
  linarith

/-- A native margin covering each pad buys every actual head of a native
favorite plus two such pads, including deletion of either zero-priced pad. -/
theorem anchor_two_heads_of_margin
    {v : Valuation} (i : Agent) (x : Good) (hx : Favorite v i x)
    {S : Finset Good} (hS : S.card = 2) (hxS : x ∉ S) (b : ℝ)
    (hmargin : ∀ t ∈ S, v i x + v i t ≤ b) :
    HeadBound v i (insert x S) b := by
  apply head_insert_pair_le i hS x hxS b
  · have hc := pair_value_le_favorite_add i x hx hS (b - v i x)
      (fun t ht => by linarith [hmargin t ht])
    linarith
  · exact hmargin

theorem buys_pair_from_native_floor
    {v : Valuation} (hn : Nonnegative v) (i : Agent) (x : Good)
    (hx : Favorite v i x) {P R : Finset Good} (hP : P.card ≤ 2)
    (hfloor : v i x ≤ value v i R) : Buys v i R P := by
  intro g hg
  exact (small_bundle_head_le_favorite v hn i x hx P hP g hg).trans hfloor

/-- Exchange the two middle physical packets. -/
theorem complete_swap_middle {A B C D : Finset Good}
    (hc : Complete (![A,B,C,D] : Agent → Finset Good)) :
    Complete (![A,C,B,D] : Agent → Finset Good) := by
  have he : (![A,C,B,D] : Agent → Finset Good) =
      (fun i => (![A,B,C,D] : Agent → Finset Good) ((Equiv.swap 1 2) i)) := by
    funext i
    fin_cases i <;> (first | rfl | simp [Equiv.swap_apply_def])
  rw [he]
  exact complete_row_permutation hc (Equiv.swap 1 2)

/-- Rotate the two pairs of positions, conserving every physical label. -/
theorem complete_rotate_pairs {A B C D : Finset Good}
    (hc : Complete (![A,B,C,D] : Agent → Finset Good)) :
    Complete (![C,D,A,B] : Agent → Finset Good) := by
  let e : Equiv.Perm Agent := (Equiv.swap 0 2).trans (Equiv.swap 1 3)
  have he : (![C,D,A,B] : Agent → Finset Good) =
      (fun i => (![A,B,C,D] : Agent → Finset Good) (e i)) := by
    funext i
    fin_cases i <;> (first | rfl | simp [e,Equiv.swap_apply_def])
  rw [he]
  exact complete_row_permutation hc e

/-- Move an actual label from the third packet onto the fourth packet. -/
theorem complete_move_last_atom {A B C D : Finset Good}
    (hc : Complete (![A,B,C,D] : Agent → Finset Good))
    {g : Good} (hg : g ∈ C) :
    Complete (![A,B,C.erase g,insert g D] : Agent → Finset Good) := by
  have hdis : Disjoint D C := complete_row_disjoint hc (by decide : (3 : Agent) ≠ 2)
  have hs : ScalarStock (D ∪ C) D C := ⟨hdis,rfl⟩
  have hmoved := complete_recut_first_two
    (complete_swap_first (complete_rotate_pairs hc)) hs (hs.transfer hg)
  exact complete_rotate_pairs (complete_swap_first hmoved)

/-- A scalar two-offer market whose second native buyer uses its
actual pair receipt to pay both offers' heads. The offer chosen by that
buyer after the pair is sold is its greatest whole offer. -/
theorem scalar_pair_market_from_receipt_guards
    {v : Valuation} (hn : Nonnegative v) (x y : Good)
    (hx0 : Favorite v 0 x) (hx1 : Favorite v 1 x) (hy3 : Favorite v 3 y)
    (U V P : Finset Good)
    (hc : Complete (![U,V,P,{y}] : Agent → Finset Good))
    (hPc : P.card ≤ 2)
    (hU0 : v 0 x ≤ value v 0 U) (hV0 : v 0 x ≤ value v 0 V)
    (hscalar : ScalarIsEFX v 0 U V)
    (hmax : v 1 x ≤ max (value v 1 U) (value v 1 V))
    (h1PU : Buys v 1 P U) (h1PV : Buys v 1 P V)
    (hDU : HeadBound v 3 U (v 3 y)) (hDV : HeadBound v 3 V (v 3 y)) :
    HasCompleteEFX v := by
  have h0UP := buys_pair_from_native_floor hn 0 x hx0 hPc hU0
  have h0VP := buys_pair_from_native_floor hn 0 x hx0 hPc hV0
  apply three_packet_market hn U V P y hc
  · exact Or.inl ⟨h0VP,hscalar.1,h1PV,h1PU⟩
  · exact Or.inl ⟨h0UP,hscalar.2,h1PU,h1PV⟩
  · by_cases huv : value v 1 U ≤ value v 1 V
    · have hfloor : v 1 x ≤ value v 1 V := by simpa [max_eq_right huv] using hmax
      exact Or.inl ⟨hscalar.2,h0UP,buys_of_whole_le hn 1 huv,
        buys_pair_from_native_floor hn 1 x hx1 hPc hfloor⟩
    · have hvu : value v 1 V ≤ value v 1 U := (lt_of_not_ge huv).le
      have hfloor : v 1 x ≤ value v 1 U := by simpa [max_eq_left hvu] using hmax
      exact Or.inr ⟨hscalar.1,h0VP,buys_of_whole_le hn 1 hvu,
        buys_pair_from_native_floor hn 1 x hx1 hPc hfloor⟩
  · exact hDU
  · exact hDV
  · exact small_bundle_head_le_favorite v hn 3 y hy3 P hPc

/-- A three-good packet with two atoms below z has every literal
two-head bounded by a favorite plus z. -/
theorem triple_heads_of_two_atom_caps
    {v : Valuation} (i : Agent) (f a u w : Good) (hf : Favorite v i f)
    (hau : a ≠ u) (haw : a ≠ w) (huw : u ≠ w) (z : ℝ)
    (hu : v i u ≤ z) (hw : v i w ≤ z) :
    HeadBound v i ({a,u,w} : Finset Good) (v i f + z) := by
  have hc : ({u,w} : Finset Good).card = 2 := by
    simp [Finset.card_insert_of_notMem,huw]
  have ha : a ∉ ({u,w} : Finset Good) := by simp [hau,haw]
  have hatom (b : Good) (hb : b ∈ ({u,w} : Finset Good)) : v i b ≤ z := by
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact hu
    · have he := Finset.mem_singleton.mp hb
      simpa only [he] using hw
  apply head_insert_pair_le i hc a ha (v i f + z)
  · exact pair_value_le_favorite_add i f hf hc z hatom
  · intro b hb
    linarith [hf a,hatom b hb]

/-- Complete three actual recipients from their six literal directed
head budgets. The fourth row retains the native physical singleton. -/
theorem complete_three_buys
    {v : Valuation} (hn : Nonnegative v) (A B C : Finset Good) (y : Good)
    (hc : Complete (![A,B,C,{y}] : Agent → Finset Good))
    (hAB : Buys v 0 A B) (hAC : Buys v 0 A C)
    (hBA : Buys v 1 B A) (hBC : Buys v 1 B C)
    (hCA : Buys v 2 C A) (hCB : Buys v 2 C B)
    (hDA : HeadBound v 3 A (v 3 y)) (hDB : HeadBound v 3 B (v 3 y))
    (hDC : HeadBound v 3 C (v 3 y)) : HasCompleteEFX v := by
  refine ⟨![A,B,C,{y}],hc,?_⟩
  intro i j g hg
  fin_cases i <;> fin_cases j
  · exact value_erase_le v hn 0 A g hg
  · exact hAB g hg
  · exact hAC g hg
  · have he : g = y := Finset.mem_singleton.mp hg
    subst g
    simpa using value_nonnegative v hn 0 A
  · exact hBA g hg
  · exact value_erase_le v hn 1 B g hg
  · exact hBC g hg
  · have he : g = y := Finset.mem_singleton.mp hg
    subst g
    simpa using value_nonnegative v hn 1 B
  · exact hCA g hg
  · exact hCB g hg
  · exact value_erase_le v hn 2 C g hg
  · have he : g = y := Finset.mem_singleton.mp hg
    subst g
    simpa using value_nonnegative v hn 2 C
  · simpa [value] using hDA g hg
  · simpa [value] using hDB g hg
  · simpa [value] using hDC g hg
  · exact value_erase_le v hn 3 {y} g hg

/-- Move one actual good from the first packet to the second packet. -/
theorem complete_move_first_atom {A B C D : Finset Good}
    (hc : Complete (![A,B,C,D] : Agent → Finset Good))
    {g : Good} (hg : g ∈ A) :
    Complete (![A.erase g,insert g B,C,D] : Agent → Finset Good) := by
  have hdis : Disjoint B A := complete_row_disjoint hc (by decide : (1 : Agent) ≠ 0)
  have hs : ScalarStock (B ∪ A) B A := ⟨hdis,rfl⟩
  exact complete_swap_first (complete_recut_first_two (complete_swap_first hc) hs (hs.transfer hg))

theorem pair_heads_le_of_atoms
    {v : Valuation} (i : Agent) (a b : Good) (hab : a ≠ b) (q : ℝ)
    (ha : v i a ≤ q) (hb : v i b ≤ q) : HeadBound v i ({a,b} : Finset Good) q := by
  intro g hg
  rcases Finset.mem_insert.mp hg with rfl | hg
  · simpa [value,hab,hab.symm] using hb
  · have he := Finset.mem_singleton.mp hg
    subst g
    simpa [value,hab,hab.symm] using ha

/-- The Y receiver chooses only between the two scalar offers; its
actual remaining-pair head test is stated at their larger whole value. -/
theorem two_offer_pair_market
    {v : Valuation} (hn : Nonnegative v) (U V P : Finset Good) (y : Good)
    (hc : Complete (![U,V,P,{y}] : Agent → Finset Good))
    (h0UV : Buys v 0 U V) (h0VU : Buys v 0 V U)
    (h0UP : Buys v 0 U P) (h0VP : Buys v 0 V P)
    (h1PU : Buys v 1 P U) (h1PV : Buys v 1 P V)
    (hgate : HeadBound v 2 P (max (value v 2 U) (value v 2 V)))
    (hDU : HeadBound v 3 U (v 3 y)) (hDV : HeadBound v 3 V (v 3 y))
    (hDP : HeadBound v 3 P (v 3 y)) : HasCompleteEFX v := by
  by_cases huv : value v 2 U ≤ value v 2 V
  · have hVP : Buys v 2 V P := by simpa only [Buys,max_eq_right huv] using hgate
    exact complete_three_buys hn U P V y (complete_swap_middle hc) h0UP h0UV
      h1PU h1PV (buys_of_whole_le hn 2 huv) hVP hDU hDP hDV
  · have hvu : value v 2 V ≤ value v 2 U := (lt_of_not_ge huv).le
    have hUP : Buys v 2 U P := by simpa only [Buys,max_eq_left hvu] using hgate
    exact complete_three_buys hn V P U y (complete_cycle_three hc) h0VP h0VU
      h1PV h1PU (buys_of_whole_le hn 2 hvu) hUP hDV hDP hDU

theorem complete_recut_first_third {A B C D S U V : Finset Good}
    (hc : Complete (![A,B,C,D] : Agent → Finset Good))
    (hold : ScalarStock S A C) (hnew : ScalarStock S U V) :
    Complete (![U,B,V,D] : Agent → Finset Good) :=
  complete_swap_middle (complete_recut_first_two (complete_swap_middle hc) hold hnew)

/-- A right-hand paid pair guards two scalar receipts of the first
buyer. If the pair is sold, the second buyer's failed head is paid by
switching the two scalar receipts. -/
theorem right_pair_market
    {v : Valuation} (hn : Nonnegative v) (T P M : Finset Good) (y : Good)
    (hc : Complete (![T,P,M,{y}] : Agent → Finset Good))
    (h0TM : Buys v 0 T M) (h0TP : Buys v 0 T P)
    (h0MT : Buys v 0 M T) (h0MP : Buys v 0 M P)
    (h1PT : Buys v 1 P T) (h1PM : Buys v 1 P M) (h1MP : Buys v 1 M P)
    (hDT : HeadBound v 3 T (v 3 y)) (hDP : HeadBound v 3 P (v 3 y))
    (hDM : HeadBound v 3 M (v 3 y)) : HasCompleteEFX v := by
  apply three_packet_market hn T P M y hc
  · exact Or.inr ⟨h0MP,h0MT,h1PM,h1PT⟩
  · by_cases h1MT : Buys v 1 M T
    · exact Or.inl ⟨h0TM,h0TP,h1MT,h1MP⟩
    · have hMT := (failed_head_strict_whole hn h1MT).le
      exact Or.inr ⟨h0MT,h0MP,buys_of_whole_le hn 1 hMT,buys_mono_receipt h1MP hMT⟩
  · exact Or.inl ⟨h0TP,h0TM,h1PT,h1PM⟩
  · exact hDT
  · exact hDP
  · exact hDM

/-- Hold the first receipt fixed while the third row chooses between
the other two packets, using their actual maximum to buy its heads. -/
theorem left_fixed_two_offer_market
    {v : Valuation} (hn : Nonnegative v) (L U V : Finset Good) (y : Good)
    (hc : Complete (![L,U,V,{y}] : Agent → Finset Good))
    (h0LU : Buys v 0 L U) (h0LV : Buys v 0 L V)
    (h1UL : Buys v 1 U L) (h1VL : Buys v 1 V L)
    (h1UV : Buys v 1 U V) (h1VU : Buys v 1 V U)
    (hgate : HeadBound v 2 L (max (value v 2 U) (value v 2 V)))
    (hDL : HeadBound v 3 L (v 3 y)) (hDU : HeadBound v 3 U (v 3 y))
    (hDV : HeadBound v 3 V (v 3 y)) : HasCompleteEFX v := by
  by_cases huv : value v 2 U ≤ value v 2 V
  · have hVL : Buys v 2 V L := by simpa only [Buys,max_eq_right huv] using hgate
    exact complete_three_buys hn L U V y hc h0LU h0LV h1UL h1UV hVL
      (buys_of_whole_le hn 2 huv) hDL hDU hDV
  · have hvu : value v 2 V ≤ value v 2 U := (lt_of_not_ge huv).le
    have hUL : Buys v 2 U L := by simpa only [Buys,max_eq_left hvu] using hgate
    exact complete_three_buys hn L V U y (complete_swap_middle hc) h0LV h0LU h1VL h1VU hUL
      (buys_of_whole_le hn 2 hvu) hDL hDV hDU

end Pro22TwoClans
