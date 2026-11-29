import Pro22TwoClans.OneDefectOppositePorts

/-!
Five-good reserve reduction and literal endpoint of the pinned
opposite-disjoint one-defect proof. The X budgets are actual paid pairs,
not assumed native floors. UNCHECKED pending the pinned replay.
-/

set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

namespace Pro22TwoClans
open EFXThirdMethod.Foundation EFXFourThird

namespace OneDefect

def reserveGoods (U : Finset Good) (a t : Good) : Finset Good := insert a (insert t U)

theorem DebtReserve.reserve_card
    {v : Valuation} {x y a t : Good} {P U : Finset Good}
    (s : DebtReserve v x y P U a t) : (reserveGoods U a t).card = 5 := by
  simp [reserveGoods,Finset.card_insert_of_notMem,s.stock.spare_right,
    s.omitted_not_U,s.spare_ne.symm,s.stock.right_card]

theorem DebtReserve.reserve_pure
    {v : Valuation} {x y a t : Good} {P U : Finset Good}
    (s : DebtReserve v x y P U a t) : reserveGoods U a t ⊆ pureGoods x y :=
  Finset.insert_subset_iff.mpr ⟨s.pure_a,
    Finset.insert_subset_iff.mpr ⟨s.stock.spare_pure,s.stock.right_pure⟩⟩

theorem DebtReserve.reserve_stock
    {v : Valuation} {x y a t : Good} {P U : Finset Good}
    (s : DebtReserve v x y P U a t) :
    ScalarStock (pureGoods x y) P (reserveGoods U a t) := by
  constructor
  · simpa [reserveGoods,s.omitted_not,s.spare_not_pair] using s.pair_disjoint_U
  · have hh := s.stock.union_eq
    ext g
    have hhg : g ∈ insert a P ∪ U ∪ ({t} : Finset Good) ↔ g ∈ pureGoods x y := by
      rw [hh]
    simpa only [reserveGoods,Finset.mem_union,Finset.mem_insert,
      Finset.mem_singleton,or_assoc,or_left_comm,or_comm] using hhg

theorem value_stock
    (v : Valuation) (i : Agent) {R P Q : Finset Good}
    (s : ScalarStock R P Q) : value v i R = value v i P + value v i Q := by
  rw [← s.union_eq]
  exact Finset.sum_union s.disjoint

theorem DebtReserve.reserve_value
    {v : Valuation} {x y a t : Good} {P U : Finset Good}
    (s : DebtReserve v x y P U a t) (i : Agent) :
    value v i (reserveGoods U a t) = v i a + v i t + value v i U := by
  rw [reserveGoods,value_insert v i a (insert t U)
    (by simp [s.omitted_not_U,s.spare_ne.symm]),
    value_insert v i t U s.stock.spare_right]
  ring

/-- If C's omitted atom already bridges the native gap, its actual
native pair restores the original prices immediately. -/
theorem reserve_native_restore
    {v : Valuation} {x y a t : Good} {P U : Finset Good}
    (h : Context v x y) (s : DebtReserve v x y P U a t)
    (hpaid : v 3 y ≤ value v 3 U)
    (hard : (∀ p ∈ P, v 0 a + v 0 t < v 0 p) ∧
      value v 0 U < value v 0 P ∧
      v 0 y + v 0 a < value v 0 P ∧
      v 0 y + v 0 t < value v 0 P)
    (hbridge : value v 2 P ≤ v 2 y + v 2 a) : HasCompleteEFX v := by
  have hay := (mem_pureGoods.mp s.pure_a).2
  have hAP : value v 0 P ≤ value v 0 (insert t P) :=
    value_subset_monotone h.nonnegative 0 (Finset.subset_insert _ _)
  have haP : v 0 a ≤ value v 0 P := by
    obtain ⟨p,hp⟩ := Finset.card_pos.mp (by rw [s.pair_card]; decide)
    have hh := atom_le h.nonnegative 0 hp
    linarith [hard.1 p hp,h.nonnegative 0 t]
  apply complete_bare_X h (insert t P) {y,a} U (s.pad_t_stock h)
    (Or.inl ⟨Finset.insert_subset_iff.mpr ⟨s.stock.spare_pure,s.pure_pair⟩,
      by rw [Finset.card_insert_of_notMem s.spare_not_pair,s.pair_card]⟩)
    (Or.inr Finset.card_le_two)
    (Or.inl ⟨s.stock.right_pure,s.stock.right_card.le⟩) hpaid
  · exact pair_buys 0 hay.symm
      (by linarith [hard.2.2.1,h.nonnegative 0 a]) (haP.trans hAP)
  · exact fun g hg => (value_erase_le v h.nonnegative 0 U g hg).trans
      (hard.2.1.le.trans hAP)
  · intro g hg
    simpa [value,hay.symm] using (s.head_pad_t h g hg).trans hbridge
  · intro g hg
    simpa [value,hay.symm] using (s.other_head g hg).trans hbridge

/-- Off the exceptional pair P, every original C pair is capped by the
P receipt. The cap is derived from the literal native restore veto. -/
theorem reserve_C_pair_cap
    {v : Valuation} {x y a t : Good} {P U : Finset Good}
    (h : Context v x y) (s : DebtReserve v x y P U a t)
    (hno : ¬ HasCompleteEFX v) (hpaid : v 3 y ≤ value v 3 U) :
    PairCaps.CapAt v 2 (reserveGoods U a t) 2 (value v 2 P) := by
  have hard := reserve_hard_prices_zero h s hno hpaid
  have haGap : v 2 y + v 2 a < value v 2 P := by
    by_contra! hh
    exact hno (reserve_native_restore h s hpaid hard hh)
  intro S hS hc
  obtain ⟨V,hSV,hVR,hVc⟩ := Finset.exists_subsuperset_card_eq hS hc
    (by rw [s.reserve_card]; decide)
  apply (value_subset_monotone h.nonnegative 2 hSV).trans
  by_cases hVU : V ⊆ U
  · exact SoleInternal.proper_subset_head_bound h.nonnegative s.other_head hVU
      (by rw [hVc,s.stock.right_card]; decide)
  · obtain ⟨r,hrV,hrU⟩ := Finset.not_subset.mp hVU
    have hrR := hVR hrV
    have hr : r = a ∨ r = t := by
      simpa only [reserveGoods,Finset.mem_insert,hrU,or_false] using hrR
    have hrem : (V.erase r).card = 1 := by rw [Finset.card_erase_of_mem hrV,hVc]
    obtain ⟨q,hq⟩ := Finset.card_eq_one.mp hrem
    have hqR : q ∈ reserveGoods U a t :=
      hVR (Finset.mem_of_mem_erase (by rw [hq]; simp))
    have hqfav : v 2 q ≤ v 2 y := h.favorite 2 q
    have hv := value_erase v 2 r V hrV
    have hval : value v 2 (V.erase r) = v 2 q := by simp [hq,value]
    rcases hr with rfl | rfl
    · linarith
    · linarith [s.strict_debt]

theorem reserve_X_atoms
    {v : Valuation} {x y a t : Good} {P U : Finset Good}
    (h : Context v x y) (s : DebtReserve v x y P U a t)
    (hno : ¬ HasCompleteEFX v) (hpaid : v 3 y ≤ value v 3 U)
    (i : Agent) (hi : i = 0 ∨ i = 1) :
    v i y < value v i P ∧ ∀ r ∈ reserveGoods U a t, v i r < value v i P := by
  have hh := reserve_hard_prices h s hno hpaid i hi
  have hy : v i y < value v i P := by linarith [hh.2.2.1,h.nonnegative i a]
  refine ⟨hy,?_⟩
  intro r hr
  rcases Finset.mem_insert.mp hr with rfl | hr
  · obtain ⟨p,hp⟩ := Finset.card_pos.mp (by rw [s.pair_card]; decide)
    have hpp := atom_le h.nonnegative i hp
    linarith [hh.1 p hp,h.nonnegative i t]
  rcases Finset.mem_insert.mp hr with rfl | hr
  · obtain ⟨p,hp⟩ := Finset.card_pos.mp (by rw [s.pair_card]; decide)
    have hpp := atom_le h.nonnegative i hp
    linarith [hh.1 p hp,h.nonnegative i a]
  · exact (atom_le h.nonnegative i hr).trans_lt hh.2.1

/-- An over-P reserve triple has an actual omitted reserve atom which
does not exceed either of the P atoms at its proposed X receiver. -/
theorem reserve_cheap_spare
    {v : Valuation} {x y a t : Good} {P U Q : Finset Good}
    (h : Context v x y) (s : DebtReserve v x y P U a t)
    (hno : ¬ HasCompleteEFX v) (hpaid : v 3 y ≤ value v 3 U)
    (hQ : Q ⊆ reserveGoods U a t) (hQc : Q.card = 3)
    (hpayQ : value v 0 P < value v 0 Q) :
    ∃ r ∈ reserveGoods U a t \ Q, ∀ p ∈ P, v 0 r ≤ v 0 p := by
  have hh := reserve_hard_prices_zero h s hno hpaid
  by_cases haQ : a ∈ Q
  · by_cases htQ : t ∈ Q
    · have hs : ScalarStock (reserveGoods U a t) Q (reserveGoods U a t \ Q) :=
        PairCaps.sdiff_stock hQ
      have hc : (reserveGoods U a t \ Q).card = 2 := by
        rw [Finset.card_sdiff_of_subset hQ,s.reserve_card,hQc]
      obtain ⟨r,hr⟩ := Finset.card_pos.mp (by rw [hc]; decide)
      refine ⟨r,hr,?_⟩
      intro p hp
      have hrv := atom_le h.nonnegative 0 hr
      have hval := value_stock v 0 hs
      have hRval := s.reserve_value 0
      have hpp := hh.1 p hp
      linarith [hh.2.1]
    · refine ⟨t,Finset.mem_sdiff.mpr ⟨by simp [reserveGoods],htQ⟩,?_⟩
      intro p hp
      linarith [hh.1 p hp,h.nonnegative 0 a]
  · refine ⟨a,Finset.mem_sdiff.mpr ⟨by simp [reserveGoods],haQ⟩,?_⟩
    intro p hp
    linarith [hh.1 p hp,h.nonnegative 0 t]

theorem reserve_spend_stock
    {v : Valuation} {x y a t r u : Good} {P U Q : Finset Good}
    (h : Context v x y) (s : DebtReserve v x y P U a t)
    (hQ : Q ⊆ reserveGoods U a t) (hQc : Q.card = 3)
    (hr : r ∈ reserveGoods U a t \ Q) (hu : u ∈ reserveGoods U a t \ Q)
    (hru : r ≠ u) :
    Complete (![Q,{x},insert r P,{y,u}] : Agent → Finset Good) := by
  have hPQ : Disjoint P Q := s.reserve_stock.disjoint.mono_right hQ
  have hrP : r ∉ P := Finset.disjoint_left.mp s.reserve_stock.disjoint.symm
    (Finset.mem_sdiff.mp hr).1
  have huP : u ∉ P := Finset.disjoint_left.mp s.reserve_stock.disjoint.symm
    (Finset.mem_sdiff.mp hu).1
  have hrQ := (Finset.mem_sdiff.mp hr).2
  have huQ := (Finset.mem_sdiff.mp hu).2
  have hQp := hQ.trans s.reserve_pure
  have hrL := s.reserve_pure (Finset.mem_sdiff.mp hr).1
  have huL := s.reserve_pure (Finset.mem_sdiff.mp hu).1
  have hxr := (mem_pureGoods.mp hrL).1
  have hyr := (mem_pureGoods.mp hrL).2
  have hxu := (mem_pureGoods.mp huL).1
  have hyu := (mem_pureGoods.mp huL).2
  have hxP := pure_not_x s.pure_pair
  have hyP := pure_not_y s.pure_pair
  have hxQ := pure_not_x hQp
  have hyQ := pure_not_y hQp
  apply complete_of_disjoint_card
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | contradiction
      | simpa [hrQ,huQ,hxP,hyP,hxQ,hyQ,hrP,huP,hru,hru.symm,
          hxr,hyr,hxu,hyu,hxr.symm,hyr.symm,hxu.symm,hyu.symm,h.distinct,h.distinct.symm] using hPQ
      | simpa [hrQ,huQ,hxP,hyP,hxQ,hyQ,hrP,huP,hru,hru.symm,
          hxr,hyr,hxu,hyu,hxr.symm,hyr.symm,hxu.symm,hyu.symm,h.distinct,h.distinct.symm] using hPQ.symm
      | simp [hrQ,huQ,hxP,hyP,hxQ,hyQ,hrP,huP,hru,hru.symm,
          hxr,hyr,hxu,hyu,hxr.symm,hyr.symm,hxu.symm,hyu.symm,h.distinct,h.distinct.symm]
  · rw [Fin.sum_univ_four]
    simp [Finset.card_insert_of_notMem,hrP,hyu.symm,hQc,s.pair_card]

theorem reserve_triple_spend_zero
    {v : Valuation} {x y a t : Good} {P U Q : Finset Good}
    (h : Context v x y) (s : DebtReserve v x y P U a t)
    (hno : ¬ HasCompleteEFX v) (hpaid : v 3 y ≤ value v 3 U)
    (hQ : Q ⊆ reserveGoods U a t) (hQc : Q.card = 3)
    (hpayQ : value v 0 P < value v 0 Q) : HasCompleteEFX v := by
  classical
  obtain ⟨r,hr,hcheap⟩ := reserve_cheap_spare h s hno hpaid hQ hQc hpayQ
  have hc : ((reserveGoods U a t \ Q).erase r).card = 1 := by
    rw [Finset.card_erase_of_mem hr,Finset.card_sdiff_of_subset hQ,
      s.reserve_card,hQc]
  obtain ⟨u,hu⟩ := Finset.card_eq_one.mp hc
  have hum : u ∈ (reserveGoods U a t \ Q).erase r := by rw [hu]; simp
  have huR := Finset.mem_of_mem_erase hum
  have hru := (Finset.mem_erase.mp hum).1.symm
  have hrL := s.reserve_pure (Finset.mem_sdiff.mp hr).1
  have huL := s.reserve_pure (Finset.mem_sdiff.mp huR).1
  have hQp := hQ.trans s.reserve_pure
  have hrP : r ∉ P := Finset.disjoint_left.mp s.reserve_stock.disjoint.symm
    (Finset.mem_sdiff.mp hr).1
  have hX := reserve_X_atoms h s hno hpaid 0 (Or.inl rfl)
  have hCpair := reserve_C_pair_cap h s hno hpaid
  have hCP : value v 2 P ≤ value v 2 (insert r P) :=
    value_subset_monotone h.nonnegative 2 (Finset.subset_insert _ _)
  have hCfloor := (s.original_floor h).le.trans hCP
  apply complete_bare_X h Q (insert r P) {y,u}
    (reserve_spend_stock h s hQ hQc hr huR hru)
    (Or.inl ⟨hQp,hQc.le⟩)
    (Or.inl ⟨Finset.insert_subset_iff.mpr ⟨hrL,s.pure_pair⟩,
      by rw [Finset.card_insert_of_notMem hrP,s.pair_card]⟩)
    (Or.inr Finset.card_le_two)
    (atom_le h.nonnegative 3 (by simp))
  · exact fun g hg =>
      (SoleInternal.insert_heads_of_low_pad 0 hrP hcheap g hg).trans hpayQ.le
  · exact pair_buys 0 (mem_pureGoods.mp huL).2.symm
      (hX.1.le.trans hpayQ.le)
      ((hX.2 u (Finset.mem_sdiff.mp huR).1).le.trans hpayQ.le)
  · exact fun g hg => (hCpair.head hQ (by rw [hQc]) g hg).trans hCP
  · exact pair_buys 2 (mem_pureGoods.mp huL).2.symm hCfloor
      ((h.favorite 2 u).trans hCfloor)

theorem reserve_X_three_cap
    {v : Valuation} {x y a t : Good} {P U : Finset Good}
    (h : Context v x y) (s : DebtReserve v x y P U a t)
    (hno : ¬ HasCompleteEFX v) (hpaid : v 3 y ≤ value v 3 U)
    (i : Agent) (hi : i = 0 ∨ i = 1) :
    PairCaps.CapAt v i (reserveGoods U a t) 3 (value v i P) := by
  intro S hS hc
  obtain ⟨Q,hSQ,hQR,hQc⟩ := Finset.exists_subsuperset_card_eq hS hc
    (by rw [s.reserve_card]; decide)
  apply (value_subset_monotone h.nonnegative i hSQ).trans
  by_contra! hpayQ
  apply hno
  rcases hi with rfl | rfl
  · exact reserve_triple_spend_zero h s hno hpaid hQR hQc hpayQ
  · apply unpermute_rows_complete_efx (Equiv.swap 0 1)
    have hn : ¬ HasCompleteEFX
        (fun i g => v ((Equiv.swap 0 1 : Equiv.Perm Agent) i) g) :=
      fun hh => hno (unpermute_rows_complete_efx (Equiv.swap 0 1) hh)
    exact reserve_triple_spend_zero h.swapX s.swapX hn
      (by simpa [value,Equiv.swap_apply_def] using hpaid) hQR hQc (by simpa [value] using hpayQ)

/-- The Y rows choose between a literal D-scalar reserve cut. Both
D receipts reach native y, and C's chosen whole reaches its actual y.
The two X rows use their proved P-price head budgets. -/
theorem reserve_scalar_market
    {v : Valuation} {x y : Good} {P A B : Finset Good}
    (h : Context v x y) (hPc : P.card ≤ 2)
    (hPp : P ⊆ pureGoods x y)
    (hc : Complete (![P,{x},A,B] : Agent → Finset Good))
    (hs : ScalarEFX v 3 A B)
    (hA : v 3 y ≤ value v 3 A) (hB : v 3 y ≤ value v 3 B)
    (hC : v 2 y ≤ max (value v 2 A) (value v 2 B))
    (hX : ∀ i, i = 0 ∨ i = 1 →
      HeadBound v i A (value v i P) ∧ HeadBound v i B (value v i P)) :
    HasCompleteEFX v := by
  have hBP : value v 1 P ≤ v 1 x := h.pairCap 1 (by decide) P hPp hPc
  have verify (C D : Finset Good)
      (hstock : Complete (![P,{x},C,D] : Agent → Finset Good))
      (hwhole : value v 2 D ≤ value v 2 C)
      (hfloorC : v 2 y ≤ value v 2 C)
      (hfloorD : v 3 y ≤ value v 3 D)
      (hDC : Buys v 3 D C)
      (hXC : ∀ i, i = 0 ∨ i = 1 → HeadBound v i C (value v i P))
      (hXD : ∀ i, i = 0 ∨ i = 1 → HeadBound v i D (value v i P)) :
      HasCompleteEFX v := by
    apply all_literal h.nonnegative (![P,{x},C,D] : Agent → Finset Good) hstock
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first | exact False.elim (hij rfl) | skip
    · exact singleton_buys h.nonnegative 0 P x
    · exact hXC 0 (Or.inl rfl)
    · exact hXD 0 (Or.inl rfl)
    · exact buys_pair_from_native_floor h.nonnegative 1 x (h.favorite 1)
        hPc (by simp [value])
    · intro g hg
      simpa [value] using (hXC 1 (Or.inr rfl) g hg).trans hBP
    · intro g hg
      simpa [value] using (hXD 1 (Or.inr rfl) g hg).trans hBP
    · exact buys_pair_from_native_floor h.nonnegative 2 y (h.favorite 2) hPc hfloorC
    · exact singleton_buys h.nonnegative 2 C x
    · exact buys_of_whole_le h.nonnegative 2 hwhole
    · exact buys_pair_from_native_floor h.nonnegative 3 y (h.favorite 3) hPc hfloorD
    · exact singleton_buys h.nonnegative 3 D x
    · exact hDC
  by_cases hAB : value v 2 B ≤ value v 2 A
  · exact verify A B hc hAB (by simpa [max_eq_left hAB] using hC) hB hs.1
      (fun i hi => (hX i hi).1) (fun i hi => (hX i hi).2)
  · have hBA := (lt_of_not_ge hAB).le
    exact verify B A (complete_swap_last hc) hBA
      (by simpa [max_eq_right hBA] using hC) hA hs.2
      (fun i hi => (hX i hi).2) (fun i hi => (hX i hi).1)

theorem reserve_cut_stock
    {v : Valuation} {x y a t : Good} {P U A B : Finset Good}
    (h : Context v x y) (s : DebtReserve v x y P U a t)
    (hAB : ScalarStock (insert y (reserveGoods U a t)) A B) :
    Complete (![P,{x},A,B] : Agent → Finset Good) := by
  have hbase := pure_partition_complete h.distinct s.reserve_stock
  have hc : Complete (![P,{x},reserveGoods U a t,{y}] : Agent → Finset Good) :=
    complete_swap_first hbase
  have hold : ScalarStock (insert y (reserveGoods U a t))
      (reserveGoods U a t) {y} := by
    refine ⟨by simp [pure_not_y s.reserve_pure],?_⟩
    ext g
    simp [or_comm]
  exact complete_rotate_pairs
    (complete_recut_first_two (complete_rotate_pairs hc) hold hAB)

/-- Both reserve scalar shapes complete at the original prices. -/
theorem debt_reserve_complete
    {v : Valuation} {x y a t : Good} {P U : Finset Good}
    (h : Context v x y) (s : DebtReserve v x y P U a t)
    (hpaid : v 3 y < value v 3 U) : HasCompleteEFX v := by
  classical
  by_contra hno
  let R := reserveGoods U a t
  have hRc : R.card = 5 := s.reserve_card
  have hUR : U ⊆ R := by
    intro g hg
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hg)
  have hyR : y ∉ R := pure_not_y s.reserve_pure
  have hcD : PairCaps.CapAt v 3 R 2 (v 3 y) :=
    (h.pairCap 3 (by decide)).mono s.reserve_pure
  have hcapX (i : Agent) (hi : i = 0 ∨ i = 1) :
      PairCaps.CapAt v i R 3 (value v i P) :=
    reserve_X_three_cap h s hno hpaid.le i hi
  rcases reserve_scalar h.nonnegative 3 y (h.favorite 3)
      hRc hyR hUR s.stock.right_card hpaid hcD with ⟨r,hr,hscalar⟩ | ⟨hscalar,hmargin⟩
  · have hry : r ≠ y := fun he => hyR (he ▸ hr)
    have hstock : ScalarStock (insert y R) ({y,r} : Finset Good) (R.erase r) := by
      constructor
      · simp [hyR,hry]
      · ext g
        by_cases hgr : g = r
        · subst g; simp [hr]
        · simp [hgr]
    have hfloorN : v 3 y ≤ value v 3 ({y,r} : Finset Good) :=
      atom_le h.nonnegative 3 (by simp)
    have hfloorW : v 3 y ≤ value v 3 (R.erase r) := by
      have hh := hscalar.1 r (by simp)
      have hphys : ({y,r} : Finset Good).erase r = {y} := by
        rw [Finset.erase_insert_of_ne hry.symm,Finset.erase_singleton,
          Finset.insert_empty]
      simpa only [hphys,value,Finset.sum_singleton] using hh
    have hmaxC : v 2 y ≤ max (value v 2 ({y,r} : Finset Good))
        (value v 2 (R.erase r)) :=
      (atom_le h.nonnegative 2 (by simp : y ∈ ({y,r} : Finset Good))).trans (le_max_left _ _)
    apply hno
    apply reserve_scalar_market h s.pair_card.le s.pure_pair
      (reserve_cut_stock h s hstock) hscalar hfloorN hfloorW hmaxC
    intro i hi
    have hAtoms := reserve_X_atoms h s hno hpaid.le i hi
    refine ⟨pair_buys i hry.symm hAtoms.1.le (hAtoms.2 r hr).le,?_⟩
    exact (hcapX i hi).head (Finset.erase_subset _ _)
      (by rw [Finset.card_erase_of_mem hr,hRc])
  · have hstock : ScalarStock (insert y R) U (insert y (R \ U)) := by
      constructor
      · apply Finset.disjoint_left.mpr
        intro g hg hg'
        rcases Finset.mem_insert.mp hg' with he | he
        · exact hyR (he ▸ hUR hg)
        · exact (Finset.mem_sdiff.mp he).2 hg
      · ext g
        by_cases hgU : g ∈ U
        · have hgR := hUR hgU
          simp [hgU,hgR]
        · simp [hgU,Finset.mem_sdiff]
    have hrem : R \ U = ({a,t} : Finset Good) := by
      ext g
      by_cases hga : g = a
      · subst g
        simp [R,reserveGoods,s.omitted_not_U]
      by_cases hgt : g = t
      · subst g
        simp [R,reserveGoods,s.stock.spare_right]
      · simp [R,reserveGoods,hga,hgt]
    have hfloorM : v 3 y ≤ value v 3 (insert y (R \ U)) :=
      atom_le h.nonnegative 3 (Finset.mem_insert_self _ _)
    have hmaxC : v 2 y ≤ max (value v 2 U) (value v 2 (insert y (R \ U))) :=
      (atom_le h.nonnegative 2 (Finset.mem_insert_self _ _)).trans (le_max_right _ _)
    apply hno
    apply reserve_scalar_market h s.pair_card.le s.pure_pair
      (reserve_cut_stock h s hstock) hscalar hpaid.le hfloorM hmaxC
    intro i hi
    have hh := reserve_hard_prices h s hno hpaid.le i hi
    refine ⟨fun g hg => (value_erase_le v h.nonnegative i U g hg).trans hh.2.1.le,?_⟩
    rw [hrem]
    have hpairc : ({a,t} : Finset Good).card = 2 := by
      simp [Finset.card_insert_of_notMem,s.spare_ne.symm]
    have hyn : y ∉ ({a,t} : Finset Good) := by
      have hay := (mem_pureGoods.mp s.pure_a).2
      have hty := (mem_pureGoods.mp s.stock.spare_pure).2
      simp [hay.symm,hty.symm]
    apply head_insert_pair_le i hpairc y hyn (value v i P)
    · obtain ⟨p,hp⟩ := Finset.card_pos.mp (by rw [s.pair_card]; decide)
      have hpv := atom_le h.nonnegative i hp
      have hpmin := hh.1 p hp
      simpa [value,s.spare_ne.symm] using
        (show v i a + v i t ≤ value v i P by linarith)
    · intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact hh.2.2.1.le
      · obtain rfl := Finset.mem_singleton.mp hr
        exact hh.2.2.2.le

end OneDefect
end Pro22TwoClans

