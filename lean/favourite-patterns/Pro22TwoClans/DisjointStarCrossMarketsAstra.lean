import Pro22TwoClans.DisjointStarCrossContradictionAstra

/-! Literal three-packet certificates for the exact crossed two-by-two
disjoint-leaf case. The quick gate below is the corrected actual paid-head
gate, not a native-price surrogate. -/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

private theorem complete_market_literal_astra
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

namespace DisjointNativeStar
variable {v : Valuation} {x y r : Good}

/-- At a row where both leaves are unpaid, a padded hub pair has every
literal two-head natively capped. -/
theorem padded_unpaid_hub_cap_astra
    (h : DisjointNativeStar v x y r) (i : Agent) {s t : Good}
    (hs : s ∈ starOutside x y r) (ht : t ∈ starOutside x y r)
    (hst : s ≠ t)
    (hsp : s ∉ starLeaves v x y r i) (htp : t ∉ starLeaves v x y r i) :
    HeadBound v i ({r,s,t} : Finset Good) (v i (twoClanAnchors x y i)) := by
  have hrs := (Finset.mem_erase.mp hs).1.symm
  have hrt := (Finset.mem_erase.mp ht).1.symm
  have hE : ({s,t} : Finset Good) ⊆ starOutside x y r := by
    intro g hg
    simp only [Finset.mem_insert,Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · exact hs
    · exact ht
  apply head_insert_pair_le i (by simp [hst]) r (by simp [hrs,hrt]) _
  · exact h.outside_pairs i {s,t} hE (by simp [hst])
  · intro g hg
    simp only [Finset.mem_insert,Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · simpa only [value,Finset.sum_pair hrs] using (h.unpaid_leaf_strict i hs hsp).le
    · simpa only [value,Finset.sum_pair hrt] using (h.unpaid_leaf_strict i ht htp).le

theorem padded_paid_hub_bound_astra
    (h : DisjointNativeStar v x y r) (i : Agent) {q w : Good}
    (hq : q ∈ starOutside x y r) (hw : w ∈ starOutside x y r) (hqw : q ≠ w)
    (hwr : v i w ≤ v i r) (hwq : v i w ≤ v i q) :
    HeadBound v i ({r,q,w} : Finset Good) (value v i ({r,q} : Finset Good)) := by
  have hrq := (Finset.mem_erase.mp hq).1.symm
  have hrw := (Finset.mem_erase.mp hw).1.symm
  have hbound := three_atom_literal_bound_max (v := v) i hrq hrw hqw
  intro g hg
  apply (hbound g hg).trans
  simp only [value,Finset.sum_pair hrq]
  exact max_le le_rfl (max_le (by linarith) (by linarith))

private theorem foreign_market_triple_cap
    (h : DisjointNativeStar v x y r) {Q : Finset Good}
    (hQ : Q ⊆ pureGoods x y) (hQc : Q.card ≤ 3) :
    HeadBound v 3 Q (v 3 y) := by
  intro g hg
  apply h.foreign_pairs 3 (Or.inr rfl) (Q.erase g)
    ((Finset.erase_subset _ _).trans hQ)
  rw [Finset.card_erase_of_mem hg]
  omega

/-- Fast crossed exit: the raw outside triple at the opposite native
row must buy the *actual paid-pair head* of Q. This is stronger than its
native floor and is essential for the Q-takes-foreign outcome. -/
theorem crossed_quick_actual_head
    (h : DisjointNativeStar v x y r) (T Q N : Finset Good)
    (hstock : Complete (![T,Q,N,{y}] : Agent → Finset Good))
    (hT : T ⊆ starOutside x y r) (hTc : T.card ≤ 3)
    (hQ : Q ⊆ pureGoods x y) (hQc : Q.card ≤ 3)
    (hNc : N.card ≤ 2) (hNx : x ∈ N)
    (hTf : v 0 x ≤ value v 0 T)
    (hQf : v 1 x ≤ value v 1 Q) (hT1 : v 1 x ≤ value v 1 T)
    (hQ0 : HeadBound v 0 Q (v 0 x))
    (hTQ1 : Buys v 1 T Q) :
    HasCompleteEFX v := by
  have hNf (i : Agent) : v i x ≤ value v i N :=
    Finset.single_le_sum (fun g _ => h.nonnegative i g) hNx
  have hT0 := h.outside_pairs.head 0 T hT (by omega)
  have hT1' := h.outside_pairs.head 1 T hT (by omega)
  have hQ0T : Buys v 0 T Q := fun g hg => (hQ0 g hg).trans hTf
  have hQ0N : Buys v 0 N Q := fun g hg => (hQ0 g hg).trans (hNf 0)
  have hT0N : Buys v 0 N T := fun g hg => (hT0 g hg).trans (hNf 0)
  have hT1Q : Buys v 1 Q T := fun g hg => (hT1' g hg).trans hQf
  have hN0T : Buys v 0 T N :=
    buys_pair_from_native_floor h.nonnegative 0 x (h.favorite 0) hNc hTf
  have hN1Q : Buys v 1 Q N :=
    buys_pair_from_native_floor h.nonnegative 1 x (h.favorite 1) hNc hQf
  have hN1T : Buys v 1 T N :=
    buys_pair_from_native_floor h.nonnegative 1 x (h.favorite 1) hNc hT1
  apply three_packet_market h.nonnegative T Q N y hstock
  · exact Or.inr ⟨hQ0N,hT0N,hN1Q,hT1Q⟩
  · exact Or.inr ⟨hT0N,hQ0N,hN1T,hTQ1⟩
  · exact Or.inl ⟨hQ0T,hN0T,hT1Q,hN1Q⟩
  · exact h.foreign_market_triple_cap (fun g hg => Finset.mem_of_mem_erase (hT hg)) hTc
  · exact h.foreign_market_triple_cap hQ hQc
  · exact small_bundle_head_le_favorite v h.nonnegative 3 y (h.favorite 3) N hNc

/-- First crossed test: the pure owner A or the foreign row can use either
T or N; the B padded hub packet is fixed. Failure fixes both raw chooser
bills on Q. -/
theorem crossed_first_veto_astra
    (h : DisjointNativeStar v x y r) (T Q N : Finset Good)
    (hstock : Complete (![T,Q,N,{y}] : Agent → Finset Good))
    (hT : T ⊆ starOutside x y r) (hTc : T.card ≤ 3)
    (hQ : Q ⊆ pureGoods x y) (hQc : Q.card ≤ 3)
    (hNc : N.card ≤ 2) (hNx : x ∈ N)
    (hTf : v 0 x ≤ value v 0 T) (hQf : v 1 x ≤ value v 1 Q)
    (hQ0 : HeadBound v 0 Q (v 0 x))
    (hno : ¬ HasCompleteEFX v) :
    ¬ Buys v 2 N Q ∧ ¬ Buys v 2 T Q := by
  have hNf0 : v 0 x ≤ value v 0 N :=
    Finset.single_le_sum (fun g _ => h.nonnegative 0 g) hNx
  have hDN := small_bundle_head_le_favorite v h.nonnegative 3 y (h.favorite 3) N hNc
  have hDT := h.foreign_market_triple_cap (fun g hg => Finset.mem_of_mem_erase (hT hg)) hTc
  have hDQ := h.foreign_market_triple_cap hQ hQc
  apply two_candidate_market_same_literal_veto h.nonnegative 2 N T Q ?_ ?_ hno
  · intro hNT hNQ
    exact complete_market_literal_astra h.nonnegative T Q N y hstock
      (fun g hg => (hQ0 g hg).trans hTf)
      (buys_pair_from_native_floor h.nonnegative 0 x (h.favorite 0) hNc hTf)
      (fun g hg => (h.outside_pairs.head 1 T hT (by omega) g hg).trans hQf)
      (buys_pair_from_native_floor h.nonnegative 1 x (h.favorite 1) hNc hQf)
      hNT hNQ hDT hDQ hDN
  · intro hTN hTQ
    have he : (![N,Q,T,{y}] : Agent → Finset Good) =
        (fun i => (![T,Q,N,{y}] : Agent → Finset Good) ((Equiv.swap 0 2) i)) := by
      funext i
      fin_cases i <;> simp [Equiv.swap_apply_def]
    have hc : Complete (![N,Q,T,{y}] : Agent → Finset Good) := by
      rw [he]
      exact complete_row_permutation hstock (Equiv.swap 0 2)
    exact complete_market_literal_astra h.nonnegative N Q T y hc
      (fun g hg => (hQ0 g hg).trans hNf0)
      (fun g hg => (h.outside_pairs.head 0 T hT (by omega) g hg).trans hNf0)
      (buys_pair_from_native_floor h.nonnegative 1 x (h.favorite 1) hNc hQf)
      (fun g hg => (h.outside_pairs.head 1 T hT (by omega) g hg).trans hQf)
      hTN hTQ hDN hDQ hDT

/-- Second crossed test: B and the foreign row can either take the outside
T or the padded paid hub Q. It forces the physical native-pair head veto. -/
theorem crossed_second_veto_astra
    (h : DisjointNativeStar v x y r) (T Q N : Finset Good)
    (hc : Complete (![N,T,Q,{y}] : Agent → Finset Good))
    (hT : T ⊆ starOutside x y r) (hTc : T.card ≤ 3)
    (hQ : Q ⊆ pureGoods x y) (hQc : Q.card ≤ 3)
    (hNc : N.card ≤ 2) (hNx : x ∈ N)
    (hTf : v 1 x ≤ value v 1 T) (hQf : v 1 x ≤ value v 1 Q)
    (hQ0 : HeadBound v 0 Q (v 0 x))
    (hTQ1 : Buys v 1 T Q) (hno : ¬ HasCompleteEFX v) :
    ¬ Buys v 2 Q N ∧ ¬ Buys v 2 T N := by
  have hNf0 : v 0 x ≤ value v 0 N :=
    Finset.single_le_sum (fun g _ => h.nonnegative 0 g) hNx
  have hNT : Buys v 0 N T :=
    fun g hg => (h.outside_pairs.head 0 T hT (by omega) g hg).trans hNf0
  have hNQ : Buys v 0 N Q := fun g hg => (hQ0 g hg).trans hNf0
  have hDN := small_bundle_head_le_favorite v h.nonnegative 3 y (h.favorite 3) N hNc
  have hDT := h.foreign_market_triple_cap (fun g hg => Finset.mem_of_mem_erase (hT hg)) hTc
  have hDQ := h.foreign_market_triple_cap hQ hQc
  apply two_candidate_market_same_literal_veto h.nonnegative 2 Q T N ?_ ?_ hno
  · intro hQT hQN
    exact complete_market_literal_astra h.nonnegative N T Q y hc hNT hNQ
      (buys_pair_from_native_floor h.nonnegative 1 x (h.favorite 1) hNc hTf)
      hTQ1 hQN hQT hDN hDT hDQ
  · intro hTQ hTN
    exact complete_market_literal_astra h.nonnegative N Q T y (complete_swap_middle hc) hNQ hNT
      (buys_pair_from_native_floor h.nonnegative 1 x (h.favorite 1) hNc hQf)
      (fun g hg => (h.outside_pairs.head 1 T hT (by omega) g hg).trans hQf)
      hTN hTQ hDN hDQ hDT

end DisjointNativeStar
end Pro22TwoClans
