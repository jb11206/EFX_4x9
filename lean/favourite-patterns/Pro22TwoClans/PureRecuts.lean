import Pro22TwoClans.PaidSupport
import EFXFourThird.ScalarStock
import EFXFourThird.QuartetCut

/-!
Literal pure scalar recuts from the pinned two-clan route.
All heads quantify over physical deletions, without a positive-price guard.
This source is UNCHECKED pending the pinned Lean 4.36.0 replay.
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

/-- Every pure subset of size at most k is covered by the native floor. -/
def PureCap (v : Valuation) (p : Agent → Good) (L : Finset Good) (k : ℕ) : Prop :=
  ∀ i (T : Finset Good), T ⊆ L → T.card ≤ k → value v i T ≤ v i (p i)

/-- Exact-cardinality caps from the hand proof extend to smaller physical
subsets by nonnegative additivity. No atom is discarded because it is zero. -/
theorem PureCap.of_exact_card
    {v : Valuation} (hn : Nonnegative v) {p : Agent → Good}
    {L : Finset Good} {k : ℕ} (hsize : k ≤ L.card)
    (hcap : ∀ i (T : Finset Good), T ⊆ L → T.card = k →
      value v i T ≤ v i (p i)) : PureCap v p L k := by
  intro i T hT hc
  obtain ⟨K,hTK,hKL,hK⟩ := Finset.exists_subsuperset_card_eq hT hc hsize
  exact (value_subset_monotone hn i hTK).trans (hcap i K hKL hK)

theorem PureCap.head {v : Valuation} {p : Agent → Good} {L : Finset Good}
    {k : ℕ} (h : PureCap v p L k) (i : Agent) (T : Finset Good)
    (hT : T ⊆ L) (hc : T.card ≤ k + 1) :
    ∀ g ∈ T, value v i (T.erase g) ≤ v i (p i) := by
  intro g hg
  apply h i (T.erase g) ((Finset.erase_subset _ _).trans hT)
  rw [Finset.card_erase_of_mem hg]
  omega

theorem complete_row_permutation {X : Agent → Finset Good}
    (hX : Complete X) (e : Equiv.Perm Agent) : Complete (fun i => X (e i)) := by
  intro g
  obtain ⟨i, hi, hu⟩ := hX g
  refine ⟨e.symm i, by simpa using hi, ?_⟩
  intro j hj
  apply e.injective
  simpa using hu (e j) hj

theorem complete_swap_first {A B C D : Finset Good}
    (h : Complete (![A,B,C,D] : Agent → Finset Good)) :
    Complete (![B,A,C,D] : Agent → Finset Good) := by
  have he : (![B,A,C,D] : Agent → Finset Good) =
      (fun i => (![A,B,C,D] : Agent → Finset Good) (Equiv.swap 0 1 i)) := by
    funext i
    fin_cases i <;> simp [Equiv.swap_apply_def]
  rw [he]
  exact complete_row_permutation h (Equiv.swap 0 1)

theorem complete_swap_last {A B C D : Finset Good}
    (h : Complete (![A,B,C,D] : Agent → Finset Good)) :
    Complete (![A,B,D,C] : Agent → Finset Good) := by
  have he : (![A,B,D,C] : Agent → Finset Good) =
      (fun i => (![A,B,C,D] : Agent → Finset Good) (Equiv.swap 2 3 i)) := by
    funext i
    fin_cases i <;> simp [Equiv.swap_apply_def]
  rw [he]
  exact complete_row_permutation h (Equiv.swap 2 3)

/-- Two pure packets plus the two bare physical favorites assign all nine
goods exactly once. The two pure packets may have any cardinalities. -/
theorem pure_partition_complete {x y : Good} (hxy : x ≠ y)
    {P Q : Finset Good} (hs : ScalarStock (pureGoods x y) P Q) :
    Complete (![({x} : Finset Good),P,Q,{y}] : Agent → Finset Good) := by
  classical
  have hxP : x ∉ P := fun h => (mem_pureGoods.mp (hs.left_subset h)).1 rfl
  have hxQ : x ∉ Q := fun h => (mem_pureGoods.mp (hs.right_subset h)).1 rfl
  have hyP : y ∉ P := fun h => (mem_pureGoods.mp (hs.left_subset h)).2 rfl
  have hyQ : y ∉ Q := fun h => (mem_pureGoods.mp (hs.right_subset h)).2 rfl
  have hsum : P.card + Q.card = 7 := by
    rw [← Finset.card_union_of_disjoint hs.disjoint, hs.union_eq, pureGoods_card hxy]
  apply complete_of_disjoint_card
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | contradiction
      | exact hs.disjoint
      | exact hs.disjoint.symm
      | simpa [hxP, hxQ, hyP, hyQ, hxy, hxy.symm]
  · rw [Fin.sum_univ_four]
    simp
    omega

/-- Verification rule for the literal layouts used below. Singleton heads
are zero; all other physical heads are supplied explicitly. -/
theorem complete_of_two_pure_heads
    {v : Valuation} (hn : Nonnegative v) (x y : Good) (P Q : Finset Good)
    (X : Agent → Finset Good) (hc : Complete X)
    (hblocks : ∀ i, X i = {x} ∨ X i = {y} ∨ X i = P ∨ X i = Q)
    (hP : ∀ i g, g ∈ P → value v i (P.erase g) ≤ value v i (X i))
    (hQ : ∀ i g, g ∈ Q → value v i (Q.erase g) ≤ value v i (X i)) :
    HasCompleteEFX v := by
  refine ⟨X, hc, ?_⟩
  intro i j g hg
  rcases hblocks j with he | he | he | he
  · rw [he] at hg ⊢
    have hgx : g = x := Finset.mem_singleton.mp hg
    subst g
    simpa using value_nonnegative v hn i (X i)
  · rw [he] at hg ⊢
    have hgy : g = y := Finset.mem_singleton.mp hg
    subst g
    simpa using value_nonnegative v hn i (X i)
  · rw [he] at hg ⊢
    exact hP i g hg
  · rw [he] at hg ⊢
    exact hQ i g hg

theorem complete_pure_cut
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    {P Q : Finset Good} (hs : ScalarStock (pureGoods x y) P Q)
    (h0P : ∀ g ∈ P, value v 0 (P.erase g) ≤ v 0 x)
    (h0Q : ∀ g ∈ Q, value v 0 (Q.erase g) ≤ v 0 x)
    (h1Q : ∀ g ∈ Q, value v 1 (Q.erase g) ≤ value v 1 P)
    (h2P : ∀ g ∈ P, value v 2 (P.erase g) ≤ value v 2 Q)
    (h3P : ∀ g ∈ P, value v 3 (P.erase g) ≤ v 3 y)
    (h3Q : ∀ g ∈ Q, value v 3 (Q.erase g) ≤ v 3 y) :
    HasCompleteEFX v := by
  apply complete_of_two_pure_heads hn x y P Q
    (![({x} : Finset Good),P,Q,{y}]) (pure_partition_complete hxy hs)
  · intro i
    fin_cases i <;> simp
  · intro i g hg
    fin_cases i
    · simpa [value] using h0P g hg
    · exact value_erase_le v hn 1 P g hg
    · exact h2P g hg
    · simpa [value] using h3P g hg
  · intro i g hg
    fin_cases i
    · simpa [value] using h0Q g hg
    · exact h1Q g hg
    · exact value_erase_le v hn 2 Q g hg
    · simpa [value] using h3Q g hg

/-- One row cuts and the opposite-clan row chooses a greatest whole.
Both bare native guards cover both literal pure heads. -/
theorem scalar_cut_with_bare_guards
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    {P Q : Finset Good} (hc : ScalarCut v 1 (pureGoods x y) P Q)
    (h0P : ∀ g ∈ P, value v 0 (P.erase g) ≤ v 0 x)
    (h0Q : ∀ g ∈ Q, value v 0 (Q.erase g) ≤ v 0 x)
    (h3P : ∀ g ∈ P, value v 3 (P.erase g) ≤ v 3 y)
    (h3Q : ∀ g ∈ Q, value v 3 (Q.erase g) ≤ v 3 y) :
    HasCompleteEFX v := by
  rcases le_total (value v 2 P) (value v 2 Q) with h | h
  · exact complete_pure_cut hn hxy ⟨hc.1,hc.2.1⟩ h0P h0Q hc.2.2.2
      (fun g hg => (value_erase_le v hn 2 P g hg).trans h) h3P h3Q
  · exact complete_pure_cut hn hxy ⟨hc.1.symm,by simpa [Finset.union_comm] using hc.2.1⟩
      h0Q h0P hc.2.2.1
      (fun g hg => (value_erase_le v hn 2 Q g hg).trans h) h3Q h3P

/-- The 3/4 scalar branch needs only the native pure-three caps. -/
theorem pure_three_caps_scalar_three_four
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hcap : PureCap v (twoClanAnchors x y) (pureGoods x y) 3)
    {P W : Finset Good} (hc : ScalarCut v 1 (pureGoods x y) P W)
    (hP : P.card = 3) (hW : W.card = 4) : HasCompleteEFX v := by
  have hs : ScalarStock (pureGoods x y) P W := ⟨hc.1,hc.2.1⟩
  exact scalar_cut_with_bare_guards hn hxy hc
    (hcap.head 0 P hs.left_subset (by omega))
    (hcap.head 0 W hs.right_subset (by omega))
    (hcap.head 3 P hs.left_subset (by omega))
    (hcap.head 3 W hs.right_subset (by omega))

/-- The complete 2/5 scalar recut from two-clans-pure-three-cap-complete.md.
After the cheapest-item trial fails, either bare anchor can spend its actual
four-head. If both veto, the first crop already finishes. -/
theorem pure_three_caps_scalar_two_five
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hcap : PureCap v (twoClanAnchors x y) (pureGoods x y) 3)
    {P W : Finset Good} (hc : ScalarCut v 1 (pureGoods x y) P W)
    (hP : P.card = 2) (hW : W.card = 5) : HasCompleteEFX v := by
  classical
  have hs : ScalarStock (pureGoods x y) P W := ⟨hc.1,hc.2.1⟩
  obtain ⟨u,hu,hmin⟩ := Finset.exists_min_image W (v 2)
    (Finset.card_pos.mp (by omega : 0 < W.card))
  have notP (t : Good) (ht : t ∈ W) : t ∉ P :=
    Finset.disjoint_left.mp hs.disjoint.symm ht
  have hstock (t : Good) (ht : t ∈ W) := hs.transfer ht
  have hshort (t : Good) (ht : t ∈ W) : (insert t P).card = 3 := by
    rw [Finset.card_insert_of_notMem (notP t ht),hP]
  have hwide (t : Good) (ht : t ∈ W) : (W.erase t).card = 4 := by
    rw [Finset.card_erase_of_mem ht,hW]
  have cutter (t : Good) (ht : t ∈ W) :
      ∀ g ∈ W.erase t,
        value v 1 ((W.erase t).erase g) ≤ value v 1 (insert t P) := by
    intro g hg
    have hsub : (W.erase t).erase g ⊆ W.erase g := by
      intro a ha
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ha).1,
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha)⟩
    exact (value_subset_monotone hn 1 hsub).trans
      ((hc.2.2.2 g (Finset.mem_of_mem_erase hg)).trans
        (value_subset_monotone hn 1 (Finset.subset_insert t P)))
  by_cases accepts : ∀ g ∈ insert u P,
      value v 2 ((insert u P).erase g) ≤ value v 2 (W.erase u)
  · exact complete_pure_cut hn hxy (hstock u hu)
      (hcap.head 0 _ (hstock u hu).left_subset (by rw [hshort u hu]; omega))
      (hcap.head 0 _ (hstock u hu).right_subset (by rw [hwide u hu]))
      (cutter u hu) accepts
      (hcap.head 3 _ (hstock u hu).left_subset (by rw [hshort u hu]; omega))
      (hcap.head 3 _ (hstock u hu).right_subset (by rw [hwide u hu]))
  have rejected : value v 2 (W.erase u) < value v 2 (insert u P) := by
    push_neg at accepts
    obtain ⟨g,hg,hgprice⟩ := accepts
    exact hgprice.trans_le (value_erase_le v hn 2 (insert u P) g hg)
  have complement (t : Good) (ht : t ∈ W) :
      value v 2 (W.erase t) < value v 2 (insert t P) := by
    have hprice := hmin t ht
    have hwu := value_erase v 2 u W hu
    have hwt := value_erase v 2 t W ht
    have hpu := value_insert v 2 u P (notP u hu)
    have hpt := value_insert v 2 t P (notP t ht)
    linarith
  by_cases guard0 : ∀ t ∈ W, value v 0 (W.erase t) ≤ v 0 x
  · by_cases guard3 : ∀ t ∈ W, value v 3 (W.erase t) ≤ v 3 y
    · exact scalar_cut_with_bare_guards hn hxy hc
        (hcap.head 0 P hs.left_subset (by omega)) guard0
        (hcap.head 3 P hs.left_subset (by omega)) guard3
    · push_neg at guard3
      obtain ⟨t,ht,hpaid⟩ := guard3
      let Q := insert t P
      let U := W.erase t
      have hnew : ScalarStock (pureGoods x y) Q U := hstock t ht
      have hQc : Q.card = 3 := hshort t ht
      have hUc : U.card = 4 := hwide t ht
      let X : Agent → Finset Good := ![{x},Q,{y},U]
      apply complete_of_two_pure_heads hn x y Q U X
        (complete_swap_last (pure_partition_complete hxy hnew))
      · intro i
        fin_cases i <;> simp [X]
      · intro i g hg
        fin_cases i
        · simpa [X,value] using hcap.head 0 Q hnew.left_subset (by omega) g hg
        · exact value_erase_le v hn 1 Q g hg
        · simpa [X,value] using hcap.head 2 Q hnew.left_subset (by omega) g hg
        · exact (hcap.head 3 Q hnew.left_subset (by omega) g hg).trans hpaid.le
      · intro i g hg
        fin_cases i
        · simpa [X,value] using hcap.head 0 U hnew.right_subset (by omega) g hg
        · exact cutter t ht g hg
        · simpa [X,value] using hcap.head 2 U hnew.right_subset (by omega) g hg
        · exact value_erase_le v hn 3 U g hg
  · push_neg at guard0
    obtain ⟨t,ht,hpaid⟩ := guard0
    let Q := insert t P
    let U := W.erase t
    have hnew : ScalarStock (pureGoods x y) Q U := hstock t ht
    have hQc : Q.card = 3 := hshort t ht
    have hUc : U.card = 4 := hwide t ht
    let X : Agent → Finset Good := ![U,{x},Q,{y}]
    apply complete_of_two_pure_heads hn x y U Q X
      (complete_swap_first (pure_partition_complete hxy hnew.symm))
    · intro i
      fin_cases i <;> simp [X]
    · intro i g hg
      fin_cases i
      · exact value_erase_le v hn 0 U g hg
      · simpa [X,value] using hcap.head 1 U hnew.right_subset (by omega) g hg
      · exact (value_erase_le v hn 2 U g hg).trans (complement t ht).le
      · simpa [X,value] using hcap.head 3 U hnew.right_subset (by omega) g hg
    · intro i g hg
      fin_cases i
      · exact (hcap.head 0 Q hnew.left_subset (by omega) g hg).trans hpaid.le
      · simpa [X,value] using hcap.head 1 Q hnew.left_subset (by omega) g hg
      · exact value_erase_le v hn 2 Q g hg
      · simpa [X,value] using hcap.head 3 Q hnew.left_subset (by omega) g hg

end Pro22TwoClans

