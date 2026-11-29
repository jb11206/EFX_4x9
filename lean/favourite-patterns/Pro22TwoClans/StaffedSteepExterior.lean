import Pro22TwoClans.StaffedSteep

/-!
The complete physical exterior-deletion branch of the steep staffed recut.
                                                
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

private theorem steep_exterior_named
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w r : Good}
    (h : SteepStaffedContext v x y E F t u w) (hc : SteepCut v E F u w r)
    (s : Good) (hr : r ∈ bankExterior x y E F) (hs : s ∈ bankExterior x y E F)
    (htr : t ≠ r) (hts : t ≠ s) (hrs : r ≠ s)
    (hO : bankExterior x y E F = {t,r,s})
    (hT : (steepQuartet F u w).erase r = insert s F) : HasCompleteEFX v := by
  classical
  by_contra hno
  let O := bankExterior x y E F
  let N := steepNativePair x t
  have hNval : value v 1 N = v 1 x + v 1 t := h.pair_value 1
  have hFbelow : value v 1 F < value v 1 N := by
    rw [hNval]
    linarith [h.steep,h.nonnegative 1 u,le_max_left (v 1 u) (v 1 w)]
  have hTfloor : v 1 x ≤ value v 1 ((steepQuartet F u w).erase r) := by
    rw [hT]
    exact h.pareto.2.1.2.2.trans (value_subset_monotone h.nonnegative 1 (Finset.subset_insert s F))
  have hnotguard : ¬ Buys v 1 N (insert r E) := by
    intro hguard
    exact hno (staffed_steep_scalar_gates h hc hguard (hTfloor.trans (le_max_right _ _)))
  have hEN : value v 1 N < value v 1 E := by
    by_contra! hcap
    apply hnotguard
    apply head_insert_pair_le 1 h.pareto.1.2.1 r (h.not_left hr) (value v 1 N) hcap
    intro a ha
    rw [hNval]
    linarith [(show v 1 a ≤ v 1 x from h.favorite 1 a),h.top r hr]
  have highE1 (a : Good) (ha : a ∈ O) : v 1 x + v 1 a ≤ value v 1 E := by
    rw [hNval] at hEN
    linarith [h.top a ha]
  have ownE1 : value v 1 F ≤ value v 1 E := hFbelow.le.trans hEN.le
  have hTv : value v 0 ((steepQuartet F u w).erase r) = v 0 s + value v 0 F := by
    rw [hT,value_insert v 0 s F (h.not_right hs)]
  have hFpaid0 : v 0 x ≤ value v 0 F := by
    have hd := hc.debt
    rw [hTv] at hd
    linarith [h.high s hs]
  have hEpaid1 : v 1 x ≤ value v 1 E := (h.native_pair_floor 1).trans hEN.le
  have hF0 : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 0 F :=
    ⟨h.pareto.2.1.1,h.pareto.2.1.2.1,hFpaid0⟩
  have hE1 : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 1 E :=
    ⟨h.pareto.1.1,h.pareto.1.2.1,hEpaid1⟩
  by_cases hFhigh : ∀ a ∈ O, v 0 x + v 0 a ≤ value v 0 F
  · apply hno (complete_both_high_pairs h.nonnegative h.distinct h.favorite hF0 hE1 h.pareto.2.2.1.symm ?_ ?_)
    · intro a ha
      exact hFhigh a (by simpa [O,bankExterior,Finset.union_comm] using ha)
    · intro a ha
      exact highE1 a (by simpa [O,bankExterior,Finset.union_comm] using ha)
  by_cases hother : ∃ a ∈ O, a ≠ s ∧ v 0 s ≤ v 0 a
  · obtain ⟨a,ha,has,hsa⟩ := hother
    let W := O.erase s
    let Q := insert s F
    let M := insert x W
    have hOc : O.card = 3 := staffed_exterior_card h.distinct h.pareto.1.1 h.pareto.2.1.1
      h.pareto.1.2.1 h.pareto.2.1.2.1 h.pareto.2.2.1
    have hWc : W.card = 2 := by rw [Finset.card_erase_of_mem hs,hOc]
    have hWO : W ⊆ O := Finset.erase_subset s O
    have hxW : x ∉ W := fun hh => (mem_pureGoods.mp (Finset.mem_sdiff.mp (hWO hh)).1).1 rfl
    have hQval : value v 0 Q = v 0 s + value v 0 F := value_insert v 0 s F (h.not_right hs)
    have hQabove : value v 0 E < value v 0 Q := by simpa only [hT] using hc.debt
    have hWquote (b : Good) (hb : b ∈ O) : v 0 b ≤ value v 0 W := by
      by_cases hbs : b = s
      · subst b
        exact hsa.trans (Finset.single_le_sum (fun c _ => h.nonnegative 0 c)
          (Finset.mem_erase.mpr ⟨has,ha⟩))
      · exact Finset.single_le_sum (fun c _ => h.nonnegative 0 c) (Finset.mem_erase.mpr ⟨hbs,hb⟩)
    have hMval : value v 0 M = v 0 x + value v 0 W := value_insert v 0 x W hxW
    have h0QM : Buys v 0 Q M := by
      apply anchor_two_heads_of_margin 0 x (h.favorite 0) hWc hxW (value v 0 Q)
      intro b hb
      exact (h.high b (hWO hb)).trans hQabove.le
    have h0MQ : Buys v 0 M Q := by
      apply head_insert_pair_le 0 h.pareto.2.1.2.1 s (h.not_right hs) (value v 0 M)
      · have hlow := hFhigh
        push_neg at hlow
        obtain ⟨b,hb,hdebt⟩ := hlow
        rw [hMval]
        linarith [hWquote b hb]
      · intro b hb
        rw [hMval]
        linarith [(show v 0 b ≤ v 0 x from h.favorite 0 b),hWquote s hs]
    have hwn : Nonnegative (swapXVal v) := fun i g => h.nonnegative _ _
    have hwp : ∀ i, Favorite (swapXVal v) i (twoClanAnchors x y i) := by
      intro i g
      have hh := h.favorite ((Equiv.swap 0 1) i) g
      have ha' : twoClanAnchors x y ((Equiv.swap 0 1) i) = twoClanAnchors x y i := by
        fin_cases i <;> simp [twoClanAnchors,Equiv.swap_apply_def]
      simpa only [ha',swapXVal] using hh
    have hwE : NativePaidPair (swapXVal v) (twoClanAnchors x y) (pureGoods x y) 0 E := by
      simpa [NativePaidPair,swapXVal,value] using hE1
    have hwF : NativePaidPair (swapXVal v) (twoClanAnchors x y) (pureGoods x y) 1 F := by
      simpa [NativePaidPair,swapXVal,value] using hF0
    apply hno
    apply unpermute_rows_complete_efx (Equiv.swap 0 1)
    refine staffed_high_own_actual_gates hwn h.distinct hwp hwE hwF h.pareto.2.2.1 ?_ ?_ s hs ?_ ?_
    · simpa [swapXVal,value] using highE1
    · simpa [swapXVal,value] using ownE1
    · intro j hj
      change value v 0 (M.erase j) ≤ value v 0 Q
      exact h0QM j hj
    · intro j hj
      change value v 0 (Q.erase j) ≤ value v 0 M
      exact h0MQ j hj
  have hsTop (a : Good) (ha : a ∈ O) : v 0 a ≤ v 0 s := by
    by_cases has : a = s
    · subst a; exact le_refl _
    · have hlt : v 0 a < v 0 s := by
        by_contra! hge
        exact hother ⟨a,ha,has,hge⟩
      exact hlt.le
  have hFsmall : value v 0 F < v 0 x + v 0 s := by
    by_contra! hge
    apply hFhigh
    intro a ha
    linarith [hsTop a ha]
  let Q := insert t F
  let W : Finset Good := {r,s}
  let M := insert x W
  have hWc : W.card = 2 := by simp [W,Finset.card_insert_of_notMem,hrs]
  have hWO : W ⊆ O := Finset.insert_subset_iff.mpr ⟨hr,Finset.singleton_subset_iff.mpr hs⟩
  have hxW : x ∉ W := fun hh => (mem_pureGoods.mp (Finset.mem_sdiff.mp (hWO hh)).1).1 rfl
  have htx : t ≠ x := (mem_pureGoods.mp (Finset.mem_sdiff.mp h.top_mem).1).1
  have hMval (i : Agent) : value v i M = v i x + v i r + v i s := by
    rw [value_insert v i x W hxW]
    simp [W,value,hrs]
    ring
  have hQval (i : Agent) : value v i Q = v i t + value v i F :=
    value_insert v i t F (h.not_right h.top_mem)
  have hMfloor (i : Agent) : v i x ≤ value v i M := by
    rw [hMval]
    linarith [h.nonnegative i r,h.nonnegative i s]
  have hQfloor : v 1 x ≤ value v 1 Q := h.pareto.2.1.2.2.trans
    (value_subset_monotone h.nonnegative 1 (Finset.subset_insert t F))
  have h0EQ : Buys v 0 E Q := by
    apply head_insert_pair_le 0 h.pareto.2.1.2.1 t (h.not_right h.top_mem) (value v 0 E) h.own
    intro a ha
    linarith [(show v 0 a ≤ v 0 x from h.favorite 0 a),h.high t h.top_mem]
  have h0EM : Buys v 0 E M := anchor_two_heads_of_margin 0 x (h.favorite 0) hWc hxW
    (value v 0 E) (fun a ha => h.high a (hWO ha))
  have h0MQ : Buys v 0 M Q := by
    apply head_insert_pair_le 0 h.pareto.2.1.2.1 t (h.not_right h.top_mem) (value v 0 M)
    · rw [hMval]
      linarith [h.nonnegative 0 r]
    · intro a ha
      rw [hMval]
      linarith [(show v 0 a ≤ v 0 x from h.favorite 0 a),hsTop t h.top_mem,h.nonnegative 0 r]
  have h1QM : Buys v 1 Q M := by
    apply anchor_two_heads_of_margin 1 x (h.favorite 1) hWc hxW (value v 1 Q)
    intro a ha
    rw [hQval]
    have hF1 : v 1 x ≤ value v 1 F := h.pareto.2.1.2.2
    linarith [hF1,h.top a (hWO ha)]
  have h1EM : Buys v 1 E M := anchor_two_heads_of_margin 1 x (h.favorite 1) hWc hxW
    (value v 1 E) (fun a ha => highE1 a (hWO ha))
  have h1EQ : Buys v 1 E Q := by
    apply head_insert_pair_le 1 h.pareto.2.1.2.1 t (h.not_right h.top_mem) (value v 1 E) ownE1
    intro a ha
    linarith [(show v 1 a ≤ v 1 x from h.favorite 1 a),highE1 t h.top_mem]
  have h0ME := buys_pair_from_native_floor h.nonnegative 0 x (h.favorite 0)
    (by rw [h.pareto.1.2.1] : E.card ≤ 2) (hMfloor 0)
  have h1QE := buys_pair_from_native_floor h.nonnegative 1 x (h.favorite 1)
    (by rw [h.pareto.1.2.1] : E.card ≤ 2) hQfloor
  have hstock : Complete (![E,Q,M,{y}] : Agent → Finset Good) := by
    have old := staffed_bank_partition h.distinct h.pareto.1.1 h.pareto.2.1.1
      h.pareto.1.2.1 h.pareto.2.1.2.1 h.pareto.2.2.1
    have moved := complete_move_middle_atom old (Finset.mem_insert_of_mem h.top_mem)
    have hrest : (insert x O).erase t = M := by
      change (insert x (bankExterior x y E F)).erase t = M
      rw [hO]
      ext a
      simp only [M,W,Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
      aesop
    change (insert x (bankExterior x y E F)).erase t = M at hrest
    simpa only [hrest,Q] using moved
  exact hno (three_packet_market h.nonnegative E Q M y hstock
    (Or.inr ⟨h0MQ,h0ME,h1QM,h1QE⟩)
    (Or.inr ⟨h0ME,h0MQ,h1EM,h1EQ⟩)
    (Or.inl ⟨h0EQ,h0EM,h1QE,h1QM⟩)
    (small_bundle_head_le_favorite v h.nonnegative 3 y (h.favorite 3) E (by rw [h.pareto.1.2.1]))
    (staffed_opposite_padded_bank_caps h.nonnegative h.distinct h.favorite hno
      h.pareto.1 h.pareto.2.1 h.pareto.2.2.1 3 (Or.inr rfl) h.top_mem).2
    (staffed_opposite_mixed_triple_cap h.nonnegative h.distinct h.favorite hno
      h.pareto.1 h.pareto.2.1 h.pareto.2.2.1 3 (Or.inr rfl) hWO hWc))

theorem staffed_steep_exterior_cut
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w r : Good}
    (h : SteepStaffedContext v x y E F t u w) (hc : SteepCut v E F u w r)
    (hr : r ∈ bankExterior x y E F) : HasCompleteEFX v := by
  classical
  have hrF : r ∉ F := h.not_right hr
  have hcases : r = u ∨ r = w := by
    rcases Finset.mem_insert.mp hc.mem with he | he
    · exact Or.inl he
    rcases Finset.mem_insert.mp he with he | he
    · exact Or.inr he
    · exact False.elim (hrF he)
  rcases hcases with rfl | rfl
  · apply steep_exterior_named h hc w h.left_mem h.right_mem h.top_left h.top_right h.left_right h.outside_eq
    ext a
    simp only [steepQuartet,Finset.mem_erase,Finset.mem_insert]
    have huF := h.not_right h.left_mem
    have huw := h.left_right
    aesop
  · have hO : bankExterior x y E F = {t,r,u} := by
      rw [h.outside_eq]
      ext a
      simp [or_left_comm,or_assoc,or_comm]
    apply steep_exterior_named h hc u h.right_mem h.left_mem h.top_right h.top_left h.left_right.symm hO
    ext a
    simp only [steepQuartet,Finset.mem_erase,Finset.mem_insert]
    have hwF := h.not_right h.right_mem
    have huw := h.left_right
    aesop

end Pro22TwoClans
