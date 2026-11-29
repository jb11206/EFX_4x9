import Pro22TwoClans.StaffedPreferredHigh

/-!
Mutual native-bank padding and top cross-funding in the own-raw staffed
route. Every literal failed pad is converted to an actual physical
core-atom exchange in the Pareto comparison.
                                                
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

private theorem own_padded_head
    {v : Valuation} (hn : Nonnegative v) (i : Agent) (x : Good) (hx : Favorite v i x)
    {E F : Finset Good} (hFc : F.card = 2) (hpaid : v i x ≤ value v i E)
    (hown : value v i F ≤ value v i E) (u w : Good) (hu : u ∉ E) (hw : w ∉ F)
    (huw : v i w ≤ v i u) : Buys v i (insert u E) (insert w F) := by
  apply head_insert_pair_le i hFc w hw (value v i (insert u E))
  · rw [value_insert v i u E hu]
    linarith [hn i u]
  · intro f hf
    rw [value_insert v i u E hu]
    linarith [hx f]

/-- The hand proof's mutual pure-pad lemma, including physical ties.
One of the two physical assignments of distinct pads is EFX at both
native rows. Both failed orientations would strictly improve the two
native banks by exchanging the actual offending core atoms. -/
theorem staffed_mutual_pads
    {v : Valuation} (hn : Nonnegative v) {x y : Good}
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    {E F : Finset Good}
    (h : ParetoStaffedBanks v (twoClanAnchors x y) (pureGoods x y) 0 1 E F)
    (hown0 : value v 0 F ≤ value v 0 E) (hown1 : value v 1 E ≤ value v 1 F)
    (u w : Good) (hu : u ∈ bankExterior x y E F) (hw : w ∈ bankExterior x y E F) :
    (Buys v 0 (insert u E) (insert w F) ∧ Buys v 1 (insert w F) (insert u E)) ∨
    (Buys v 0 (insert w E) (insert u F) ∧ Buys v 1 (insert u F) (insert w E)) := by
  classical
  let O := bankExterior x y E F
  have pure (a : Good) (ha : a ∈ O) : a ∈ pureGoods x y := (Finset.mem_sdiff.mp ha).1
  have notE (a : Good) (ha : a ∈ O) : a ∉ E :=
    fun hh => (Finset.mem_sdiff.mp ha).2 (Finset.mem_union_left F hh)
  have notF (a : Good) (ha : a ∈ O) : a ∉ F :=
    fun hh => (Finset.mem_sdiff.mp ha).2 (Finset.mem_union_right E hh)
  have sameOrder (a b : Good) (ha : a ∈ O) (hb : b ∈ O)
      (h0 : v 0 a ≤ v 0 b) (h1 : v 1 a ≤ v 1 b) :
      (Buys v 0 (insert a E) (insert b F) ∧ Buys v 1 (insert b F) (insert a E)) ∨
      (Buys v 0 (insert b E) (insert a F) ∧ Buys v 1 (insert a F) (insert b E)) := by
    have hB := own_padded_head hn 1 x (hp 1) h.1.2.1 h.2.1.2.2 hown1 b a
      (notF b hb) (notE a ha) h1
    have hA := own_padded_head hn 0 x (hp 0) h.2.1.2.1 h.1.2.2 hown0 b a
      (notE b hb) (notF a ha) h0
    by_cases hAb : Buys v 0 (insert a E) (insert b F)
    · exact Or.inl ⟨hAb,hB⟩
    by_cases hBb : Buys v 1 (insert a F) (insert b E)
    · exact Or.inr ⟨hA,hBb⟩
    exfalso
    have hrawA : value v 0 F ≤ value v 0 (insert a E) := by
      rw [value_insert v 0 a E (notE a ha)]
      linarith [hn 0 a]
    have hrawB : value v 1 E ≤ value v 1 (insert a F) := by
      rw [value_insert v 1 a F (notF a ha)]
      linarith [hn 1 a]
    have hfa : ¬ (∀ f ∈ F, v 0 b + v 0 f ≤ value v 0 (insert a E)) := by
      intro hall
      exact hAb (head_insert_pair_le 0 h.2.1.2.1 b (notF b hb) _ hrawA hall)
    have heb : ¬ (∀ e ∈ E, v 1 b + v 1 e ≤ value v 1 (insert a F)) := by
      intro hall
      exact hBb (head_insert_pair_le 1 h.1.2.1 b (notE b hb) _ hrawB hall)
    push_neg at hfa heb
    obtain ⟨f,hf,hfDebt⟩ := hfa
    obtain ⟨e,he,heDebt⟩ := heb
    have hEpad : v 0 e + v 0 b ≤ value v 0 E :=
      native_pair_mixed_pad_le 0 h.1.2.1 b
        (fun c hc => pareto_staffed_atom_ge_spare h (pure b hb) (notE b hb) (notF b hb) hc) e he
    have hFpad : v 1 f + v 1 b ≤ value v 1 F :=
      native_pair_mixed_pad_le 1 h.2.1.2.1 b
        (fun c hc => pareto_staffed_atom_ge_spare h.swap (pure b hb) (notF b hb) (notE b hb) hc) f hf
    rw [value_insert v 0 a E (notE a ha)] at hfDebt
    rw [value_insert v 1 a F (notF a ha)] at heDebt
    exact pareto_no_improving_core_exchange h he hf
      (by linarith [hn 0 a]) (by linarith [hn 1 a])
  by_cases h0 : v 0 u ≤ v 0 w
  · by_cases h1 : v 1 u ≤ v 1 w
    · exact sameOrder u w hu hw h0 h1
    · have h1' : v 1 w ≤ v 1 u := (lt_of_not_ge h1).le
      exact Or.inr ⟨own_padded_head hn 0 x (hp 0) h.2.1.2.1 h.1.2.2 hown0 w u
        (notE w hw) (notF u hu) h0,
        own_padded_head hn 1 x (hp 1) h.1.2.1 h.2.1.2.2 hown1 u w
        (notF u hu) (notE w hw) h1'⟩
  · have h0' : v 0 w ≤ v 0 u := (lt_of_not_ge h0).le
    by_cases h1 : v 1 w ≤ v 1 u
    · exact (sameOrder w u hw hu h0' h1).elim Or.inr Or.inl
    · have h1' : v 1 u ≤ v 1 w := (lt_of_not_ge h1).le
      exact Or.inl ⟨own_padded_head hn 0 x (hp 0) h.2.1.2.1 h.1.2.2 hown0 u w
        (notE u hu) (notF w hw) h0',
        own_padded_head hn 1 x (hp 1) h.1.2.1 h.2.1.2.2 hown1 w u
        (notF w hw) (notE u hu) h1'⟩

/-- A native top exterior that funds the other native margin completes
the whole own-raw sector. The second buyer's failed replacement trial
is repaired by giving it the actual unpaid padded bank. -/
theorem staffed_own_cross_funded_top
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    {E F : Finset Good}
    (h : ParetoStaffedBanks v (twoClanAnchors x y) (pureGoods x y) 0 1 E F)
    (hown0 : value v 0 F ≤ value v 0 E) (hown1 : value v 1 E ≤ value v 1 F)
    (t : Good) (ht : t ∈ bankExterior x y E F)
    (htop : ∀ a ∈ bankExterior x y E F, v 0 a ≤ v 0 t)
    (hlow : value v 0 E ≤ v 0 x + v 0 t)
    (hcross : value v 1 F ≤ v 1 x + v 1 t) : HasCompleteEFX v := by
  classical
  by_contra hno
  have hE := h.1
  have hF := h.2.1
  have hd := h.2.2.1
  let O := bankExterior x y E F
  have pure (a : Good) (ha : a ∈ O) : a ∈ pureGoods x y := (Finset.mem_sdiff.mp ha).1
  have notE (a : Good) (ha : a ∈ O) : a ∉ E :=
    fun hh => (Finset.mem_sdiff.mp ha).2 (Finset.mem_union_left F hh)
  have notF (a : Good) (ha : a ∈ O) : a ∉ F :=
    fun hh => (Finset.mem_sdiff.mp ha).2 (Finset.mem_union_right E hh)
  let N : Finset Good := {x,t}
  have htx : t ≠ x := (mem_pureGoods.mp (pure t ht)).1
  have hNc : N.card = 2 := by simp [N,Finset.card_insert_of_notMem,htx.symm]
  have nval (i : Agent) : value v i N = v i x + v i t := by simp [N,value,htx.symm]
  have nfloor (i : Agent) : v i x ≤ value v i N := by rw [nval]; linarith [hn i t]
  have hEN0 : value v 0 E ≤ value v 0 N := by simpa only [nval] using hlow
  have hFN1 : value v 1 F ≤ value v 1 N := by simpa only [nval] using hcross
  have finish (a b : Good) (ha : a ∈ O) (hb : b ∈ O)
      (hta : t ≠ a) (htb : t ≠ b) (hab : a ≠ b) (hOeq : O = {t,a,b})
      (h0PQ : Buys v 0 (insert a E) (insert b F))
      (h1QP : Buys v 1 (insert b F) (insert a E)) : False := by
    let P := insert a E
    let Q := insert b F
    have hPfloor : v 0 x ≤ value v 0 P := hE.2.2.trans
      (value_subset_monotone hn 0 (Finset.subset_insert a E))
    have hQfloor : v 1 x ≤ value v 1 Q := hF.2.2.trans
      (value_subset_monotone hn 1 (Finset.subset_insert b F))
    have h0NP : Buys v 0 N P := by
      apply head_insert_pair_le 0 hE.2.1 a (notE a ha) (value v 0 N) hEN0
      intro c hc
      rw [nval]
      have hcx : v 0 c ≤ v 0 x := hp 0 c
      linarith [hcx,htop a ha]
    have h0NQ : Buys v 0 N Q := by
      apply head_insert_pair_le 0 hF.2.1 b (notF b hb) (value v 0 N) (hown0.trans hEN0)
      intro c hc
      rw [nval]
      have hcx : v 0 c ≤ v 0 x := hp 0 c
      linarith [hcx,htop b hb]
    have hQhead : HeadBound v 1 Q (value v 1 F) :=
      native_pair_pad_heads 1 hF.2.1 b (notF b hb) (fun c hc =>
        pareto_staffed_atom_ge_spare h.swap (pure b hb) (notF b hb) (notE b hb) hc)
    have h1NQ : Buys v 1 N Q := fun c hc => (hQhead c hc).trans hFN1
    have h0PN := buys_pair_from_native_floor hn 0 x (hp 0) (by omega : N.card ≤ 2) hPfloor
    have h1QN := buys_pair_from_native_floor hn 1 x (hp 1) (by omega : N.card ≤ 2) hQfloor
    apply hno
    apply three_packet_market hn P Q N y
      (staffed_padded_split_partition hxy hE.1 hF.1 hE.2.1 hF.2.1 hd ht ha hb hta htb hab hOeq)
    · exact Or.inr ⟨h0NQ,h0NP,h1QN,h1QP⟩
    · by_cases h1NP : Buys v 1 N P
      · exact Or.inl ⟨h0PN,h0PQ,h1NP,h1NQ⟩
      · have hNP : value v 1 N ≤ value v 1 P := (failed_head_strict_whole hn h1NP).le
        have h1PQ : Buys v 1 P Q := fun c hc => (h1NQ c hc).trans hNP
        have h1PN : Buys v 1 P N := buys_pair_from_native_floor hn 1 x (hp 1)
          (by omega) ((nfloor 1).trans hNP)
        exact Or.inr ⟨h0NP,h0NQ,h1PN,h1PQ⟩
    · exact Or.inl ⟨h0PQ,h0PN,h1QP,h1QN⟩
    · exact (staffed_opposite_padded_bank_caps hn hxy hp hno hE hF hd 3 (Or.inr rfl) ha).1
    · exact (staffed_opposite_padded_bank_caps hn hxy hp hno hE hF hd 3 (Or.inr rfl) hb).2
    · exact small_bundle_head_le_favorite v hn 3 y (hp 3) N (by omega)
  have hOc : O.card = 3 := staffed_exterior_card hxy hE.1 hF.1 hE.2.1 hF.2.1 hd
  have hrem : (O.erase t).card = 2 := by rw [Finset.card_erase_of_mem ht,hOc]
  obtain ⟨u,w,huw,hew⟩ := Finset.card_eq_two.mp hrem
  have huR : u ∈ O.erase t := by rw [hew]; simp
  have hwR : w ∈ O.erase t := by rw [hew]; simp
  have hu := Finset.mem_of_mem_erase huR
  have hw := Finset.mem_of_mem_erase hwR
  have htu : t ≠ u := (Finset.mem_erase.mp huR).1.symm
  have htw : t ≠ w := (Finset.mem_erase.mp hwR).1.symm
  have hOeq : O = {t,u,w} := by
    calc
      O = insert t (O.erase t) := (Finset.insert_erase ht).symm
      _ = {t,u,w} := by rw [hew]
  rcases staffed_mutual_pads hn hp h hown0 hown1 u w hu hw with hh | hh
  · exact finish u w hu hw htu htw huw hOeq hh.1 hh.2
  · have hOeq' : O = {t,w,u} := by rw [hOeq]; ext a; simp [or_left_comm,or_assoc,or_comm]
    exact finish w u hw hu htw htu huw.symm hOeq' hh.1 hh.2

end Pro22TwoClans
