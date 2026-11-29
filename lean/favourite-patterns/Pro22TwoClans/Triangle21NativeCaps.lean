import Pro22TwoClans.Triangle21NativeZero

/-! Clean-three caps of the two actual native rows in the 2+1 triangle.
The hub row is solved first; the unique-edge row then uses its actual
mate cap in the complete adverse triple market. UNCHECKED. -/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

theorem pair_complement_three_marks (L : Finset Good) (a b c : Good)
    (hc : c ∈ L) (hca : c ≠ a) (hcb : c ≠ b) :
    L \ ({a,b} : Finset Good) = insert c (L \ ({a,b,c} : Finset Good)) := by
  ext g
  by_cases hg : g = c
  · subst g
    simp [hc,hca,hcb]
  · simp [hg,Finset.mem_sdiff,and_assoc]

namespace SameClanTriangle21

variable {v : Valuation} {x y r p q : Good}

theorem r_pool (h : SameClanTriangle21 v x y r p q) :
    pureGoods x y \ ({p,q} : Finset Good) = insert r (tails x y r p q) := by
  have hh := pair_complement_three_marks (pureGoods x y) p q r h.r_pure h.rp_ne h.rq_ne
  have hK : ({p,q,r} : Finset Good) = {r,p,q} := by
    ext g
    simp [or_assoc,or_left_comm,or_comm]
  simpa only [hK,tails] using hh

theorem p_pool (h : SameClanTriangle21 v x y r p q) :
    pureGoods x y \ ({r,q} : Finset Good) = insert p (tails x y r p q) := by
  have hh := pair_complement_three_marks (pureGoods x y) r q p h.p_pure h.rp_ne.symm h.pq_ne
  have hK : ({r,q,p} : Finset Good) = {r,p,q} := by
    ext g
    simp [or_assoc,or_left_comm,or_comm]
  simpa only [hK,tails] using hh

theorem q_pool (h : SameClanTriangle21 v x y r p q) :
    pureGoods x y \ ({r,p} : Finset Good) = insert q (tails x y r p q) :=
  pair_complement_three_marks (pureGoods x y) r p q h.q_pure h.rq_ne.symm h.pq_ne.symm

theorem pool_mark (h : SameClanTriangle21 v x y r p q)
    {E : Finset Good} (hE : E ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y)) :
    ∃ m ∈ ({r,p,q} : Finset Good),
      pureGoods x y \ E = insert m (tails x y r p q) := by
  rcases h.family hE with rfl | rfl | rfl
  · exact ⟨q,by simp,h.q_pool⟩
  · exact ⟨p,by simp,h.p_pool⟩
  · exact ⟨r,by simp,h.r_pool⟩

theorem funded_zero_clean_triple_complete (h : SameClanTriangle21 v x y r p q)
    {E T : Finset Good}
    (hE : E ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y))
    (hT : T ⊆ pureGoods x y \ E) (hTc : T.card = 3)
    (hpay : v 0 x ≤ value v 0 T) : HasCompleteEFX v := by
  classical
  by_contra hno
  obtain ⟨m,hm,hM⟩ := h.pool_mark hE
  have hrO : r ∉ tails x y r p q := by simp [tails]
  have hrm : v 0 m ≤ v 0 r := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact le_rfl
    · exact h.r_dominates_p_zero.le
    · exact h.r_dominates_q_zero.le
  obtain ⟨U,hU,hUc,_,hTU⟩ := promote_bank_to_mark 0 hrO (by simpa only [hM] using hT)
    hTc (by decide) hrm (fun a ha => (h.r_dominates_tail_zero ha).le)
  have hU' : U ⊆ pureGoods x y \ ({p,q} : Finset Good) := by
    rw [h.r_pool]
    exact hU
  have hMc : (pureGoods x y \ ({p,q} : Finset Good)).card = 5 := by
    rw [Finset.card_sdiff_of_subset h.pq_paid.1,pureGoods_card h.distinct,h.pq_paid.2.1]
  obtain ⟨S,hS⟩ := exists_top_physical_subset v 0
    (pureGoods x y \ ({p,q} : Finset Good)) 3 (by omega)
  exact hno (h.funded_r_top_complete hno hS
    (hpay.trans (hTU.trans (hS.greatest U hU' hUc))))

theorem native_zero_three_caps (h : SameClanTriangle21 v x y r p q)
    (hno : ¬ HasCompleteEFX v)
    {E : Finset Good} (hE : E ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y)) :
    ∀ T : Finset Good, T ⊆ pureGoods x y \ E → T.card ≤ 3 → value v 0 T ≤ v 0 x := by
  intro T hT hc
  by_cases hsmall : T.card ≤ 2
  · exact h.clean_pair_caps hE 0 T hT hsmall
  · by_contra! hbad
    exact hno (h.funded_zero_clean_triple_complete hE hT (by omega) hbad.le)

/-- A greatest clean triple at the unique-edge row, in the pool whose
remaining marker is p, must actually use p: p strictly outranks every
true outsider. -/
theorem top_p_mem (h : SameClanTriangle21 v x y r p q) {T : Finset Good}
    (hT : TopPhysicalSubset v 1 (pureGoods x y \ ({r,q} : Finset Good)) 3 T) :
    p ∈ T := by
  classical
  by_contra hpT
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (by rw [hT.card]; decide)
  have haM : a ∈ insert p (tails x y r p q) := by
    rw [← h.p_pool]
    exact hT.subset ha
  have haO : a ∈ tails x y r p q := (Finset.mem_insert.mp haM).resolve_left
    (fun he => hpT (he ▸ ha))
  have hpM : p ∈ pureGoods x y \ ({r,q} : Finset Good) := by
    rw [h.p_pool]
    simp
  exact (not_lt_of_ge (hT.rank ha hpM hpT)) (h.p_dominates_tail_one haO)

/-- Every required literal invoice of the unique-edge row's top-three
market follows from the hub-row caps already established. -/
theorem funded_p_top_one_complete (h : SameClanTriangle21 v x y r p q)
    (hno : ¬ HasCompleteEFX v) {T : Finset Good}
    (hT : TopPhysicalSubset v 1 (pureGoods x y \ ({r,q} : Finset Good)) 3 T)
    (hpay : v 1 x ≤ value v 1 T) : HasCompleteEFX v := by
  classical
  let z := swapNativeVal v
  have hF := mem_paidSupport.mpr (show ∃ i,
    NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i {r,q} from ⟨0,h.rq_paid⟩)
  have hcaps := h.clean_pair_caps hF
  have hcaps' : PureCap z (twoClanAnchors x y) (pureGoods x y \ ({r,q} : Finset Good)) 2 := by
    intro i P hP hc
    fin_cases i
    · simpa [z,swapNativeVal,value,twoClanAnchors,Equiv.swap_apply_def] using hcaps 1 P hP hc
    · simpa [z,swapNativeVal,value,twoClanAnchors,Equiv.swap_apply_def] using hcaps 0 P hP hc
    · simpa [z,swapNativeVal,value,twoClanAnchors,Equiv.swap_apply_def] using hcaps 2 P hP hc
    · simpa [z,swapNativeVal,value,twoClanAnchors,Equiv.swap_apply_def] using hcaps 3 P hP hc
  have hzE : NativePaidPair z (twoClanAnchors x y) (pureGoods x y) 1 {r,q} := by
    refine ⟨h.rq_paid.1,h.rq_paid.2.1,?_⟩
    simpa [z,swapNativeVal,value] using h.rq_paid.2.2
  have hzpay : z 0 x ≤ value z 0 T := by simpa [z,swapNativeVal,value] using hpay
  obtain ⟨u,w,s⟩ := exists_funded_triple_stock
    (fun i g => h.nonnegative ((Equiv.swap (0 : Agent) 1) i) g) h.distinct
    (swapNative_favorite h.favorite) hT.subset hT.card hzE hzpay hcaps'
  have hpT := h.top_p_mem hT
  have spareTail (a : Good) (ha : a ∈ ({u,w} : Finset Good)) :
      a ∈ tails x y r p q := by
    have haM : a ∈ (pureGoods x y \ ({r,q} : Finset Good)) \ T := by
      rw [SharedReserveContext.pool_omission_pair s]
      exact ha
    have hamin : a ∈ insert p (tails x y r p q) := by
      rw [← h.p_pool]
      exact (Finset.mem_sdiff.mp haM).1
    exact (Finset.mem_insert.mp hamin).resolve_left
      (fun he => (Finset.mem_sdiff.mp haM).2 (he.symm ▸ hpT))
  have hs : AdverseTripleMarket z x y T {r,q} u w := by
    refine ⟨s.nonnegative,s.distinct,s.favorite,s.triple_card,s.pair_card,s.pads_ne,
      s.left_free,s.right_free,s.stock,s.triple_funded,s.pair_funded,s.triple_heads,
      ?_,?_,?_,s.spare_pair⟩
    · intro i hi a ha g hg
      have haM : a ∈ (pureGoods x y \ ({r,q} : Finset Good)) \ T := by
        rw [SharedReserveContext.pool_omission_pair s]
        exact ha
      have hsub : (insert a T).erase g ⊆ pureGoods x y \ ({r,q} : Finset Good) := by
        intro b hb
        rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hb) with rfl | hb
        · exact (Finset.mem_sdiff.mp haM).1
        · exact hT.subset hb
      have hc : ((insert a T).erase g).card ≤ 3 := by
        rw [Finset.card_erase_of_mem hg,
          Finset.card_insert_of_notMem (Finset.mem_sdiff.mp haM).2,hT.card]
      fin_cases i
      · exact False.elim (hi rfl)
      · simpa [z,swapNativeVal,value,twoClanAnchors,Equiv.swap_apply_def] using
          h.native_zero_three_caps hno hF _ hsub hc
      · simpa [z,swapNativeVal,value,twoClanAnchors,Equiv.swap_apply_def] using
          h.native_three_cap_foreign hno hF 2 (by simp) _ hsub hc
      · simpa [z,swapNativeVal,value,twoClanAnchors,Equiv.swap_apply_def] using
          h.native_three_cap_foreign hno hF 3 (by simp) _ hsub hc
    · intro a ha g hg
      have haM : a ∈ (pureGoods x y \ ({r,q} : Finset Good)) \ T := by
        rw [SharedReserveContext.pool_omission_pair s]
        exact ha
      simpa [z,swapNativeVal,value] using
        hT.wide_heads (Finset.mem_sdiff.mp haM).1 (Finset.mem_sdiff.mp haM).2 g hg
    · intro a ha i g hg
      have haO := spareTail a ha
      have haF : a ∉ ({r,q} : Finset Good) := by
        intro hh
        have haK := (Finset.mem_sdiff.mp haO).2
        simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        exact haK (by simp only [Finset.mem_insert,Finset.mem_singleton]; tauto)
      have hsub : (insert a ({r,q} : Finset Good)).erase g ⊆ pureGoods x y := by
        intro b hb
        rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hb) with rfl | hb
        · exact (Finset.mem_sdiff.mp haO).1
        · exact h.rq_paid.1 hb
      have hc : ((insert a ({r,q} : Finset Good)).erase g).card = 2 := by
        rw [Finset.card_erase_of_mem hg,Finset.card_insert_of_notMem haF,h.rq_paid.2.1]
      fin_cases i
      · have hpNo : p ∉ (insert a ({r,q} : Finset Good)).erase g := by
          intro hh
          have hpM := Finset.mem_of_mem_erase hh
          rcases Finset.mem_insert.mp hpM with he | he
          · exact (Finset.mem_sdiff.mp haO).2 (by simp [← he])
          · simpa [h.rp_ne.symm,h.pq_ne] using he
        have hneq : (insert a ({r,q} : Finset Good)).erase g ≠ ({p,q} : Finset Good) :=
          fun he => hpNo (by rw [he]; simp)
        have hh := (h.unique_pair_one_lt _ hsub hc hneq).le
        simpa [z,swapNativeVal,value,twoClanAnchors,Equiv.swap_apply_def] using hh
      · have hmark (b : Good) (hb : b ∈ ({r,q} : Finset Good)) : v 0 a ≤ v 0 b :=
          (paid_hull_endpoint_dominates_outsider h.hull h.rq_paid hb
            (Finset.mem_sdiff.mp haO).1 (Finset.mem_sdiff.mp haO).2).le
        have hh : HeadBound v 0 (insert a ({r,q} : Finset Good))
            (value v 0 ({r,q} : Finset Good)) := by
          apply head_insert_pair_le 0 h.rq_paid.2.1 a haF _ le_rfl
          intro b hb
          have har := hmark r (by simp)
          have haq := hmark q (by simp)
          simp only [value,Finset.sum_pair h.rq_ne]
          rcases Finset.mem_insert.mp hb with rfl | hb
          · linarith
          · have he : b = q := Finset.mem_singleton.mp hb
            subst b
            linarith
        simpa [z,swapNativeVal,value,twoClanAnchors,Equiv.swap_apply_def] using hh g hg
      · simpa [z,swapNativeVal,value,twoClanAnchors,Equiv.swap_apply_def] using
          h.foreign_pair_caps 2 (by simp) _ hsub hc.le
      · simpa [z,swapNativeVal,value,twoClanAnchors,Equiv.swap_apply_def] using
          h.foreign_pair_caps 3 (by simp) _ hsub hc.le
  exact unpermute_rows_complete_efx (Equiv.swap (0 : Agent) 1) hs.complete

end SameClanTriangle21
end Pro22TwoClans

