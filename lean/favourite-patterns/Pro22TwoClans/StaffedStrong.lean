import Pro22TwoClans.StaffedOwn
import Pro22TwoClans.BothClanMarkets
import EFXFourThird.RoleNormal
import EFXFourThird.OneMarket

/-!
The strongest native-margin staffed entrance from Section 1 of the
pinned both-high proof. Its assumptions are finite physical two-head
budgets; no cardinality condition drops a zero-valued deletion.
                                                
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

structure StrongStaffedContext (v : Valuation) (x y : Good) (E F : Finset Good) : Prop where
  nonnegative : Nonnegative v
  distinct : x ≠ y
  favorite : ∀ i, Favorite v i (twoClanAnchors x y i)
  left : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 0 E
  right : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 1 F
  disjoint : Disjoint E F
  strong0 : ∀ T : Finset Good, T ⊆ bankExterior x y E F → T.card = 2 →
    v 0 x + value v 0 T ≤ value v 0 E
  strong1 : ∀ T : Finset Good, T ⊆ bankExterior x y E F → T.card = 2 →
    v 1 x + value v 1 T ≤ value v 1 F

def swapXVal (v : Valuation) : Valuation := fun i g => v ((Equiv.swap 0 1) i) g
def swapYVal (v : Valuation) : Valuation := fun i g => v ((Equiv.swap 2 3) i) g

theorem StrongStaffedContext.swapX {v : Valuation} {x y : Good} {E F : Finset Good}
    (h : StrongStaffedContext v x y E F) : StrongStaffedContext (swapXVal v) x y F E := by
  have hO : bankExterior x y F E = bankExterior x y E F := by
    simp [bankExterior,Finset.union_comm]
  have hanchor (i : Agent) : twoClanAnchors x y ((Equiv.swap 0 1) i) = twoClanAnchors x y i := by
    fin_cases i <;> simp [twoClanAnchors,Equiv.swap_apply_def]
  refine ⟨fun i g => h.nonnegative _ _,h.distinct,?_,?_,?_,h.disjoint.symm,?_,?_⟩
  · intro i g
    have hh := h.favorite ((Equiv.swap 0 1) i) g
    simpa only [hanchor i,swapXVal] using hh
  · simpa [NativePaidPair,swapXVal,value,Equiv.swap_apply_def] using h.right
  · simpa [NativePaidPair,swapXVal,value,Equiv.swap_apply_def] using h.left
  · intro T hT hc
    simpa [swapXVal,value,Equiv.swap_apply_def] using h.strong1 T (by simpa only [hO] using hT) hc
  · intro T hT hc
    simpa [swapXVal,value,Equiv.swap_apply_def] using h.strong0 T (by simpa only [hO] using hT) hc

theorem StrongStaffedContext.swapY {v : Valuation} {x y : Good} {E F : Finset Good}
    (h : StrongStaffedContext v x y E F) : StrongStaffedContext (swapYVal v) x y E F := by
  have hanchor (i : Agent) : twoClanAnchors x y ((Equiv.swap 2 3) i) = twoClanAnchors x y i := by
    fin_cases i <;> simp [twoClanAnchors,Equiv.swap_apply_def]
  refine ⟨fun i g => h.nonnegative _ _,h.distinct,?_,?_,?_,h.disjoint,?_,?_⟩
  · intro i g
    have hh := h.favorite ((Equiv.swap 2 3) i) g
    simpa only [hanchor i,swapYVal] using hh
  · simpa [NativePaidPair,swapYVal,value,Equiv.swap_apply_def] using h.left
  · simpa [NativePaidPair,swapYVal,value,Equiv.swap_apply_def] using h.right
  · intro T hT hc
    simpa [swapYVal,value,Equiv.swap_apply_def] using h.strong0 T hT hc
  · intro T hT hc
    simpa [swapYVal,value,Equiv.swap_apply_def] using h.strong1 T hT hc

theorem StrongStaffedContext.outside_card
    {v : Valuation} {x y : Good} {E F : Finset Good}
    (h : StrongStaffedContext v x y E F) : (bankExterior x y E F).card = 3 :=
  staffed_exterior_card h.distinct h.left.1 h.right.1 h.left.2.1 h.right.2.1 h.disjoint

theorem StrongStaffedContext.high0
    {v : Valuation} {x y : Good} {E F : Finset Good}
    (h : StrongStaffedContext v x y E F) (t : Good) (ht : t ∈ bankExterior x y E F) :
    v 0 x + v 0 t ≤ value v 0 E := by
  have htSub : ({t} : Finset Good) ⊆ bankExterior x y E F := Finset.singleton_subset_iff.mpr ht
  obtain ⟨T,hsub,hTO,hTc⟩ := Finset.exists_subsuperset_card_eq htSub (by simp : ({t} : Finset Good).card ≤ 2)
    (by rw [h.outside_card]; decide : 2 ≤ (bankExterior x y E F).card)
  have hh := h.strong0 T hTO hTc
  have hmono := value_subset_monotone h.nonnegative 0 hsub
  have hm : v 0 t ≤ value v 0 T := by simpa only [value,Finset.sum_singleton] using hmono
  linarith

theorem StrongStaffedContext.high1
    {v : Valuation} {x y : Good} {E F : Finset Good}
    (h : StrongStaffedContext v x y E F) (t : Good) (ht : t ∈ bankExterior x y E F) :
    v 1 x + v 1 t ≤ value v 1 F := by
  have hh := h.swapX.high0 t (by simpa [bankExterior,Finset.union_comm] using ht)
  simpa [swapXVal,value,Equiv.swap_apply_def] using hh

private theorem strong_anchor_quartet_heads
    {v : Valuation} (hn : Nonnegative v) (i : Agent) (x : Good)
    (hx : Favorite v i x) (O : Finset Good) (hOc : O.card = 3) (hxO : x ∉ O)
    (b : ℝ) (hstrong : ∀ T : Finset Good, T ⊆ O → T.card = 2 → v i x + value v i T ≤ b) :
    HeadBound v i (insert x O) b := by
  intro g hg
  by_cases he : g = x
  · subst g
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (by omega : 0 < O.card)
    have hrem : (O.erase a).card = 2 := by rw [Finset.card_erase_of_mem ha,hOc]
    have hh := hstrong (O.erase a) (Finset.erase_subset _ _) hrem
    have hv := value_erase v i a O ha
    have hcap : value v i O ≤ b := by linarith [hx a]
    simpa [hxO] using hcap
  · have hgO : g ∈ O := (Finset.mem_insert.mp hg).resolve_left he
    have hrem : (O.erase g).card = 2 := by rw [Finset.card_erase_of_mem hgO,hOc]
    have hhead : (insert x O).erase g = insert x (O.erase g) := by
      ext a
      simp only [Finset.mem_erase,Finset.mem_insert]
      aesop
    rw [hhead,value_insert v i x (O.erase g) (fun hh => hxO (Finset.mem_of_mem_erase hh))]
    exact hstrong (O.erase g) (Finset.erase_subset _ _) hrem

/-- A Y native singleton guarding the anchor quartet immediately
completes the strongest entrance by a greatest-whole chooser. -/
theorem staffed_strong_anchor_quartet
    {v : Valuation} {x y : Good} {E F : Finset Good}
    (h : StrongStaffedContext v x y E F)
    (hD : HeadBound v 3 (insert x (bankExterior x y E F)) (v 3 y)) : HasCompleteEFX v := by
  let O := bankExterior x y E F
  let N := insert x O
  have hxO : x ∉ O := fun hh => (mem_pureGoods.mp (Finset.mem_sdiff.mp hh).1).1 rfl
  have nfloor (i : Agent) : v i x ≤ value v i N :=
    Finset.single_le_sum (fun a _ => h.nonnegative i a) (Finset.mem_insert_self _ _)
  have h0EN : Buys v 0 E N := strong_anchor_quartet_heads h.nonnegative 0 x (h.favorite 0)
    O h.outside_card hxO (value v 0 E) h.strong0
  have h1FN : Buys v 1 F N := strong_anchor_quartet_heads h.nonnegative 1 x (h.favorite 1)
    O h.outside_card hxO (value v 1 F) h.strong1
  have h0EF := buys_pair_from_native_floor h.nonnegative 0 x (h.favorite 0)
    (by rw [h.right.2.1] : F.card ≤ 2) h.left.2.2
  have h1FE := buys_pair_from_native_floor h.nonnegative 1 x (h.favorite 1)
    (by rw [h.left.2.1] : E.card ≤ 2) h.right.2.2
  have h0NE := buys_pair_from_native_floor h.nonnegative 0 x (h.favorite 0)
    (by rw [h.left.2.1] : E.card ≤ 2) (nfloor 0)
  have h0NF := buys_pair_from_native_floor h.nonnegative 0 x (h.favorite 0)
    (by rw [h.right.2.1] : F.card ≤ 2) (nfloor 0)
  have h1NE := buys_pair_from_native_floor h.nonnegative 1 x (h.favorite 1)
    (by rw [h.left.2.1] : E.card ≤ 2) (nfloor 1)
  have h1NF := buys_pair_from_native_floor h.nonnegative 1 x (h.favorite 1)
    (by rw [h.right.2.1] : F.card ≤ 2) (nfloor 1)
  apply three_packet_market h.nonnegative E F N y
    (staffed_bank_partition h.distinct h.left.1 h.right.1 h.left.2.1 h.right.2.1 h.disjoint)
  · exact Or.inr ⟨h0NF,h0NE,h1FN,h1FE⟩
  · exact Or.inl ⟨h0EN,h0EF,h1NE,h1NF⟩
  · exact Or.inl ⟨h0EF,h0EN,h1FE,h1FN⟩
  · exact small_bundle_head_le_favorite v h.nonnegative 3 y (h.favorite 3) E (by rw [h.left.2.1])
  · exact small_bundle_head_le_favorite v h.nonnegative 3 y (h.favorite 3) F (by rw [h.right.2.1])
  · exact hD

theorem StrongStaffedContext.exchange
    {v : Valuation} {x y : Good} {E F : Finset Good}
    (h : StrongStaffedContext v x y E F)
    (h0 : value v 0 E ≤ value v 0 F) (h1 : value v 1 F ≤ value v 1 E) :
    StrongStaffedContext v x y F E := by
  have hO : bankExterior x y F E = bankExterior x y E F := by
    simp [bankExterior,Finset.union_comm]
  refine ⟨h.nonnegative,h.distinct,h.favorite,
    ⟨h.right.1,h.right.2.1,h.left.2.2.trans h0⟩,
    ⟨h.left.1,h.left.2.1,h.right.2.2.trans h1⟩,h.disjoint.symm,?_,?_⟩
  · intro T hT hc
    exact (h.strong0 T (by simpa only [hO] using hT) hc).trans h0
  · intro T hT hc
    exact (h.strong1 T (by simpa only [hO] using hT) hc).trans h1

theorem staffed_strong_anchor_quartet_any
    {v : Valuation} {x y : Good} {E F : Finset Good}
    (h : StrongStaffedContext v x y E F) (j : Agent) (hj : j = 2 ∨ j = 3)
    (hD : HeadBound v j (insert x (bankExterior x y E F)) (v j y)) : HasCompleteEFX v := by
  rcases hj with rfl | rfl
  · apply unpermute_rows_complete_efx (Equiv.swap 2 3)
    exact staffed_strong_anchor_quartet h.swapY (by simpa [swapYVal,value,HeadBound,Equiv.swap_apply_def] using hD)
  · exact staffed_strong_anchor_quartet h hD

/-- A funded mixed x-plus-two-exterior receipt at a Y row spends the
actual leftover exterior on a native bank. -/
theorem staffed_strong_paid_mixed_own
    {v : Valuation} {x y : Good} {E F : Finset Good}
    (h : StrongStaffedContext v x y E F)
    (hown : value v 0 F ≤ value v 0 E)
    (S : Finset Good) (hSO : S ⊆ bankExterior x y E F) (hSc : S.card = 2)
    (hpay : v 2 y ≤ value v 2 (insert x S)) : HasCompleteEFX v := by
  classical
  by_contra hno
  let O := bankExterior x y E F
  have hrest : (O \ S).card = 1 := by
    rw [Finset.card_sdiff_of_subset hSO,h.outside_card,hSc]
  obtain ⟨t,htEq⟩ := Finset.card_eq_one.mp hrest
  have htR : t ∈ O \ S := by rw [htEq]; simp
  have ht : t ∈ O := (Finset.mem_sdiff.mp htR).1
  have htS : t ∉ S := (Finset.mem_sdiff.mp htR).2
  have hS : S = O.erase t := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      exact Finset.mem_erase.mpr ⟨fun he => htS (he ▸ ha),hSO ha⟩
    · rw [Finset.card_erase_of_mem ht,h.outside_card,hSc]
  have hOS : O ⊆ pureGoods x y := fun _ hh => (Finset.mem_sdiff.mp hh).1
  have hxO : x ∉ O := fun hh => (mem_pureGoods.mp (hOS hh)).1 rfl
  have hxS : x ∉ S := fun hh => hxO (hSO hh)
  have htx : t ≠ x := (mem_pureGoods.mp (hOS ht)).1
  have htF : t ∉ F := fun hh => (Finset.mem_sdiff.mp ht).2 (Finset.mem_union_right E hh)
  let Q := insert t F
  let T := insert x S
  have qfloor : v 1 x ≤ value v 1 Q := h.right.2.2.trans
    (value_subset_monotone h.nonnegative 1 (Finset.subset_insert t F))
  have hstock : Complete (![E,Q,T,{y}] : Agent → Finset Good) := by
    have moved := complete_move_middle_atom
      (staffed_bank_partition h.distinct h.left.1 h.right.1 h.left.2.1 h.right.2.1 h.disjoint)
      (Finset.mem_insert_of_mem ht)
    have he : (insert x O).erase t = insert x S := by
      rw [hS]
      ext a
      simp only [Finset.mem_erase,Finset.mem_insert]
      aesop
    change (insert x (bankExterior x y E F)).erase t = insert x S at he
    simpa only [he,Q,T] using moved
  have h0EQ : Buys v 0 E Q := by
    apply head_insert_pair_le 0 h.right.2.1 t htF (value v 0 E) hown
    intro a ha
    linarith [(show v 0 a ≤ v 0 x from h.favorite 0 a),h.high0 t ht]
  have h0ET : Buys v 0 E T := anchor_two_heads_of_margin 0 x (h.favorite 0) hSc hxS
    (value v 0 E) (fun a ha => h.high0 a (hSO ha))
  have h1QT : Buys v 1 Q T := by
    have hh : HeadBound v 1 T (value v 1 F) := anchor_two_heads_of_margin 1 x (h.favorite 1)
      hSc hxS (value v 1 F) (fun a ha => h.high1 a (hSO ha))
    exact fun a ha => (hh a ha).trans
      (value_subset_monotone h.nonnegative 1 (Finset.subset_insert t F))
  have h2TE : Buys v 2 T E := buys_pair_from_native_floor h.nonnegative 2 y (h.favorite 2)
    (by rw [h.left.2.1]) hpay
  have h2TQ : Buys v 2 T Q := fun a ha =>
    ((staffed_opposite_padded_bank_caps h.nonnegative h.distinct h.favorite hno
      h.left h.right h.disjoint 2 (Or.inl rfl) ht).2 a ha).trans hpay
  exact hno (complete_three_buys h.nonnegative E Q T y hstock h0EQ h0ET
    (buys_pair_from_native_floor h.nonnegative 1 x (h.favorite 1) (by rw [h.left.2.1]) qfloor)
    h1QT h2TE h2TQ
    (small_bundle_head_le_favorite v h.nonnegative 3 y (h.favorite 3) E (by rw [h.left.2.1]))
    (staffed_opposite_padded_bank_caps h.nonnegative h.distinct h.favorite hno
      h.left h.right h.disjoint 3 (Or.inr rfl) ht).2
    (staffed_opposite_mixed_triple_cap h.nonnegative h.distinct h.favorite hno
      h.left h.right h.disjoint 3 (Or.inr rfl) hSO hSc))

theorem staffed_strong_paid_mixed
    {v : Valuation} {x y : Good} {E F : Finset Good}
    (h : StrongStaffedContext v x y E F)
    (S : Finset Good) (hSO : S ⊆ bankExterior x y E F) (hSc : S.card = 2)
    (hpay : v 2 y ≤ value v 2 (insert x S)) : HasCompleteEFX v := by
  by_cases h0 : value v 0 F ≤ value v 0 E
  · exact staffed_strong_paid_mixed_own h h0 S hSO hSc hpay
  by_cases h1 : value v 1 E ≤ value v 1 F
  · apply unpermute_rows_complete_efx (Equiv.swap 0 1)
    refine staffed_strong_paid_mixed_own h.swapX ?_ S ?_ hSc ?_
    · simpa [swapXVal,value,Equiv.swap_apply_def] using h1
    · simpa [bankExterior,Finset.union_comm] using hSO
    · simpa [swapXVal,value,Equiv.swap_apply_def] using hpay
  · have he := h.exchange (lt_of_not_ge h0).le (lt_of_not_ge h1).le
    exact staffed_strong_paid_mixed_own he (lt_of_not_ge h0).le S
      (by simpa [bankExterior,Finset.union_comm] using hSO) hSc hpay

theorem staffed_strong_paid_mixed_any
    {v : Valuation} {x y : Good} {E F : Finset Good}
    (h : StrongStaffedContext v x y E F)
    (S : Finset Good) (hSO : S ⊆ bankExterior x y E F) (hSc : S.card = 2)
    (j : Agent) (hj : j = 2 ∨ j = 3)
    (hpay : v j y ≤ value v j (insert x S)) : HasCompleteEFX v := by
  rcases hj with rfl | rfl
  · exact staffed_strong_paid_mixed h S hSO hSc hpay
  · apply unpermute_rows_complete_efx (Equiv.swap 2 3)
    exact staffed_strong_paid_mixed h.swapY S hSO hSc (by simpa [swapYVal,value,Equiv.swap_apply_def] using hpay)

def YFundedPair (v : Valuation) (x y : Good) (T : Finset Good) : Prop :=
  ∃ j : Agent, (j = 2 ∨ j = 3) ∧ NativePaidPair v (twoClanAnchors x y) (pureGoods x y) j T

/-- In the strongest residual, the entire outside triple beats native y
and every physical exterior atom beats foreign x at each Y observer. -/
theorem strong_outside_dominates_foreign
    {v : Valuation} {x y : Good} {E F : Finset Good}
    (h : StrongStaffedContext v x y E F) (hno : ¬ HasCompleteEFX v)
    (j : Agent) (hj : j = 2 ∨ j = 3) :
    v j y < value v j (bankExterior x y E F) ∧
      ∀ t ∈ bankExterior x y E F, v j x < v j t := by
  classical
  let O := bankExterior x y E F
  have hxO : x ∉ O := fun hh => (mem_pureGoods.mp (Finset.mem_sdiff.mp hh).1).1 rfl
  have lowMixed (T : Finset Good) (hT : T ⊆ O) (hTc : T.card = 2) :
      v j x + value v j T < v j y := by
    by_contra! hpay
    have hxT : x ∉ T := fun hh => hxO (hT hh)
    apply hno (staffed_strong_paid_mixed_any h T hT hTc j hj ?_)
    rw [value_insert v j x T hxT]
    exact hpay
  have hOy : v j y < value v j O := by
    by_contra! hcap
    apply hno (staffed_strong_anchor_quartet_any h j hj ?_)
    intro g hg
    by_cases he : g = x
    · subst g
      change value v j ((insert x O).erase x) ≤ v j y
      simpa only [Finset.erase_insert hxO] using hcap
    · have hgO : g ∈ O := (Finset.mem_insert.mp hg).resolve_left he
      have hc : (O.erase g).card = 2 := by rw [Finset.card_erase_of_mem hgO,h.outside_card]
      have hhead : (insert x O).erase g = insert x (O.erase g) := by
        ext a
        simp only [Finset.mem_erase,Finset.mem_insert]
        aesop
      rw [hhead,value_insert v j x (O.erase g) (fun hh => hxO (Finset.mem_of_mem_erase hh))]
      exact (lowMixed (O.erase g) (Finset.erase_subset _ _) hc).le
  refine ⟨hOy,?_⟩
  intro t ht
  have hc : (O.erase t).card = 2 := by rw [Finset.card_erase_of_mem ht,h.outside_card]
  have hh := lowMixed (O.erase t) (Finset.erase_subset _ _) hc
  have hv := value_erase v j t O ht
  linarith

theorem strong_foreign_core_cap
    {v : Valuation} {x y : Good} {E F : Finset Good}
    (h : StrongStaffedContext v x y E F) (hno : ¬ HasCompleteEFX v)
    (j : Agent) (hj : j = 2 ∨ j = 3) (c : Good) (hc : c ∈ E ∪ F) :
    v j x + v j c < v j y := by
  classical
  let O := bankExterior x y E F
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (by rw [h.outside_card]; decide : 0 < O.card)
  have htCore : t ∉ E ∪ F := (Finset.mem_sdiff.mp ht).2
  have hct : c ≠ t := fun he => htCore (he ▸ hc)
  have hcL : c ∈ pureGoods x y := (Finset.union_subset h.left.1 h.right.1) hc
  have htL : t ∈ pureGoods x y := (Finset.mem_sdiff.mp ht).1
  have hpair : ({c,t} : Finset Good) ⊆ pureGoods x y :=
    Finset.insert_subset_iff.mpr ⟨hcL,Finset.singleton_subset_iff.mpr htL⟩
  have hcard : ({c,t} : Finset Good).card = 2 := by simp [Finset.card_insert_of_notMem,hct]
  have hcap := staffed_opposite_exterior_pair_cap h.nonnegative h.distinct h.favorite hno
    h.left h.right h.disjoint j hj hpair hcard (by simp) ht
  have hxt := (strong_outside_dominates_foreign h hno j hj).2 t ht
  have hp : value v j ({c,t} : Finset Good) = v j c + v j t := by simp [value,hct]
  rw [hp] at hcap
  linarith

/-- A physical core triple is guarded at Y if it contains no Y-paid
pure pair. Its mixed x-plus-core heads use the residual foreign cap. -/
theorem strong_core_triple_caps
    {v : Valuation} {x y : Good} {E F : Finset Good}
    (h : StrongStaffedContext v x y E F) (hno : ¬ HasCompleteEFX v)
    (T : Finset Good) (hT : T ⊆ insert x (E ∪ F)) (hTc : T.card = 3)
    (havoid : ∀ P : Finset Good, YFundedPair v x y P → ¬ P ⊆ T)
    (j : Agent) (hj : j = 2 ∨ j = 3) : HeadBound v j T (v j y) := by
  classical
  intro g hg
  let P := T.erase g
  have hPc : P.card = 2 := by rw [Finset.card_erase_of_mem hg,hTc]
  have hPT : P ⊆ T := Finset.erase_subset _ _
  by_cases hxP : x ∈ P
  · have hr : (P.erase x).card = 1 := by rw [Finset.card_erase_of_mem hxP,hPc]
    obtain ⟨c,hcEq⟩ := Finset.card_eq_one.mp hr
    have hcR : c ∈ P.erase x := by rw [hcEq]; simp
    have hcP : c ∈ P := Finset.mem_of_mem_erase hcR
    have hcx : c ≠ x := (Finset.mem_erase.mp hcR).1
    have hcCore : c ∈ E ∪ F := (Finset.mem_insert.mp (hT (hPT hcP))).resolve_left hcx
    have hh := (strong_foreign_core_cap h hno j hj c hcCore).le
    have hv := value_erase v j x P hxP
    rw [hcEq] at hv
    rw [show value v j ({c} : Finset Good) = v j c by simp [value]] at hv
    change value v j P ≤ v j y
    linarith
  · have hPL : P ⊆ pureGoods x y := by
      intro c hc
      have hcx : c ≠ x := fun he => hxP (he ▸ hc)
      have hcCore := (Finset.mem_insert.mp (hT (hPT hc))).resolve_left hcx
      exact (Finset.union_subset h.left.1 h.right.1) hcCore
    by_contra! hpay
    have hpj : twoClanAnchors x y j = y := by rcases hj with rfl | rfl <;> rfl
    have hpaid : YFundedPair v x y P := ⟨j,hj,hPL,hPc,by simpa only [hpj] using hpay.le⟩
    exact havoid P hpaid hPT

theorem strong_y_pairs_intersect
    {v : Valuation} {x y : Good} {E F : Finset Good}
    (h : StrongStaffedContext v x y E F) (hno : ¬ HasCompleteEFX v)
    {P Q : Finset Good} (hP : YFundedPair v x y P) (hQ : YFundedPair v x y Q) :
    ∃ a, a ∈ P ∧ a ∈ Q := by
  apply Finset.not_disjoint_iff.mp
  intro hd
  obtain ⟨i,hi,hpi⟩ := hP
  obtain ⟨j,hj,hqj⟩ := hQ
  exact hno (complete_both_clan_union_markets h.nonnegative h.distinct h.favorite
    h.left h.right h.disjoint hi hj hpi hqj hd)

/-- Finish any checked pair/triple allocation of the five x/core goods;
the other Y row receives the whole outside triple above its native floor. -/
theorem staffed_strong_core_finish
    {v : Valuation} {x y : Good} {E F : Finset Good}
    (h : StrongStaffedContext v x y E F) (hno : ¬ HasCompleteEFX v)
    (A B : Finset Good)
    (hc : Complete (![A,B,bankExterior x y E F,{y}] : Agent → Finset Good))
    (hA : value v 0 E ≤ value v 0 A) (hB : value v 1 F ≤ value v 1 B)
    (hAB : Buys v 0 A B) (hBA : Buys v 1 B A)
    (hY : ∀ j : Agent, j = 2 ∨ j = 3 →
      HeadBound v j A (v j y) ∧ HeadBound v j B (v j y)) : HasCompleteEFX v := by
  let O := bankExterior x y E F
  have h0AO : Buys v 0 A O := by
    intro g hg
    have hc : (O.erase g).card = 2 := by rw [Finset.card_erase_of_mem hg,h.outside_card]
    have hh := h.strong0 (O.erase g) (Finset.erase_subset _ _) hc
    linarith [h.nonnegative 0 x]
  have h1BO : Buys v 1 B O := by
    intro g hg
    have hc : (O.erase g).card = 2 := by rw [Finset.card_erase_of_mem hg,h.outside_card]
    have hh := h.strong1 (O.erase g) (Finset.erase_subset _ _) hc
    linarith [h.nonnegative 1 x]
  have h2floor : v 2 y ≤ value v 2 O := (strong_outside_dominates_foreign h hno 2 (Or.inl rfl)).1.le
  have hDO : HeadBound v 3 O (v 3 y) := by
    intro g hg
    have hc : (O.erase g).card = 2 := by rw [Finset.card_erase_of_mem hg,h.outside_card]
    have hOL : O ⊆ pureGoods x y := fun _ hh => (Finset.mem_sdiff.mp hh).1
    have hOE : Disjoint O E := by
      apply Finset.disjoint_left.mpr
      intro a ha haE
      exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_union_left F haE)
    exact (staffed_opposite_disjoint_pair_cap h.nonnegative h.distinct h.favorite hno
      h.left h.right 3 (Or.inr rfl) ((Finset.erase_subset _ _).trans hOL) hc
      (Or.inl (hOE.mono_left (Finset.erase_subset _ _)))).le
  exact complete_three_buys h.nonnegative A B O y hc hAB h0AO hBA h1BO
    (fun g hg => ((hY 2 (Or.inl rfl)).1 g hg).trans h2floor)
    (fun g hg => ((hY 2 (Or.inl rfl)).2 g hg).trans h2floor)
    (hY 3 (Or.inr rfl)).1 (hY 3 (Or.inr rfl)).2 hDO

theorem staffed_core_pair_triple_stock
    {x y : Good} (hxy : x ≠ y) {E F : Finset Good}
    (hE : E ⊆ pureGoods x y) (hF : F ⊆ pureGoods x y)
    (hcE : E.card = 2) (hcF : F.card = 2) (hd : Disjoint E F)
    {a b : Good} (hab : a ≠ b) (hEeq : E = {a,b}) :
    Complete (![({x,a} : Finset Good),insert b F,bankExterior x y E F,{y}] : Agent → Finset Good) := by
  have ha : a ∈ E := by simp [hEeq]
  have hb : b ∈ E := by simp [hEeq]
  have hax : a ≠ x := (mem_pureGoods.mp (hE ha)).1
  have hbx : b ≠ x := (mem_pureGoods.mp (hE hb)).1
  have hxO : x ∉ bankExterior x y E F := fun hh =>
    (mem_pureGoods.mp (Finset.mem_sdiff.mp hh).1).1 rfl
  have old := staffed_bank_partition hxy hE hF hcE hcF hd
  have step1 := complete_swap_first (complete_move_middle_atom
    (complete_swap_first old) (Finset.mem_insert_self x (bankExterior x y E F)))
  have step2 := complete_move_first_atom step1 (Finset.mem_insert_of_mem hb)
  have hleft : (insert x E).erase b = ({x,a} : Finset Good) := by
    rw [hEeq]
    ext g
    simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
    aesop
  simpa [hleft,hxO] using step2

theorem yFundedPair_swapX_iff {v : Valuation} {x y : Good} {T : Finset Good} :
    YFundedPair (swapXVal v) x y T ↔ YFundedPair v x y T := by
  constructor <;> intro hh
  · obtain ⟨j,hj,hp⟩ := hh
    rcases hj with rfl | rfl
    · exact ⟨2,Or.inl rfl,by simpa [NativePaidPair,swapXVal,value,Equiv.swap_apply_def] using hp⟩
    · exact ⟨3,Or.inr rfl,by simpa [NativePaidPair,swapXVal,value,Equiv.swap_apply_def] using hp⟩
  · obtain ⟨j,hj,hp⟩ := hh
    rcases hj with rfl | rfl
    · exact ⟨2,Or.inl rfl,by simpa [NativePaidPair,swapXVal,value,Equiv.swap_apply_def] using hp⟩
    · exact ⟨3,Or.inr rfl,by simpa [NativePaidPair,swapXVal,value,Equiv.swap_apply_def] using hp⟩

theorem staffed_strong_empty_y_own
    {v : Valuation} {x y : Good} {E F : Finset Good}
    (h : StrongStaffedContext v x y E F)
    (hempty : ∀ T : Finset Good, ¬ YFundedPair v x y T)
    (hown : value v 0 F ≤ value v 0 E) : HasCompleteEFX v := by
  classical
  by_contra hno
  obtain ⟨a,ha,haMax⟩ := Finset.exists_max_image E (v 0)
    (Finset.card_pos.mp (by rw [h.left.2.1]; decide))
  have hr : (E.erase a).card = 1 := by rw [Finset.card_erase_of_mem ha,h.left.2.1]
  obtain ⟨b,hbEq⟩ := Finset.card_eq_one.mp hr
  have hbR : b ∈ E.erase a := by rw [hbEq]; simp
  have hb : b ∈ E := Finset.mem_of_mem_erase hbR
  have hab : a ≠ b := (Finset.mem_erase.mp hbR).1.symm
  have hEeq : E = {a,b} := by
    have hh := Finset.insert_erase ha
    rw [hbEq] at hh
    exact hh.symm
  have hax : a ≠ x := (mem_pureGoods.mp (h.left.1 ha)).1
  have hbF : b ∉ F := fun hh => Finset.disjoint_left.mp h.disjoint hb hh
  let A : Finset Good := {x,a}
  let B := insert b F
  have hAc : A.card = 2 := by simp [A,Finset.card_insert_of_notMem,hax.symm]
  have hBc : B.card = 3 := by rw [Finset.card_insert_of_notMem hbF,h.right.2.1]
  have aval : value v 0 A = v 0 x + v 0 a := by simp [A,value,hax.symm]
  have eval : value v 0 E = v 0 a + v 0 b := by simp [hEeq,value,hab]
  have hA : value v 0 E ≤ value v 0 A := by rw [aval,eval]; linarith [(show v 0 b ≤ v 0 x from h.favorite 0 b)]
  have hB : value v 1 F ≤ value v 1 B := value_subset_monotone h.nonnegative 1 (Finset.subset_insert b F)
  have hAB : Buys v 0 A B := by
    apply head_insert_pair_le 0 h.right.2.1 b hbF (value v 0 A) (hown.trans hA)
    intro c hc
    rw [aval]
    linarith [(show v 0 c ≤ v 0 x from h.favorite 0 c),haMax b hb]
  have hBA : Buys v 1 B A := buys_pair_from_native_floor h.nonnegative 1 x (h.favorite 1)
    (by omega) (h.right.2.2.trans hB)
  have hBcore : B ⊆ insert x (E ∪ F) := by
    intro c hc
    apply Finset.mem_insert_of_mem
    rcases Finset.mem_insert.mp hc with he | he
    · exact Finset.mem_union_left F (he.symm ▸ hb)
    · exact Finset.mem_union_right E he
  apply hno (staffed_strong_core_finish h hno A B
    (staffed_core_pair_triple_stock h.distinct h.left.1 h.right.1 h.left.2.1 h.right.2.1
      h.disjoint hab hEeq) hA hB hAB hBA ?_)
  intro j hj
  have hjFav : Favorite v j y := by rcases hj with rfl | rfl <;> exact h.favorite _
  exact ⟨small_bundle_head_le_favorite v h.nonnegative j y hjFav A (by omega),
    strong_core_triple_caps h hno B hBcore hBc
      (fun P hp => False.elim (hempty P hp)) j hj⟩

theorem staffed_strong_empty_y
    {v : Valuation} {x y : Good} {E F : Finset Good}
    (h : StrongStaffedContext v x y E F)
    (hempty : ∀ T : Finset Good, ¬ YFundedPair v x y T) : HasCompleteEFX v := by
  by_cases h0 : value v 0 F ≤ value v 0 E
  · exact staffed_strong_empty_y_own h hempty h0
  by_cases h1 : value v 1 E ≤ value v 1 F
  · apply unpermute_rows_complete_efx (Equiv.swap 0 1)
    exact staffed_strong_empty_y_own h.swapX
      (fun T hp => hempty T (yFundedPair_swapX_iff.mp hp)) (by simpa [swapXVal,value,Equiv.swap_apply_def] using h1)
  · exact staffed_strong_empty_y_own (h.exchange (lt_of_not_ge h0).le (lt_of_not_ge h1).le)
      hempty (lt_of_not_ge h0).le

private theorem pair_eq_of_two_members {P : Finset Good} (hc : P.card = 2)
    {a b : Good} (ha : a ∈ P) (hb : b ∈ P) (hab : a ≠ b) : P = {a,b} := by
  symm
  apply Finset.eq_of_subset_of_card_le
    (Finset.insert_subset_iff.mpr ⟨ha,Finset.singleton_subset_iff.mpr hb⟩)
  simp [hc,Finset.card_insert_of_notMem,hab]

theorem strong_y_pair_four_edges
    {v : Valuation} {x y : Good} {E F : Finset Good}
    (h : StrongStaffedContext v x y E F) (hno : ¬ HasCompleteEFX v)
    {a b u w : Good} (hE : E = {a,b}) (hF : F = {u,w})
    {P : Finset Good} (hp : YFundedPair v x y P) :
    P = {a,u} ∨ P = {a,w} ∨ P = {b,u} ∨ P = {b,w} := by
  obtain ⟨j,hj,hpaid⟩ := hp
  obtain ⟨⟨c,hcE,hcP⟩,⟨d,hdF,hdP⟩⟩ :=
    staffed_opposite_intersection h.nonnegative h.distinct h.favorite hno h.left h.right j hj hpaid
  have hcd : c ≠ d := fun he => Finset.disjoint_left.mp h.disjoint hcE (he.symm ▸ hdF)
  have hP := pair_eq_of_two_members hpaid.2.1 hcP hdP hcd
  have hc : c = a ∨ c = b := by simpa [hE] using hcE
  have hd : d = u ∨ d = w := by simpa [hF] using hdF
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> simp [hP]

theorem strong_y_complement_cap
    {v : Valuation} {x y : Good} {E F P T : Finset Good}
    (h : StrongStaffedContext v x y E F) (hno : ¬ HasCompleteEFX v)
    (hP : YFundedPair v x y P) (hT : T ⊆ pureGoods x y) (hcT : T.card = 2)
    (hd : Disjoint T P) (i : Agent) (hi : i = 0 ∨ i = 1) : value v i T < v i x := by
  obtain ⟨j,hj,hPaid⟩ := hP
  have hpi : twoClanAnchors x y i = x := by rcases hi with rfl | rfl <;> rfl
  by_contra! hpay
  have htPaid : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i T :=
    ⟨hT,hcT,by simpa only [hpi] using hpay⟩
  exact hno (opposite_paid_pairs h.nonnegative x y h.distinct h.favorite hi hj htPaid hPaid hd)

/-- Two Y edges sharing one physical hub complete the strongest route.
The complementary X pair caps pay every literal head of the hub-omitting
native triple. -/
theorem staffed_strong_two_y_edges
    {v : Valuation} {x y : Good} {E F : Finset Good}
    (h : StrongStaffedContext v x y E F)
    (a b u w : Good) (hab : a ≠ b) (huw : u ≠ w)
    (hE : E = {a,b}) (hF : F = {u,w})
    (hAU : YFundedPair v x y ({a,u} : Finset Good))
    (hAW : YFundedPair v x y ({a,w} : Finset Good)) : HasCompleteEFX v := by
  classical
  by_contra hno
  have haE : a ∈ E := by simp [hE]
  have hbE : b ∈ E := by simp [hE]
  have huF : u ∈ F := by simp [hF]
  have hwF : w ∈ F := by simp [hF]
  have cross (c : Good) (hc : c ∈ E) (d : Good) (hd : d ∈ F) : c ≠ d :=
    fun he => Finset.disjoint_left.mp h.disjoint hc (he.symm ▸ hd)
  have hau := cross a haE u huF
  have haw := cross a haE w hwF
  have hbu := cross b hbE u huF
  have hbw := cross b hbE w hwF
  have hax : a ≠ x := (mem_pureGoods.mp (h.left.1 haE)).1
  have hbF : b ∉ F := fun hh => Finset.disjoint_left.mp h.disjoint hbE hh
  have hub (P : Finset Good) (hp : YFundedPair v x y P) : a ∈ P := by
    by_contra haP
    obtain ⟨c,hcP,hcAU⟩ := strong_y_pairs_intersect h hno hp hAU
    have huP : u ∈ P := by
      rcases Finset.mem_insert.mp hcAU with he | he
      · exact False.elim (haP (he ▸ hcP))
      · exact (Finset.mem_singleton.mp he) ▸ hcP
    obtain ⟨d,hdP,hdAW⟩ := strong_y_pairs_intersect h hno hp hAW
    have hwP : w ∈ P := by
      rcases Finset.mem_insert.mp hdAW with he | he
      · exact False.elim (haP (he ▸ hdP))
      · exact (Finset.mem_singleton.mp he) ▸ hdP
    obtain ⟨j,hj,hpaid⟩ := hp
    have hPF : P = F := (pair_eq_of_two_members hpaid.2.1 huP hwP huw).trans hF.symm
    have hcap := (staffed_opposite_raw_caps h.nonnegative h.distinct h.favorite hno
      h.left h.right h.disjoint j hj).2
    have hjp : twoClanAnchors x y j = y := by rcases hj with rfl | rfl <;> rfl
    have hpay := hpaid.2.2
    rw [hjp,hPF] at hpay
    linarith
  have hBU : ({b,u} : Finset Good) ⊆ pureGoods x y := Finset.insert_subset_iff.mpr
    ⟨h.left.1 hbE,Finset.singleton_subset_iff.mpr (h.right.1 huF)⟩
  have hBW : ({b,w} : Finset Good) ⊆ pureGoods x y := Finset.insert_subset_iff.mpr
    ⟨h.left.1 hbE,Finset.singleton_subset_iff.mpr (h.right.1 hwF)⟩
  have dBUAW : Disjoint ({b,u} : Finset Good) {a,w} := by
    apply Finset.disjoint_left.mpr
    intro c hc hc'
    simp only [Finset.mem_insert,Finset.mem_singleton] at hc hc'
    aesop
  have dBWAU : Disjoint ({b,w} : Finset Good) {a,u} := by
    apply Finset.disjoint_left.mpr
    intro c hc hc'
    simp only [Finset.mem_insert,Finset.mem_singleton] at hc hc'
    aesop
  have capBU := strong_y_complement_cap h hno hAW hBU
    (by simp [Finset.card_insert_of_notMem,hbu]) dBUAW 0 (Or.inl rfl)
  have capBW := strong_y_complement_cap h hno hAU hBW
    (by simp [Finset.card_insert_of_notMem,hbw]) dBWAU 0 (Or.inl rfl)
  have valBU : value v 0 ({b,u} : Finset Good) = v 0 b + v 0 u := by simp [value,hbu]
  have valBW : value v 0 ({b,w} : Finset Good) = v 0 b + v 0 w := by simp [value,hbw]
  have valE : value v 0 E = v 0 a + v 0 b := by simp [hE,value,hab]
  have valF : value v 0 F = v 0 u + v 0 w := by simp [hF,value,huw]
  rw [valBU] at capBU
  rw [valBW] at capBW
  have hpayE : v 0 x ≤ value v 0 E := h.left.2.2
  rw [valE] at hpayE
  let A : Finset Good := {x,a}
  let B := insert b F
  have hAc : A.card = 2 := by simp [A,Finset.card_insert_of_notMem,hax.symm]
  have hBc : B.card = 3 := by rw [Finset.card_insert_of_notMem hbF,h.right.2.1]
  have valA : value v 0 A = v 0 x + v 0 a := by simp [A,value,hax.symm]
  have hA : value v 0 E ≤ value v 0 A := by rw [valE,valA]; linarith [(show v 0 b ≤ v 0 x from h.favorite 0 b)]
  have hB : value v 1 F ≤ value v 1 B := value_subset_monotone h.nonnegative 1 (Finset.subset_insert b F)
  have hAB : Buys v 0 A B := by
    apply head_insert_pair_le 0 h.right.2.1 b hbF (value v 0 A)
    · rw [valA,valF]
      linarith [(show v 0 a ≤ v 0 x from h.favorite 0 a)]
    · intro c hc
      rw [hF] at hc
      rw [valA]
      rcases Finset.mem_insert.mp hc with rfl | hc
      · linarith [h.nonnegative 0 a]
      · have he := Finset.mem_singleton.mp hc
        subst c
        linarith [h.nonnegative 0 a]
  have hBA : Buys v 1 B A := buys_pair_from_native_floor h.nonnegative 1 x (h.favorite 1)
    (by omega) (h.right.2.2.trans hB)
  have hBcore : B ⊆ insert x (E ∪ F) := by
    intro c hc
    apply Finset.mem_insert_of_mem
    rcases Finset.mem_insert.mp hc with he | he
    · exact Finset.mem_union_left F (he.symm ▸ hbE)
    · exact Finset.mem_union_right E he
  have haB : a ∉ B := by
    intro hh
    rcases Finset.mem_insert.mp hh with he | he
    · exact hab he
    · exact Finset.disjoint_left.mp h.disjoint haE he
  apply hno (staffed_strong_core_finish h hno A B
    (staffed_core_pair_triple_stock h.distinct h.left.1 h.right.1 h.left.2.1 h.right.2.1 h.disjoint hab hE)
    hA hB hAB hBA ?_)
  intro j hj
  have hjFav : Favorite v j y := by rcases hj with rfl | rfl <;> exact h.favorite _
  exact ⟨small_bundle_head_le_favorite v h.nonnegative j y hjFav A (by omega),
    strong_core_triple_caps h hno B hBcore hBc
      (fun P hp hPB => haB (hPB (hub P hp))) j hj⟩

/-- Exactly one opposite funded edge: the literal h+v head gate is
tested, and its failure pays the complementary mixed triple repair. -/
theorem staffed_strong_one_y_edge
    {v : Valuation} {x y : Good} {E F : Finset Good}
    (h : StrongStaffedContext v x y E F)
    (a b u w : Good) (hab : a ≠ b) (huw : u ≠ w)
    (hE : E = {a,b}) (hF : F = {u,w})
    (hAU : YFundedPair v x y ({a,u} : Finset Good))
    (hunique : ∀ P : Finset Good, YFundedPair v x y P → P = {a,u}) : HasCompleteEFX v := by
  classical
  by_contra hno
  have haE : a ∈ E := by simp [hE]
  have hbE : b ∈ E := by simp [hE]
  have huF : u ∈ F := by simp [hF]
  have hwF : w ∈ F := by simp [hF]
  have cross (c : Good) (hc : c ∈ E) (d : Good) (hd : d ∈ F) : c ≠ d :=
    fun he => Finset.disjoint_left.mp h.disjoint hc (he.symm ▸ hd)
  have hau := cross a haE u huF
  have haw := cross a haE w hwF
  have hbu := cross b hbE u huF
  have hbw := cross b hbE w hwF
  have hax : a ≠ x := (mem_pureGoods.mp (h.left.1 haE)).1
  have hbx : b ≠ x := (mem_pureGoods.mp (h.left.1 hbE)).1
  have hux : u ≠ x := (mem_pureGoods.mp (h.right.1 huF)).1
  have hwx : w ≠ x := (mem_pureGoods.mp (h.right.1 hwF)).1
  have huE : u ∉ E := fun hh => Finset.disjoint_left.mp h.disjoint hh huF
  have hwE : w ∉ E := fun hh => Finset.disjoint_left.mp h.disjoint hh hwF
  have hBW : ({b,w} : Finset Good) ⊆ pureGoods x y := Finset.insert_subset_iff.mpr
    ⟨h.left.1 hbE,Finset.singleton_subset_iff.mpr (h.right.1 hwF)⟩
  have dBWAU : Disjoint ({b,w} : Finset Good) {a,u} := by
    apply Finset.disjoint_left.mpr
    intro c hc hc'
    simp only [Finset.mem_insert,Finset.mem_singleton] at hc hc'
    aesop
  have capBW (i : Agent) (hi : i = 0 ∨ i = 1) : v i b + v i w < v i x := by
    have hh := strong_y_complement_cap h hno hAU hBW
      (by simp [Finset.card_insert_of_notMem,hbw]) dBWAU i hi
    simpa [value,hbw] using hh
  have valE (i : Agent) : value v i E = v i a + v i b := by simp [hE,value,hab]
  have valF (i : Agent) : value v i F = v i u + v i w := by simp [hF,value,huw]
  have hpaidF : v 1 x ≤ value v 1 F := h.right.2.2
  rw [valF] at hpaidF
  have hbu1 : v 1 b < v 1 u := by linarith [capBW 1 (Or.inr rfl)]
  let A := insert w E
  let B : Finset Good := {x,u}
  have hAc : A.card = 3 := by rw [Finset.card_insert_of_notMem hwE,h.left.2.1]
  have hBc : B.card = 2 := by simp [B,Finset.card_insert_of_notMem,hux.symm]
  have valB (i : Agent) : value v i B = v i x + v i u := by simp [B,value,hux.symm]
  have hA : value v 0 E ≤ value v 0 A := value_subset_monotone h.nonnegative 0 (Finset.subset_insert w E)
  have hB : value v 1 F ≤ value v 1 B := by rw [valB,valF]; linarith [(show v 1 w ≤ v 1 x from h.favorite 1 w)]
  have hAB : Buys v 0 A B := buys_pair_from_native_floor h.nonnegative 0 x (h.favorite 0)
    (by omega) (h.left.2.2.trans hA)
  have hstock : Complete (![A,B,bankExterior x y E F,{y}] : Agent → Finset Good) := by
    have hh := complete_swap_first (staffed_core_pair_triple_stock h.distinct h.right.1 h.left.1
      h.right.2.1 h.left.2.1 h.disjoint.symm huw hF)
    simpa [bankExterior,Finset.union_comm] using hh
  have hAcore : A ⊆ insert x (E ∪ F) := by
    intro c hc
    apply Finset.mem_insert_of_mem
    rcases Finset.mem_insert.mp hc with he | he
    · exact Finset.mem_union_right E (he.symm ▸ hwF)
    · exact Finset.mem_union_left F he
  have huA : u ∉ A := by simp [A,huw,huE]
  by_cases hgate : v 1 a + v 1 w ≤ value v 1 B
  · have hBA : Buys v 1 B A := by
      apply head_insert_pair_le 1 h.left.2.1 w hwE (value v 1 B)
      · rw [valB,valE]
        linarith [(show v 1 a ≤ v 1 x from h.favorite 1 a)]
      · intro c hc
        rw [hE] at hc
        rcases Finset.mem_insert.mp hc with rfl | hc
        · linarith
        · have he := Finset.mem_singleton.mp hc
          subst c
          rw [valB]
          linarith [capBW 1 (Or.inr rfl),h.nonnegative 1 u]
    apply hno (staffed_strong_core_finish h hno A B hstock hA hB hAB hBA ?_)
    intro j hj
    have hjFav : Favorite v j y := by rcases hj with rfl | rfl <;> exact h.favorite _
    refine ⟨strong_core_triple_caps h hno A hAcore hAc ?_ j hj,
      small_bundle_head_le_favorite v h.nonnegative j y hjFav B (by omega)⟩
    intro P hp hPA
    exact huA (hPA (by simp [hunique P hp]))
  · let A' : Finset Good := {x,b,u}
    let B' : Finset Good := {a,w}
    have hA'c : A'.card = 3 := by
      simp [A',Finset.card_insert_of_notMem,hbx.symm,hux.symm,hbu]
    have hB'c : B'.card = 2 := by simp [B',Finset.card_insert_of_notMem,haw]
    have valA' (i : Agent) : value v i A' = v i x + v i b + v i u := by
      simp [A',value,hbx.symm,hux.symm,hbu]
      ring
    have valB' (i : Agent) : value v i B' = v i a + v i w := by simp [B',value,haw]
    have hdebt : value v 1 B < value v 1 B' := by rw [valB']; exact lt_of_not_ge hgate
    have hA' : value v 0 E ≤ value v 0 A' := by rw [valE,valA']; linarith [(show v 0 a ≤ v 0 x from h.favorite 0 a),h.nonnegative 0 u]
    have hB' : value v 1 F ≤ value v 1 B' := hB.trans hdebt.le
    have hA'B' : Buys v 0 A' B' := buys_pair_from_native_floor h.nonnegative 0 x (h.favorite 0)
      (by omega) (h.left.2.2.trans hA')
    have hB'A' : Buys v 1 B' A' := by
      have hcbu : ({b,u} : Finset Good).card = 2 := by simp [Finset.card_insert_of_notMem,hbu]
      have hxBU : x ∉ ({b,u} : Finset Good) := by simp [hbx.symm,hux.symm]
      apply head_insert_pair_le 1 hcbu x hxBU (value v 1 B')
      · have hp : value v 1 ({b,u} : Finset Good) = v 1 b + v 1 u := by simp [value,hbu]
        rw [hp]
        have hn := hdebt
        rw [valB] at hn
        linarith [(show v 1 b ≤ v 1 x from h.favorite 1 b)]
      · intro c hc
        have hn := hdebt
        rw [valB] at hn
        rcases Finset.mem_insert.mp hc with rfl | hc
        · linarith
        · have he := Finset.mem_singleton.mp hc
          subst c
          exact hn.le
    have hnew : ScalarStock (A ∪ B) A' B' := by
      constructor
      · apply Finset.disjoint_left.mpr
        intro c hc hc'
        simp only [A',B',Finset.mem_insert,Finset.mem_singleton] at hc hc'
        aesop
      · ext c
        simp only [A',B',A,B,hE,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
        aesop
    have hold : ScalarStock (A ∪ B) A B :=
      ⟨complete_row_disjoint hstock (by decide : (0 : Agent) ≠ 1),rfl⟩
    have hstock' := complete_recut_first_two hstock hold hnew
    have hA'core : A' ⊆ insert x (E ∪ F) := by
      intro c hc
      rcases Finset.mem_insert.mp hc with he | hc
      · exact Finset.mem_insert.mpr (Or.inl he)
      apply Finset.mem_insert_of_mem
      rcases Finset.mem_insert.mp hc with he | hc
      · exact Finset.mem_union_left F (he.symm ▸ hbE)
      · exact Finset.mem_union_right E ((Finset.mem_singleton.mp hc).symm ▸ huF)
    have haA' : a ∉ A' := by simp [A',hax,hab,hau]
    apply hno (staffed_strong_core_finish h hno A' B' hstock' hA' hB' hA'B' hB'A' ?_)
    intro j hj
    have hjFav : Favorite v j y := by rcases hj with rfl | rfl <;> exact h.favorite _
    refine ⟨strong_core_triple_caps h hno A' hA'core hA'c ?_ j hj,
      small_bundle_head_le_favorite v h.nonnegative j y hjFav B' (by omega)⟩
    intro P hp hPA
    exact haA' (hPA (by simp [hunique P hp]))

/-- Complete the entire strongest-both-high staffed entrance from the
pinned hand proof. The global Y pair family is reduced to zero, one,
or two incident physical edges, with disjoint Y edges sent to the
proved both-clan union-matching endpoint. -/
theorem complete_strong_staffed
    {v : Valuation} {x y : Good} {E F : Finset Good}
    (h : StrongStaffedContext v x y E F) : HasCompleteEFX v := by
  classical
  by_contra hno
  by_cases hempty : ∀ P : Finset Good, ¬ YFundedPair v x y P
  · exact hno (staffed_strong_empty_y h hempty)
  push_neg at hempty
  obtain ⟨P,hP⟩ := hempty
  obtain ⟨j,hj,hPaid⟩ := hP
  obtain ⟨⟨a,haE,haP⟩,⟨u,huF,huP⟩⟩ :=
    staffed_opposite_intersection h.nonnegative h.distinct h.favorite hno h.left h.right j hj hPaid
  have cross (c : Good) (hc : c ∈ E) (d : Good) (hd : d ∈ F) : c ≠ d :=
    fun he => Finset.disjoint_left.mp h.disjoint hc (he.symm ▸ hd)
  have hau := cross a haE u huF
  have hPeq := pair_eq_of_two_members hPaid.2.1 haP huP hau
  have hAU : YFundedPair v x y ({a,u} : Finset Good) :=
    ⟨j,hj,by simpa only [hPeq] using hPaid⟩
  have hEc : (E.erase a).card = 1 := by rw [Finset.card_erase_of_mem haE,h.left.2.1]
  obtain ⟨b,hbEq⟩ := Finset.card_eq_one.mp hEc
  have hbR : b ∈ E.erase a := by rw [hbEq]; simp
  have hbE : b ∈ E := Finset.mem_of_mem_erase hbR
  have hab : a ≠ b := (Finset.mem_erase.mp hbR).1.symm
  have hE : E = {a,b} := by
    have hh := Finset.insert_erase haE
    rw [hbEq] at hh
    exact hh.symm
  have hFc : (F.erase u).card = 1 := by rw [Finset.card_erase_of_mem huF,h.right.2.1]
  obtain ⟨w,hwEq⟩ := Finset.card_eq_one.mp hFc
  have hwR : w ∈ F.erase u := by rw [hwEq]; simp
  have hwF : w ∈ F := Finset.mem_of_mem_erase hwR
  have huw : u ≠ w := (Finset.mem_erase.mp hwR).1.symm
  have hF : F = {u,w} := by
    have hh := Finset.insert_erase huF
    rw [hwEq] at hh
    exact hh.symm
  by_cases hAW : YFundedPair v x y ({a,w} : Finset Good)
  · exact hno (staffed_strong_two_y_edges h a b u w hab huw hE hF hAU hAW)
  by_cases hBU : YFundedPair v x y ({b,u} : Finset Good)
  · apply hno
    apply unpermute_rows_complete_efx (Equiv.swap 0 1)
    exact staffed_strong_two_y_edges h.swapX u w a b huw hab hF hE
      (yFundedPair_swapX_iff.mpr (by simpa [Finset.pair_comm] using hAU))
      (yFundedPair_swapX_iff.mpr (by simpa [Finset.pair_comm] using hBU))
  have huniq (T : Finset Good) (hp : YFundedPair v x y T) : T = {a,u} := by
    rcases strong_y_pair_four_edges h hno hE hF hp with he | he | he | he
    · exact he
    · exact False.elim (hAW (he ▸ hp))
    · exact False.elim (hBU (he ▸ hp))
    · have hbw := cross b hbE w hwF
      have haw := cross a haE w hwF
      have hbu := cross b hbE u huF
      obtain ⟨c,hcT,hcAU⟩ := strong_y_pairs_intersect h hno hp hAU
      rw [he] at hcT
      simp only [Finset.mem_insert,Finset.mem_singleton] at hcT hcAU
      aesop
  exact hno (staffed_strong_one_y_edge h a b u w hab huw hE hF hAU huniq)

private theorem staffed_both_high_middle
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    {E F : Finset Good}
    (h : ParetoStaffedBanks v (twoClanAnchors x y) (pureGoods x y) 0 1 E F)
    (hhigh0 : ∀ t ∈ bankExterior x y E F, v 0 x + v 0 t ≤ value v 0 E)
    (hhigh1 : ∀ t ∈ bankExterior x y E F, v 1 x + v 1 t ≤ value v 1 F)
    (hnot : ¬ ∀ T : Finset Good, T ⊆ bankExterior x y E F → T.card = 2 →
      v 1 x + value v 1 T ≤ value v 1 F) : HasCompleteEFX v := by
  classical
  let O := bankExterior x y E F
  have hOc : O.card = 3 := staffed_exterior_card hxy h.1.1 h.2.1.1 h.1.2.1 h.2.1.2.1 h.2.2.1
  obtain ⟨t,ht,hmin⟩ := Finset.exists_min_image O (v 1) (Finset.card_pos.mp (by omega))
  push_neg at hnot
  obtain ⟨T,hT,hTc,hpay⟩ := hnot
  have hbound := erase_min_majorizes_two hn 1 O hOc t ht hmin T hT (by omega)
  have hmiddle : value v 1 F ≤ v 1 x + value v 1 (O.erase t) := by linarith
  exact staffed_high_middle_pareto hn hxy hp h hhigh0 hhigh1 t ht hmin hmiddle

/-- Entire both-high staffed sector, with the middle physical pair cut
and the strongest K2,2 residual both discharged. -/
theorem complete_both_high_staffed
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    {E F : Finset Good}
    (h : ParetoStaffedBanks v (twoClanAnchors x y) (pureGoods x y) 0 1 E F)
    (hhigh0 : ∀ t ∈ bankExterior x y E F, v 0 x + v 0 t ≤ value v 0 E)
    (hhigh1 : ∀ t ∈ bankExterior x y E F, v 1 x + v 1 t ≤ value v 1 F) : HasCompleteEFX v := by
  classical
  by_cases hs0 : ∀ T : Finset Good, T ⊆ bankExterior x y E F → T.card = 2 →
      v 0 x + value v 0 T ≤ value v 0 E
  · by_cases hs1 : ∀ T : Finset Good, T ⊆ bankExterior x y E F → T.card = 2 →
        v 1 x + value v 1 T ≤ value v 1 F
    · exact complete_strong_staffed ⟨hn,hxy,hp,h.1,h.2.1,h.2.2.1,hs0,hs1⟩
    · exact staffed_both_high_middle hn hxy hp h hhigh0 hhigh1 hs1
  · have hw : ParetoStaffedBanks (swapXVal v) (twoClanAnchors x y) (pureGoods x y) 0 1 F E := by
      simpa [ParetoStaffedBanks,NativePaidPair,swapXVal,value,Equiv.swap_apply_def] using h.swap
    have hwn : Nonnegative (swapXVal v) := fun i g => hn _ _
    have hwp : ∀ i, Favorite (swapXVal v) i (twoClanAnchors x y i) := by
      intro i g
      have hh := hp ((Equiv.swap 0 1) i) g
      have hanchor : twoClanAnchors x y ((Equiv.swap 0 1) i) = twoClanAnchors x y i := by
        fin_cases i <;> simp [twoClanAnchors,Equiv.swap_apply_def]
      simpa only [hanchor,swapXVal] using hh
    apply unpermute_rows_complete_efx (Equiv.swap 0 1)
    apply staffed_both_high_middle hwn hxy hwp hw
    · simpa [swapXVal,value,bankExterior,Finset.union_comm,Equiv.swap_apply_def] using hhigh1
    · simpa [swapXVal,value,bankExterior,Finset.union_comm,Equiv.swap_apply_def] using hhigh0
    · simpa [swapXVal,value,bankExterior,Finset.union_comm,Equiv.swap_apply_def] using hs0

private theorem staffed_both_high_middle_raw
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    {E F : Finset Good}
    (hE : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 0 E)
    (hF : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 1 F)
    (hd : Disjoint E F)
    (hhigh0 : ∀ t ∈ bankExterior x y E F, v 0 x + v 0 t ≤ value v 0 E)
    (hhigh1 : ∀ t ∈ bankExterior x y E F, v 1 x + v 1 t ≤ value v 1 F)
    (hraw : value v 0 F ≤ value v 0 E ∨ value v 1 E ≤ value v 1 F)
    (hnot : ¬ ∀ T : Finset Good, T ⊆ bankExterior x y E F → T.card = 2 →
      v 1 x + value v 1 T ≤ value v 1 F) : HasCompleteEFX v := by
  classical
  let O := bankExterior x y E F
  have hOc : O.card = 3 := staffed_exterior_card hxy hE.1 hF.1 hE.2.1 hF.2.1 hd
  obtain ⟨t,ht,hmin⟩ := Finset.exists_min_image O (v 1) (Finset.card_pos.mp (by omega))
  push_neg at hnot
  obtain ⟨T,hT,hTc,hpay⟩ := hnot
  have hbound := erase_min_majorizes_two hn 1 O hOc t ht hmin T hT (by omega)
  have hmiddle : value v 1 F ≤ v 1 x + value v 1 (O.erase t) := by linarith
  by_cases hown : value v 0 F ≤ value v 0 E
  · exact staffed_high_middle_own hn hxy hp hE hF hd hhigh0 hhigh1 hown t ht hmin hmiddle
  · exact staffed_high_middle_mate hn hxy hp hE hF hd hhigh0 hhigh1
      (lt_of_not_ge hown) (hraw.resolve_left hown) t ht hmin hmiddle

private theorem complete_both_high_pairs_raw
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    {E F : Finset Good}
    (hE : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 0 E)
    (hF : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 1 F)
    (hd : Disjoint E F)
    (hhigh0 : ∀ t ∈ bankExterior x y E F, v 0 x + v 0 t ≤ value v 0 E)
    (hhigh1 : ∀ t ∈ bankExterior x y E F, v 1 x + v 1 t ≤ value v 1 F)
    (hraw : value v 0 F ≤ value v 0 E ∨ value v 1 E ≤ value v 1 F) : HasCompleteEFX v := by
  classical
  by_cases hs0 : ∀ T : Finset Good, T ⊆ bankExterior x y E F → T.card = 2 →
      v 0 x + value v 0 T ≤ value v 0 E
  · by_cases hs1 : ∀ T : Finset Good, T ⊆ bankExterior x y E F → T.card = 2 →
        v 1 x + value v 1 T ≤ value v 1 F
    · exact complete_strong_staffed ⟨hn,hxy,hp,hE,hF,hd,hs0,hs1⟩
    · exact staffed_both_high_middle_raw hn hxy hp hE hF hd hhigh0 hhigh1 hraw hs1
  · have hwn : Nonnegative (swapXVal v) := fun i g => hn _ _
    have hwp : ∀ i, Favorite (swapXVal v) i (twoClanAnchors x y i) := by
      intro i g
      have hh := hp ((Equiv.swap 0 1) i) g
      have hanchor : twoClanAnchors x y ((Equiv.swap 0 1) i) = twoClanAnchors x y i := by
        fin_cases i <;> simp [twoClanAnchors,Equiv.swap_apply_def]
      simpa only [hanchor,swapXVal] using hh
    have hwE : NativePaidPair (swapXVal v) (twoClanAnchors x y) (pureGoods x y) 0 F := by
      simpa [NativePaidPair,swapXVal,value,Equiv.swap_apply_def] using hF
    have hwF : NativePaidPair (swapXVal v) (twoClanAnchors x y) (pureGoods x y) 1 E := by
      simpa [NativePaidPair,swapXVal,value,Equiv.swap_apply_def] using hE
    apply unpermute_rows_complete_efx (Equiv.swap 0 1)
    apply staffed_both_high_middle_raw hwn hxy hwp hwE hwF hd.symm
    · simpa [swapXVal,value,bankExterior,Finset.union_comm,Equiv.swap_apply_def] using hhigh1
    · simpa [swapXVal,value,bankExterior,Finset.union_comm,Equiv.swap_apply_def] using hhigh0
    · simpa [swapXVal,value,or_comm,Equiv.swap_apply_def] using hraw
    · simpa [swapXVal,value,bankExterior,Finset.union_comm,Equiv.swap_apply_def] using hs0

/-- The full both-high endpoint also works for displayed native banks
that are not Pareto maximal. Mutual raw envy is repaired by exchanging
the two whole paid banks, increasing both native budgets. -/
theorem complete_both_high_pairs
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    {E F : Finset Good}
    (hE : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 0 E)
    (hF : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 1 F)
    (hd : Disjoint E F)
    (hhigh0 : ∀ t ∈ bankExterior x y E F, v 0 x + v 0 t ≤ value v 0 E)
    (hhigh1 : ∀ t ∈ bankExterior x y E F, v 1 x + v 1 t ≤ value v 1 F) : HasCompleteEFX v := by
  classical
  by_cases hraw : value v 0 F ≤ value v 0 E ∨ value v 1 E ≤ value v 1 F
  · exact complete_both_high_pairs_raw hn hxy hp hE hF hd hhigh0 hhigh1 hraw
  · have hFE : value v 0 E ≤ value v 0 F := (lt_of_not_ge (fun hh => hraw (Or.inl hh))).le
    have hEF : value v 1 F ≤ value v 1 E := (lt_of_not_ge (fun hh => hraw (Or.inr hh))).le
    have hF0 : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 0 F :=
      ⟨hF.1,hF.2.1,hE.2.2.trans hFE⟩
    have hE1 : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 1 E :=
      ⟨hE.1,hE.2.1,hF.2.2.trans hEF⟩
    refine complete_both_high_pairs_raw hn hxy hp hF0 hE1 hd.symm ?_ ?_ (Or.inl hFE)
    · intro t ht
      exact (hhigh0 t (by simpa [bankExterior,Finset.union_comm] using ht)).trans hFE
    · intro t ht
      exact (hhigh1 t (by simpa [bankExterior,Finset.union_comm] using ht)).trans hEF

end Pro22TwoClans
