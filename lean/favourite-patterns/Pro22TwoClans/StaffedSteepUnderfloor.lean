import Pro22TwoClans.StaffedSteepExterior

/-!
Physical core-deletion underfloor markets in the pinned staffed recut.
                                                
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

theorem steep_core_offer_stock
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w r : Good}
    (h : SteepStaffedContext v x y E F t u w) (hc : SteepCut v E F u w r)
    (hrF : r ∈ F) :
    Complete (![(steepQuartet F u w).erase r,insert t E,({x,r} : Finset Good),{y}] : Agent → Finset Good) := by
  have hrE := hc.not_left h
  have htE := h.not_left h.top_mem
  have hrt : r ≠ t := fun he => h.not_right h.top_mem (he ▸ hrF)
  have hrx : r ≠ x := (mem_pureGoods.mp (h.pareto.2.1.1 hrF)).1
  have htx : t ≠ x := (mem_pureGoods.mp (Finset.mem_sdiff.mp h.top_mem).1).1
  have hxE : x ∉ E := fun hh => (mem_pureGoods.mp (h.pareto.1.1 hh)).1 rfl
  let S := insert r E
  let N := steepNativePair x t
  have hold : ScalarStock (S ∪ N) S N :=
    ⟨complete_row_disjoint (hc.stock h) (by decide : (0 : Agent) ≠ 2),rfl⟩
  have hnew : ScalarStock (S ∪ N) (insert t E) ({x,r} : Finset Good) := by
    constructor
    · apply Finset.disjoint_left.mpr
      intro a ha ha'
      rcases Finset.mem_insert.mp ha with he | ha
      · simp only [Finset.mem_insert,Finset.mem_singleton] at ha'
        aesop
      · rcases Finset.mem_insert.mp ha' with he | he
        · exact hxE (he ▸ ha)
        · exact hrE ((Finset.mem_singleton.mp he) ▸ ha)
    · ext a
      simp only [S,N,steepNativePair,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
      aesop
  exact complete_swap_first (complete_recut_first_third (hc.stock h) hold hnew)

theorem staffed_steep_underfloor_offer
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w r : Good}
    (h : SteepStaffedContext v x y E F t u w) (hc : SteepCut v E F u w r)
    (hrF : r ∈ F) (hunder : value v 1 (insert r E) < v 1 x)
    (hgate : max (v 2 x) (v 2 r) ≤
      max (value v 2 ((steepQuartet F u w).erase r)) (value v 2 (insert t E))) : HasCompleteEFX v := by
  classical
  by_contra hno
  obtain ⟨p,hpr,hF,hT,hPU,hPW⟩ := hc.core_pairs h hrF
  have hpF : p ∈ F := by simp [hF]
  have hpu : p ≠ u := fun he => h.not_right h.left_mem (he ▸ hpF)
  have hpw : p ≠ w := fun he => h.not_right h.right_mem (he ▸ hpF)
  have rank (a : Good) (ha : a ∈ bankExterior x y E F) : v 1 a ≤ v 1 r :=
    pareto_staffed_atom_ge_spare h.pareto.swap (Finset.mem_sdiff.mp ha).1
      (h.not_right ha) (h.not_left ha) hrF
  let T := (steepQuartet F u w).erase r
  let V := insert t E
  let P : Finset Good := {x,r}
  have hrx : r ≠ x := (mem_pureGoods.mp (h.pareto.2.1.1 hrF)).1
  have hPc : P.card = 2 := by simp [P,Finset.card_insert_of_notMem,hrx.symm]
  have pval (i : Agent) : value v i P = v i x + v i r := by simp [P,value,hrx.symm]
  have hT0 : v 0 x ≤ value v 0 T := h.pareto.1.2.2.trans hc.debt.le
  have hV0 : v 0 x ≤ value v 0 V := h.pareto.1.2.2.trans
    (value_subset_monotone h.nonnegative 0 (Finset.subset_insert t E))
  have h0TV : Buys v 0 T V := by
    apply head_insert_pair_le 0 h.pareto.1.2.1 t (h.not_left h.top_mem) (value v 0 T) hc.debt.le
    intro a ha
    linarith [(show v 0 a ≤ v 0 x from h.favorite 0 a),h.high t h.top_mem,hc.debt]
  have hTcard : T.card = 3 := by rw [Finset.card_erase_of_mem hc.mem,h.quartet_card]
  have h0VT : Buys v 0 V T := by
    intro a ha
    have hh := h.quartet_pair_caps ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
      (show (T.erase a).card = 2 by rw [Finset.card_erase_of_mem ha,hTcard])
    exact hh.trans (value_subset_monotone h.nonnegative 0 (Finset.subset_insert t E))
  have h1PT : Buys v 1 P T := by
    change HeadBound v 1 T (value v 1 P)
    rw [pval]
    change HeadBound v 1 ((steepQuartet F u w).erase r) (v 1 x + v 1 r)
    rw [hT]
    exact triple_heads_of_two_atom_caps 1 x p u w (h.favorite 1) hpu hpw h.left_right (v 1 r)
      (rank u h.left_mem) (rank w h.right_mem)
  have h1PV : Buys v 1 P V := by
    apply head_insert_pair_le 1 h.pareto.1.2.1 t (h.not_left h.top_mem) (value v 1 P)
    · have hs := value_insert v 1 r E (hc.not_left h)
      rw [pval]
      linarith [h.nonnegative 1 r]
    · intro a ha
      rw [pval]
      linarith [(show v 1 a ≤ v 1 x from h.favorite 1 a),rank t h.top_mem]
  have hCpair : HeadBound v 2 P (max (value v 2 T) (value v 2 V)) :=
    pair_heads_le_of_atoms 2 x r hrx.symm _
      ((le_max_left _ _).trans hgate) ((le_max_right _ _).trans hgate)
  exact hno (two_offer_pair_market h.nonnegative T V P y (steep_core_offer_stock h hc hrF)
    h0TV h0VT
    (buys_pair_from_native_floor h.nonnegative 0 x (h.favorite 0) (by omega) hT0)
    (buys_pair_from_native_floor h.nonnegative 0 x (h.favorite 0) (by omega) hV0)
    h1PT h1PV hCpair (hc.y_right_heads h hno 3 (Or.inr rfl))
    (staffed_opposite_padded_bank_caps h.nonnegative h.distinct h.favorite hno
      h.pareto.1 h.pareto.2.1 h.pareto.2.2.1 3 (Or.inr rfl) h.top_mem).1
    (small_bundle_head_le_favorite v h.nonnegative 3 y (h.favorite 3) P (by omega)))

set_option maxHeartbeats 900000 in
private theorem steep_underfloor_dominant
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w r : Good}
    (h : SteepStaffedContext v x y E F t u w) (hc : SteepCut v E F u w r)
    (hrF : r ∈ F) (hunder : value v 1 (insert r E) < v 1 x)
    (hdom : ∀ j : Agent, j = 2 ∨ j = 3 →
      max (value v j ((steepQuartet F u w).erase r)) (value v j (insert t E)) <
        max (v j x) (v j r)) : HasCompleteEFX v := by
  classical
  by_contra hno
  obtain ⟨p,hpr,hF,hT,hPU,hPW⟩ := hc.core_pairs h hrF
  have hpF : p ∈ F := by simp [hF]
  have hpx : p ≠ x := (mem_pureGoods.mp (h.pareto.2.1.1 hpF)).1
  have hrx : r ≠ x := (mem_pureGoods.mp (h.pareto.2.1.1 hrF)).1
  have rank (a : Good) (ha : a ∈ bankExterior x y E F) : v 1 a ≤ v 1 r :=
    pareto_staffed_atom_ge_spare h.pareto.swap (Finset.mem_sdiff.mp ha).1
      (h.not_right ha) (h.not_left ha) hrF
  have hVsmall (j : Agent) (hj : j = 2 ∨ j = 3) :
      value v j (insert t E) < max (v j x) (v j r) :=
    (le_max_right _ _).trans_lt (hdom j hj)
  have hPsmall : v 2 p < max (v 2 x) (v 2 r) := by
    have hpT : p ∈ (steepQuartet F u w).erase r := by rw [hT]; simp
    exact (Finset.single_le_sum (fun a _ => h.nonnegative 2 a) hpT).trans_lt
      ((le_max_left _ _).trans_lt (hdom 2 (Or.inl rfl)))
  have finish (s q : Good) (hselect : (s = u ∧ q = w) ∨ (s = w ∧ q = u))
      (horder : v 2 q ≤ v 2 s) : HasCompleteEFX v := by
    have hs : s ∈ bankExterior x y E F := by
      rcases hselect with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact h.left_mem
      · exact h.right_mem
    have hq : q ∈ bankExterior x y E F := by
      rcases hselect with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact h.right_mem
      · exact h.left_mem
    have hst : s ≠ t := by
      rcases hselect with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact h.top_left.symm
      · exact h.top_right.symm
    have hqt : q ≠ t := by
      rcases hselect with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact h.top_right.symm
      · exact h.top_left.symm
    have hsq : s ≠ q := by
      rcases hselect with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact h.left_right
      · exact h.left_right.symm
    have hqsum : v 1 q ≤ v 1 u + v 1 w := by
      rcases hselect with ⟨_,he⟩ | ⟨_,he⟩ <;>
        rw [he] <;> linarith [h.nonnegative 1 u,h.nonnegative 1 w]
    have hO : bankExterior x y E F = {s,q,t} := by
      rw [h.outside_eq]
      rcases hselect with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        ext a <;> simp only [Finset.mem_insert,Finset.mem_singleton] <;> tauto
    have hsx : s ≠ x := (mem_pureGoods.mp (Finset.mem_sdiff.mp hs).1).1
    have hqx : q ≠ x := (mem_pureGoods.mp (Finset.mem_sdiff.mp hq).1).1
    have hps : p ≠ s := fun he => h.not_right hs (he ▸ hpF)
    have hrs : r ≠ s := fun he => h.not_right hs (he ▸ hrF)
    have hrq : r ≠ q := fun he => h.not_right hq (he ▸ hrF)
    let A := insert q (insert t E)
    have hqTE : q ∉ insert t E := by simp [hqt,h.not_left hq]
    have hAval (i : Agent) : value v i A = value v i (insert t E) + v i q := by
      rw [value_insert v i q (insert t E) hqTE]
      ring
    have hA0 : v 0 x ≤ value v 0 A := h.pareto.1.2.2.trans
      (value_subset_monotone h.nonnegative 0 ((Finset.subset_insert t E).trans (Finset.subset_insert q _)))
    have hA1 : value v 1 A < value v 1 F := by
      have hrE := value_insert v 1 r E (hc.not_left h)
      have htE := value_insert v 1 t E (h.not_left h.top_mem)
      rw [hAval,htE]
      linarith [rank t h.top_mem,h.low_small,hqsum]
    have hA3 : value v 3 A ≤ v 3 y := by
      have hv := hVsmall 3 (Or.inr rfl)
      rw [hAval]
      by_cases hxr : v 3 r ≤ v 3 x
      · rw [max_eq_left hxr] at hv
        have hcap := staffed_opposite_foreign_pad_cap h.nonnegative h.distinct h.favorite hno
          h.pareto.1 h.pareto.2.1 h.pareto.2.2.1 3 (Or.inr rfl) hq
        linarith
      · have hrx' : v 3 x ≤ v 3 r := (lt_of_not_ge hxr).le
        rw [max_eq_right hrx'] at hv
        have hRq : ({r,q} : Finset Good) ⊆ pureGoods x y := Finset.insert_subset_iff.mpr
          ⟨h.pareto.2.1.1 hrF,Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hq).1⟩
        have hcap := staffed_opposite_exterior_pair_cap h.nonnegative h.distinct h.favorite hno
          h.pareto.1 h.pareto.2.1 h.pareto.2.2.1 3 (Or.inr rfl) hRq
          (by simp [Finset.card_insert_of_notMem,hrq]) (by simp) hq
        have hpv : value v 3 ({r,q} : Finset Good) = v 3 r + v 3 q := by simp [value,hrq]
        rw [hpv] at hcap
        linarith
    have hD_A : HeadBound v 3 A (v 3 y) := fun a ha =>
      (value_erase_le v h.nonnegative 3 A a ha).trans hA3
    have stockX : Complete (![A,F,({x,s} : Finset Good),{y}] : Agent → Finset Good) := by
      exact complete_swap_first (staffed_wide_split_partition h.distinct h.pareto.1.1 h.pareto.2.1.1
        h.pareto.1.2.1 h.pareto.2.1.2.1 h.pareto.2.2.1 hs hq h.top_mem hsq hst hqt hO)
    by_cases hxr : v 2 r ≤ v 2 x
    · let C : Finset Good := {x,s}
      have hCc : C.card = 2 := by simp [C,Finset.card_insert_of_notMem,hsx.symm]
      have hCval : value v 2 C = v 2 x + v 2 s := by simp [C,value,hsx.symm]
      have hA2 : value v 2 A ≤ value v 2 C := by
        have hv := hVsmall 2 (Or.inl rfl)
        rw [max_eq_left hxr] at hv
        rw [hAval,hCval]
        linarith
      have hC_B : Buys v 2 C F := by
        rw [hF]
        have hpv := hPsmall
        rw [max_eq_left hxr] at hpv
        apply pair_heads_le_of_atoms 2 p r hpr (value v 2 C)
        · rw [hCval]; linarith [h.nonnegative 2 s]
        · rw [hCval]; linarith [h.nonnegative 2 s]
      exact complete_three_buys h.nonnegative A F C y stockX
        (buys_pair_from_native_floor h.nonnegative 0 x (h.favorite 0) (by rw [h.pareto.2.1.2.1]) hA0)
        (buys_pair_from_native_floor h.nonnegative 0 x (h.favorite 0) (by omega) hA0)
        (buys_of_whole_le h.nonnegative 1 hA1.le)
        (buys_pair_from_native_floor h.nonnegative 1 x (h.favorite 1) (by omega) h.pareto.2.1.2.2)
        (buys_of_whole_le h.nonnegative 2 hA2) hC_B hD_A
        (small_bundle_head_le_favorite v h.nonnegative 3 y (h.favorite 3) F (by rw [h.pareto.2.1.2.1]))
        (small_bundle_head_le_favorite v h.nonnegative 3 y (h.favorite 3) C (by omega))
    · have hxr' : v 2 x ≤ v 2 r := (lt_of_not_ge hxr).le
      let B : Finset Good := {x,p}
      let C : Finset Good := {r,s}
      have hBc : B.card = 2 := by simp [B,Finset.card_insert_of_notMem,hpx.symm]
      have hCc : C.card = 2 := by simp [C,Finset.card_insert_of_notMem,hrs]
      have bval (i : Agent) : value v i B = v i x + v i p := by simp [B,value,hpx.symm]
      have hCval : value v 2 C = v 2 r + v 2 s := by simp [C,value,hrs]
      have hA2 : value v 2 A ≤ value v 2 C := by
        have hv := hVsmall 2 (Or.inl rfl)
        rw [max_eq_right hxr'] at hv
        rw [hAval,hCval]
        linarith
      have hFB : value v 1 F ≤ value v 1 B := by
        rw [hF,bval]
        simp only [value,Finset.sum_pair hpr]
        linarith [(show v 1 r ≤ v 1 x from h.favorite 1 r)]
      have hBfloor : v 1 x ≤ value v 1 B := by rw [bval]; linarith [h.nonnegative 1 p]
      have hC_B : Buys v 2 C B := by
        have hpv := hPsmall
        rw [max_eq_right hxr'] at hpv
        apply pair_heads_le_of_atoms 2 x p hpx.symm (value v 2 C)
        · rw [hCval]; linarith [h.nonnegative 2 s]
        · rw [hCval]; linarith [h.nonnegative 2 s]
      have hold : ScalarStock (F ∪ ({x,s} : Finset Good)) F {x,s} :=
        ⟨complete_row_disjoint stockX (by decide : (1 : Agent) ≠ 2),rfl⟩
      have hnew : ScalarStock (F ∪ ({x,s} : Finset Good)) B C := by
        constructor
        · apply Finset.disjoint_left.mpr
          intro a ha ha'
          simp only [B,C,Finset.mem_insert,Finset.mem_singleton] at ha ha'
          rcases ha with hax | hap <;> rcases ha' with har | has
          · exact hrx (har.symm.trans hax)
          · exact hsx (has.symm.trans hax)
          · exact hpr (hap.symm.trans har)
          · exact hps (hap.symm.trans has)
        · ext a
          simp only [B,C,hF,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
          tauto
      have stock := complete_recut_middle stockX hold hnew
      exact complete_three_buys h.nonnegative A B C y stock
        (buys_pair_from_native_floor h.nonnegative 0 x (h.favorite 0) (by omega) hA0)
        (buys_pair_from_native_floor h.nonnegative 0 x (h.favorite 0) (by omega) hA0)
        (buys_of_whole_le h.nonnegative 1 (hA1.le.trans hFB))
        (buys_pair_from_native_floor h.nonnegative 1 x (h.favorite 1) (by omega) hBfloor)
        (buys_of_whole_le h.nonnegative 2 hA2) hC_B hD_A
        (small_bundle_head_le_favorite v h.nonnegative 3 y (h.favorite 3) B (by omega))
        (small_bundle_head_le_favorite v h.nonnegative 3 y (h.favorite 3) C (by omega))
  by_cases hwu : v 2 w ≤ v 2 u
  · exact hno (finish u w (Or.inl ⟨rfl,rfl⟩) hwu)
  · exact hno (finish w u (Or.inr ⟨rfl,rfl⟩) (lt_of_not_ge hwu).le)

/-- The core-deletion underfloor terminal. The proof only needs the
left pure recut below x; it covers the hand proof's both-underfloor case. -/
theorem staffed_steep_core_underfloor
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w r : Good}
    (h : SteepStaffedContext v x y E F t u w) (hc : SteepCut v E F u w r)
    (hrF : r ∈ F) (hunder : value v 1 (insert r E) < v 1 x) : HasCompleteEFX v := by
  classical
  by_cases h2 : max (v 2 x) (v 2 r) ≤
      max (value v 2 ((steepQuartet F u w).erase r)) (value v 2 (insert t E))
  · exact staffed_steep_underfloor_offer h hc hrF hunder h2
  by_cases h3 : max (v 3 x) (v 3 r) ≤
      max (value v 3 ((steepQuartet F u w).erase r)) (value v 3 (insert t E))
  · apply unpermute_rows_complete_efx (Equiv.swap 2 3)
    exact staffed_steep_underfloor_offer h.swapY hc.swapY hrF
      (by simpa [swapYVal,value,Equiv.swap_apply_def] using hunder) (by simpa [swapYVal,value,Equiv.swap_apply_def] using h3)
  · apply steep_underfloor_dominant h hc hrF hunder
    intro j hj
    rcases hj with rfl | rfl
    · exact lt_of_not_ge h2
    · exact lt_of_not_ge h3

theorem steep_core_mixed_stock
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w r : Good}
    (h : SteepStaffedContext v x y E F t u w) (hc : SteepCut v E F u w r) :
    Complete (![(steepQuartet F u w).erase r,E,({x,t,r} : Finset Good),{y}] : Agent → Finset Good) := by
  have moved := complete_swap_first (complete_swap_middle
    (complete_move_first_atom (complete_swap_middle (hc.stock h)) (Finset.mem_insert_self r E)))
  have hpair : insert r (steepNativePair x t) = ({x,t,r} : Finset Good) := by
    ext g
    simp only [steepNativePair,Finset.mem_insert,Finset.mem_singleton]
    tauto
  simpa only [Finset.erase_insert (hc.not_left h),hpair] using moved

end Pro22TwoClans
