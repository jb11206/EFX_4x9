import Pro22TwoClans.SoleInternalSetup
import Pro22TwoClans.CommonPaidEdge

/-!
Actual packet markets for the sole-internally-matched branch of the pinned
two-clan proof. UNCHECKED pending the pinned Lean 4.36.0 replay.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

namespace SoleInternal

/-- Two natively funded banks may use their actual receipts to pay one
another's heads. Only the other two rows need native head caps. -/
theorem complete_banks_with_receipt_guards
    {v : Valuation} {p : Agent → Good} (hn : Nonnegative v)
    (hp : ∀ i, Favorite v i (p i)) {a b c d : Agent}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (T U : Finset Good) (hwidth : 5 ≤ T.card + U.card) (hTU : Disjoint T U)
    (ha : v a (p a) ≤ value v a T) (hb : v b (p b) ≤ value v b U)
    (hpc : p c ∉ T ∪ U) (hpd : p d ∉ T ∪ U) (hpdiff : p c ≠ p d)
    (hAU : HeadBound v a U (value v a T))
    (hBT : HeadBound v b T (value v b U))
    (hTcap : ∀ i, i ≠ a → i ≠ b → HeadBound v i T (v i (p i)))
    (hUcap : ∀ i, i ≠ a → i ≠ b → HeadBound v i U (v i (p i))) :
    HasCompleteEFX v := by
  obtain ⟨X,hX⟩ := assemble_two_banks p hab hac had hbc hbd hcd T U hwidth hTU
    hpc hpd hpdiff
  have floor (i : Agent) : v i (p i) ≤ value v i (X i) := by
    by_cases hia : i = a
    · subst i
      simpa only [hX.left] using ha
    by_cases hib : i = b
    · subst i
      simpa only [hX.right] using hb
    simpa [value] using value_subset_monotone hn i
      (Finset.singleton_subset_iff.mpr (hX.rest i hia hib).2)
  have hTH (i : Agent) : HeadBound v i T (value v i (X i)) := by
    by_cases hia : i = a
    · subst i
      rw [hX.left]
      exact fun g hg => value_erase_le v hn a T g hg
    by_cases hib : i = b
    · subst i
      rw [hX.right]
      exact hBT
    exact fun g hg => (hTcap i hia hib g hg).trans (floor i)
  have hUH (i : Agent) : HeadBound v i U (value v i (X i)) := by
    by_cases hia : i = a
    · subst i
      rw [hX.left]
      exact hAU
    by_cases hib : i = b
    · subst i
      rw [hX.right]
      exact fun g hg => value_erase_le v hn b U g hg
    exact fun g hg => (hUcap i hia hib g hg).trans (floor i)
  refine ⟨X,hX.complete,?_⟩
  intro i j g hg
  by_cases hja : j = a
  · subst j
    rw [hX.left] at hg ⊢
    exact hTH i g hg
  by_cases hjb : j = b
  · subst j
    rw [hX.right] at hg ⊢
    exact hUH i g hg
  exact (small_bundle_head_le_favorite v hn i (p i) (hp i) (X j)
    (hX.rest j hja hjb).1 g hg).trans (floor i)

private theorem residual_triple_exit_at
    {v : Valuation} {x y : Good} {E F : Finset Good} (h : Context v x y E F)
    {j k : Agent} (h0j : (0 : Agent) ≠ j) (h0k : (0 : Agent) ≠ k)
    (hj1 : j ≠ 1) (hjk : j ≠ k) (h1k : (1 : Agent) ≠ k)
    (hpk : twoClanAnchors x y k = y)
    {T : Finset Good} (hT : T ⊆ residual x y E) (hcT : T.card = 3)
    (hpay : v j (twoClanAnchors x y j) ≤ value v j T) : HasCompleteEFX v := by
  have hTp := hT.trans h.residual_pure
  have hEp : E ∪ T ⊆ pureGoods x y := Finset.union_subset h.paidE.1 hTp
  have hpc := native_not_in_pure (1 : Agent) hEp
  have hpd := native_not_in_pure k hEp
  have hpdiff : twoClanAnchors x y 1 ≠ twoClanAnchors x y k := by
    rw [hpk]
    exact h.distinct
  apply complete_banks_with_receipt_guards h.nonnegative h.favorite h0j
    (by decide : (0 : Agent) ≠ 1) h0k hj1 hjk h1k E T
    (by rw [h.paidE.2.1,hcT])
    (h.residual_disjoint.mono_right hT) h.paidE.2.2 hpay hpc hpd hpdiff
  · exact (residual_heads h hT hcT.le).1
  · exact fun g hg =>
      (small_bundle_head_le_favorite v h.nonnegative j _ (h.favorite j) E h.paidE.2.1.le g hg).trans hpay
  · intro i hi hj
    exact small_bundle_head_le_favorite v h.nonnegative i _ (h.favorite i) E h.paidE.2.1.le
  · intro i hi hj
    exact (residual_heads h hT hcT.le).2 i hi

/-- A native-paid opposite-clan triple outside E is already a complete
physical allocation, so both opposite rows cap every such triple. -/
theorem residual_triple_cap_Y
    {v : Valuation} {x y : Good} {E F : Finset Good} (h : Context v x y E F)
    (j : Agent) (hj : j = 2 ∨ j = 3) {T : Finset Good}
    (hT : T ⊆ residual x y E) (hcT : T.card = 3) : value v j T < v j y := by
  by_contra! hpay
  apply h.noComplete
  rcases hj with rfl | rfl
  · exact residual_triple_exit_at h (k := 3) (by decide) (by decide)
      (by decide) (by decide) (by decide) rfl hT hcT hpay
  · exact residual_triple_exit_at h (k := 2) (by decide) (by decide)
      (by decide) (by decide) (by decide) rfl hT hcT hpay

theorem residual_three_caps_Y
    {v : Valuation} {x y : Good} {E F : Finset Good} (h : Context v x y E F)
    (j : Agent) (hj : j = 2 ∨ j = 3) {T : Finset Good}
    (hT : T ⊆ residual x y E) (hcT : T.card ≤ 3) : value v j T ≤ v j y := by
  obtain ⟨U,hTU,hUR,hUc⟩ := Finset.exists_subsuperset_card_eq hT hcT
    (show 3 ≤ (residual x y E).card by rw [h.residual_card]; decide)
  exact (value_subset_monotone h.nonnegative j hTU).trans
    (residual_triple_cap_Y h j hj hUR hUc).le

theorem residual_four_heads_Y
    {v : Valuation} {x y : Good} {E F : Finset Good} (h : Context v x y E F)
    (j : Agent) (hj : j = 2 ∨ j = 3) {T : Finset Good}
    (hT : T ⊆ residual x y E) (hcT : T.card ≤ 4) : HeadBound v j T (v j y) := by
  intro g hg
  apply residual_three_caps_Y h j hj ((Finset.erase_subset _ _).trans hT)
  rw [Finset.card_erase_of_mem hg]
  omega

theorem pair_triple_pad_stock
    {x y r s : Good} (hxy : x ≠ y) {E T : Finset Good}
    (hE : E ⊆ pureGoods x y) (hT : T ⊆ pureGoods x y)
    (hcE : E.card = 2) (hcT : T.card = 3) (hd : Disjoint E T)
    (hr : r ∈ pureGoods x y) (hs : s ∈ pureGoods x y) (hrs : r ≠ s)
    (hrE : r ∉ E) (hrT : r ∉ T) (hsE : s ∉ E) (hsT : s ∉ T) :
    Complete (![E,T,{x,r},{y,s}] : Agent → Finset Good) := by
  have hxE : x ∉ E := fun hh => (mem_pureGoods.mp (hE hh)).1 rfl
  have hyE : y ∉ E := fun hh => (mem_pureGoods.mp (hE hh)).2 rfl
  have hxT : x ∉ T := fun hh => (mem_pureGoods.mp (hT hh)).1 rfl
  have hyT : y ∉ T := fun hh => (mem_pureGoods.mp (hT hh)).2 rfl
  have hrx := (mem_pureGoods.mp hr).1
  have hry := (mem_pureGoods.mp hr).2
  have hsx := (mem_pureGoods.mp hs).1
  have hsy := (mem_pureGoods.mp hs).2
  have hEX : Disjoint E ({x,r} : Finset Good) := by simp [hxE,hrE]
  have hEY : Disjoint E ({y,s} : Finset Good) := by simp [hyE,hsE]
  have hTX : Disjoint T ({x,r} : Finset Good) := by simp [hxT,hrT]
  have hTY : Disjoint T ({y,s} : Finset Good) := by simp [hyT,hsT]
  have hXY : Disjoint ({x,r} : Finset Good) {y,s} := by
    simp [hxy.symm,hry.symm,hrs.symm,hsx]
  apply complete_of_disjoint_card
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | contradiction
      | exact hd
      | exact hd.symm
      | exact hEX
      | exact hEX.symm
      | exact hEY
      | exact hEY.symm
      | exact hTX
      | exact hTX.symm
      | exact hTY
      | exact hTY.symm
      | exact hXY
      | exact hXY.symm
  · rw [Fin.sum_univ_four]
    change E.card + T.card + ({x,r} : Finset Good).card + ({y,s} : Finset Good).card = 9
    simp [hcE,hcT,Finset.card_insert_of_notMem,hrx.symm,hsy.symm]

theorem complete_native_layout
    {v : Valuation} {x y : Good} {E F : Finset Good} (h : Context v x y E F)
    {P : Agent → Finset Good} (hc : Complete P)
    (hfloors : ∀ i, v i (twoClanAnchors x y i) ≤ value v i (P i))
    (hheads : ∀ i j, i ≠ j → (P j).card > 2 →
      HeadBound v i (P j) (value v i (P i))) : HasCompleteEFX v := by
  refine ⟨P,hc,?_⟩
  intro i j g hg
  by_cases hij : i = j
  · subst j
    exact value_erase_le v h.nonnegative i (P i) g hg
  by_cases hcard : (P j).card ≤ 2
  · exact (small_bundle_head_le_favorite v h.nonnegative i _ (h.favorite i)
      (P j) hcard g hg).trans (hfloors i)
  · exact hheads i j hij (by omega) g hg

theorem head_subset_bound
    {v : Valuation} (hn : Nonnegative v) {i : Agent} {S T : Finset Good} {b : ℝ}
    (h : HeadBound v i S b) (hT : T ⊆ S) : HeadBound v i T b := by
  intro g hg
  have hs : T.erase g ⊆ S.erase g := by
    intro a ha
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ha).1,hT (Finset.mem_of_mem_erase ha)⟩
  exact (value_subset_monotone hn i hs).trans (h g (hT hg))

theorem proper_subset_head_bound
    {v : Valuation} (hn : Nonnegative v) {i : Agent} {S T : Finset Good} {b : ℝ}
    (h : HeadBound v i S b) (hT : T ⊆ S) (hc : T.card < S.card) : value v i T ≤ b := by
  have hrem : (S \ T).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_sdiff_of_subset hT]
    omega
  obtain ⟨g,hg⟩ := hrem
  have hgS := (Finset.mem_sdiff.mp hg).1
  have hgT := (Finset.mem_sdiff.mp hg).2
  have hs : T ⊆ S.erase g := by
    intro a ha
    exact Finset.mem_erase.mpr ⟨fun he => hgT (he ▸ ha),hT ha⟩
  exact (value_subset_monotone hn i hs).trans (h g hgS)

theorem insert_heads_of_low_pad
    {v : Valuation} (i : Agent) {S : Finset Good} {t : Good} (ht : t ∉ S)
    (hprice : ∀ a ∈ S, v i t ≤ v i a) : HeadBound v i (insert t S) (value v i S) := by
  intro g hg
  by_cases he : g = t
  · subst g
    simp [ht]
  · have hgS := (Finset.mem_insert.mp hg).resolve_left he
    have hstock : (insert t S).erase g = insert t (S.erase g) := by
      ext a
      simp only [Finset.mem_erase,Finset.mem_insert]
      aesop
    rw [hstock,value_insert v i t (S.erase g) (fun hh => ht (Finset.mem_of_mem_erase hh))]
    have hsval := value_erase v i g S hgS
    linarith [hprice g hgS]

structure BestHead (v : Valuation) (i : Agent) (S : Finset Good) (r : Good) : Prop where
  omitted : r ∈ S
  minimum : ∀ a ∈ S, v i r ≤ v i a

theorem exists_best_head (v : Valuation) (i : Agent) (S : Finset Good)
    (hn : S.Nonempty) : ∃ r, BestHead v i S r := by
  obtain ⟨r,hr,hmin⟩ := Finset.exists_min_image S (v i) hn
  exact ⟨r,hr,hmin⟩

theorem BestHead.bound
    {v : Valuation} {i : Agent} {S : Finset Good} {r : Good}
    (h : BestHead v i S r) : HeadBound v i S (value v i (S.erase r)) := by
  intro g hg
  have hgval := value_erase v i g S hg
  have hrval := value_erase v i r S h.omitted
  linarith [h.minimum g hg]

theorem BestHead.omitted_le
    {v : Valuation} (hn : Nonnegative v) {i : Agent} {S : Finset Good} {r : Good}
    (h : BestHead v i S r) (hc : 2 ≤ S.card) : v i r ≤ value v i (S.erase r) := by
  have hh : 0 < (S.erase r).card := by rw [Finset.card_erase_of_mem h.omitted]; omega
  obtain ⟨g,hg⟩ := Finset.card_pos.mp hh
  have hgv : v i g ≤ value v i (S.erase r) := by
    simpa [value] using value_subset_monotone hn i (Finset.singleton_subset_iff.mpr hg)
  exact (h.minimum g (Finset.mem_of_mem_erase hg)).trans hgv

theorem shifted_pair_exit_C
    {v : Valuation} {x y : Good} {E F : Finset Good} (h : Context v x y E F)
    {T : Finset Good} (hT : T ⊆ residual x y E) (hcT : T.card = 3)
    (hpayT : v 1 x ≤ value v 1 T)
    {r s : Good} (hr : r ∈ residual x y E) (hs : s ∈ residual x y E)
    (hrs : r ≠ s) (hrT : r ∉ T) (hsT : s ∉ T)
    (hpay : v 2 y ≤ v 2 x + v 2 r) : HasCompleteEFX v := by
  have hrx := (mem_pureGoods.mp (h.residual_pure hr)).1
  have hsy := (mem_pureGoods.mp (h.residual_pure hs)).2
  have hstock := pair_triple_pad_stock h.distinct h.paidE.1
    (hT.trans h.residual_pure) h.paidE.2.1 hcT (h.residual_disjoint.mono_right hT)
    (h.residual_pure hr) (h.residual_pure hs) hrs
    (Finset.mem_sdiff.mp hr).2 hrT (Finset.mem_sdiff.mp hs).2 hsT
  let P : Agent → Finset Good := ![E,T,{x,r},{y,s}]
  have floors (i : Agent) : v i (twoClanAnchors x y i) ≤ value v i (P i) := by
    fin_cases i
    · exact h.paidE.2.2
    · exact hpayT
    · simpa [P,value,hrx.symm] using hpay
    · change v 3 y ≤ value v 3 ({y,s} : Finset Good)
      simp only [value,Finset.sum_pair hsy.symm]
      linarith [h.nonnegative 3 s]
  apply complete_native_layout h hstock floors
  intro i j hij hlarge
  have hj : j = 1 := by
    fin_cases j
    · change 2 < E.card at hlarge
      rw [h.paidE.2.1] at hlarge
      omega
    · rfl
    · have hh : ({x,r} : Finset Good).card ≤ 2 := Finset.card_le_two
      change 2 < ({x,r} : Finset Good).card at hlarge
      omega
    · have hh : ({y,s} : Finset Good).card ≤ 2 := Finset.card_le_two
      change 2 < ({y,s} : Finset Good).card at hlarge
      omega
  subst j
  by_cases hi : i = 0
  · subst i
    exact (residual_heads h hT hcT.le).1
  · exact fun g hg => ((residual_heads h hT hcT.le).2 i hi g hg).trans (floors i)

theorem shifted_pad_cap_Y
    {v : Valuation} {x y : Good} {E F : Finset Good} (h : Context v x y E F)
    {T : Finset Good} (hT : T ⊆ residual x y E) (hcT : T.card = 3)
    (hpayT : v 1 x ≤ value v 1 T)
    {r s : Good} (hr : r ∈ residual x y E) (hs : s ∈ residual x y E)
    (hrs : r ≠ s) (hrT : r ∉ T) (hsT : s ∉ T)
    (i : Agent) (hi : i = 2 ∨ i = 3) : v i x + v i r < v i y := by
  by_contra! hpay
  apply h.noComplete
  rcases hi with rfl | rfl
  · exact shifted_pair_exit_C h hT hcT hpayT hr hs hrs hrT hsT hpay
  · apply unpermute_rows_complete_efx (Equiv.swap 2 3)
    apply shifted_pair_exit_C h.swapY hT hcT (by simpa [value,Equiv.swap_apply_def] using hpayT)
      hr hs hrs hrT hsT
    simpa using hpay

theorem residual_triple_stock
    {v : Valuation} {x y : Good} {E F : Finset Good} (h : Context v x y E F)
    {T : Finset Good} (hT : T ⊆ residual x y E) (hcT : T.card = 3)
    {r s : Good} (hr : r ∈ residual x y E) (hs : s ∈ residual x y E)
    (hrs : r ≠ s) (hrT : r ∉ T) (hsT : s ∉ T) :
    ScalarStock (residual x y E) T {r,s} := by
  have hTp : Disjoint T ({r,s} : Finset Good) := by simp [hrT,hsT]
  refine ⟨hTp,?_⟩
  apply Finset.eq_of_subset_of_card_le
    (Finset.union_subset hT (Finset.insert_subset_iff.mpr
      ⟨hr,Finset.singleton_subset_iff.mpr hs⟩))
  rw [Finset.card_union_of_disjoint hTp,h.residual_card,hcT]
  simp [Finset.card_insert_of_notMem,hrs]

theorem triple_anchor_stock
    {v : Valuation} {x y : Good} {E F : Finset Good} (h : Context v x y E F)
    {T : Finset Good} (hT : T ⊆ residual x y E) (hcT : T.card = 3)
    {r s : Good} (hr : r ∈ residual x y E) (hs : s ∈ residual x y E)
    (hrs : r ≠ s) (hrT : r ∉ T) (hsT : s ∉ T) :
    Complete (![E,T,insert x ({r,s} : Finset Good),{y}] : Agent → Finset Good) := by
  have hsplit := residual_triple_stock h hT hcT hr hs hrs hrT hsT
  have hold : ScalarStock (pureGoods x y) E (residual x y E) := by
    refine ⟨h.residual_disjoint,?_⟩
    exact Finset.union_sdiff_of_subset h.paidE.1
  have hc := complete_cycle_three (pure_partition_complete h.distinct hold)
  have hxR : x ∉ residual x y E :=
    fun hh => (mem_pureGoods.mp (h.residual_pure hh)).1 rfl
  have hxT : x ∉ T := fun hh => hxR (hT hh)
  have hnew : ScalarStock (residual x y E ∪ ({x} : Finset Good)) T
      (insert x ({r,s} : Finset Good)) := by
    constructor
    · apply Finset.disjoint_left.mpr
      intro g hg hg'
      rcases Finset.mem_insert.mp hg' with he | he
      · exact hxT (he ▸ hg)
      · exact Finset.disjoint_left.mp hsplit.disjoint hg he
    · rw [← hsplit.union_eq]
      ext g
      simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
      tauto
  have hmid : ScalarStock (residual x y E ∪ ({x} : Finset Good))
      (residual x y E) {x} := ⟨by simpa using hxR,rfl⟩
  exact complete_recut_middle hc hmid hnew

theorem padded_E_stock
    {v : Valuation} {x y : Good} {E F : Finset Good} (h : Context v x y E F)
    {T : Finset Good} (hT : T ⊆ residual x y E) (hcT : T.card = 3)
    {r s : Good} (hr : r ∈ residual x y E) (hs : s ∈ residual x y E)
    (hrs : r ≠ s) (hrT : r ∉ T) (hsT : s ∉ T) :
    Complete (![insert r E,T,{x,s},{y}] : Agent → Finset Good) := by
  have hc := triple_anchor_stock h hT hcT hr hs hrs hrT hsT
  have hrx := (mem_pureGoods.mp (h.residual_pure hr)).1
  have hstep := complete_swap_first (complete_move_middle_atom
    (complete_swap_first hc) (Finset.mem_insert_of_mem (Finset.mem_insert_self r {s})))
  have hrest : (insert x ({r,s} : Finset Good)).erase r = {x,s} := by
    ext g
    simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
    aesop
  simpa only [hrest] using hstep

/-- Any native-paid physical two-head of a pure triple is spent immediately.
The funded head excludes every native-paid pair disjoint from it, including
at its own noncutter row.  This pays every head of the other pure triple. -/
theorem spend_three_head_C
    {v : Valuation} {x y : Good} {E F : Finset Good} (h : Context v x y E F)
    {P T N : Finset Good}
    (hP : P ⊆ pureGoods x y) (hcP : P.card = 3)
    (hT : T ⊆ pureGoods x y) (hcT : T.card = 3)
    (hN : N.card ≤ 2) (hNfloor : v 0 x ≤ value v 0 N)
    (hTfloor : v 1 x ≤ value v 1 T)
    (hstock : Complete (![P,T,N,{y}] : Agent → Finset Good))
    {a : Good} (ha : a ∈ P) (hdebt : v 2 y < value v 2 (P.erase a)) :
    HasCompleteEFX v := by
  have hPc : (P.erase a).card = 2 := by rw [Finset.card_erase_of_mem ha,hcP]
  have hpaid : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 2 (P.erase a) :=
    ⟨(Finset.erase_subset _ _).trans hP,hPc,hdebt.le⟩
  have hdPT : Disjoint P T := complete_row_disjoint hstock (by decide : (0 : Agent) ≠ 1)
  have hheads (i : Agent) : HeadBound v i T (v i (twoClanAnchors x y i)) := by
    intro g hg
    have hTc : (T.erase g).card = 2 := by rw [Finset.card_erase_of_mem hg,hcT]
    have hdis : Disjoint (P.erase a) (T.erase g) :=
      (hdPT.mono_left (Finset.erase_subset _ _)).mono_right (Finset.erase_subset _ _)
    exact (noncutter_paid_pair_disjoint_caps h (by decide : (2 : Agent) ≠ 0)
      hpaid ((Finset.erase_subset _ _).trans hT) hTc hdis i).le
  have hswap : Complete (![N,T,P,{y}] : Agent → Finset Good) := by
    have hh := complete_cycle_three (complete_cycle_three hstock)
    exact complete_swap_middle hh
  have hnew := complete_move_last_atom hswap ha
  let X : Agent → Finset Good := ![N,T,P.erase a,insert a {y}]
  have floors (i : Agent) : v i (twoClanAnchors x y i) ≤ value v i (X i) := by
    fin_cases i
    · exact hNfloor
    · exact hTfloor
    · exact hdebt.le
    · have hy : y ∈ insert a ({y} : Finset Good) := by simp
      simpa [X,value] using value_subset_monotone h.nonnegative 3
        (Finset.singleton_subset_iff.mpr hy)
  apply complete_native_layout h hnew floors
  intro i j hij hlarge
  have hj : j = 1 := by
    fin_cases j
    · change 2 < N.card at hlarge
      omega
    · rfl
    · change 2 < (P.erase a).card at hlarge
      omega
    · have hh : (insert a ({y} : Finset Good)).card ≤ 2 := Finset.card_le_two
      change 2 < (insert a ({y} : Finset Good)).card at hlarge
      omega
  subst j
  exact fun g hg => (hheads i g hg).trans (floors i)

theorem no_three_head_debt_Y
    {v : Valuation} {x y : Good} {E F : Finset Good} (h : Context v x y E F)
    {P T N : Finset Good}
    (hP : P ⊆ pureGoods x y) (hcP : P.card = 3)
    (hT : T ⊆ pureGoods x y) (hcT : T.card = 3)
    (hN : N.card ≤ 2) (hNfloor : v 0 x ≤ value v 0 N)
    (hTfloor : v 1 x ≤ value v 1 T)
    (hstock : Complete (![P,T,N,{y}] : Agent → Finset Good))
    (i : Agent) (hi : i = 2 ∨ i = 3) : HeadBound v i P (v i y) := by
  intro a ha
  by_contra! hdebt
  apply h.noComplete
  rcases hi with rfl | rfl
  · exact spend_three_head_C h hP hcP hT hcT hN hNfloor hTfloor hstock ha hdebt
  · apply unpermute_rows_complete_efx (Equiv.swap 2 3)
    apply spend_three_head_C h.swapY hP hcP hT hcT hN
      (by simpa [value,Equiv.swap_apply_def] using hNfloor) (by simpa [value,Equiv.swap_apply_def] using hTfloor) hstock ha
    simpa [value] using hdebt

theorem pair_head_bound
    {v : Valuation} (i : Agent) {a b : Good} (hab : a ≠ b) {q : ℝ}
    (ha : v i a ≤ q) (hb : v i b ≤ q) : HeadBound v i ({a,b} : Finset Good) q := by
  intro g hg
  rcases Finset.mem_insert.mp hg with he | he
  · subst g
    simpa [hab,value] using hb
  · have he' : g = b := Finset.mem_singleton.mp he
    subst g
    simpa [hab,hab.symm,value] using ha

theorem complete_literal_market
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



end SoleInternal

end Pro22TwoClans
