import Pro22TwoClans.StaffedStrong

/-!
The steep own-raw single-high entrance of the pinned staffed proof.
The recut is selected by a cheapest actual physical quartet atom.
                                                
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

structure SteepStaffedContext (v : Valuation) (x y : Good)
    (E F : Finset Good) (t u w : Good) : Prop where
  nonnegative : Nonnegative v
  distinct : x ≠ y
  favorite : ∀ i, Favorite v i (twoClanAnchors x y i)
  pareto : ParetoStaffedBanks v (twoClanAnchors x y) (pureGoods x y) 0 1 E F
  high : ∀ a ∈ bankExterior x y E F, v 0 x + v 0 a ≤ value v 0 E
  own : value v 0 F ≤ value v 0 E
  top_mem : t ∈ bankExterior x y E F
  left_mem : u ∈ bankExterior x y E F
  right_mem : w ∈ bankExterior x y E F
  top_left : t ≠ u
  top_right : t ≠ w
  left_right : u ≠ w
  outside_eq : bankExterior x y E F = {t,u,w}
  top : ∀ a ∈ bankExterior x y E F, v 1 a ≤ v 1 t
  low_small : v 1 x + v 1 u + v 1 w < value v 1 F
  steep : value v 1 F + max (v 1 u) (v 1 w) < v 1 x + v 1 t

def steepQuartet (F : Finset Good) (u w : Good) : Finset Good := insert u (insert w F)
def steepNativePair (x t : Good) : Finset Good := {x,t}

theorem SteepStaffedContext.not_left
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w : Good}
    (h : SteepStaffedContext v x y E F t u w) {a : Good}
    (ha : a ∈ bankExterior x y E F) : a ∉ E :=
  fun hh => (Finset.mem_sdiff.mp ha).2 (Finset.mem_union_left F hh)

theorem SteepStaffedContext.not_right
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w : Good}
    (h : SteepStaffedContext v x y E F t u w) {a : Good}
    (ha : a ∈ bankExterior x y E F) : a ∉ F :=
  fun hh => (Finset.mem_sdiff.mp ha).2 (Finset.mem_union_right E hh)

theorem SteepStaffedContext.pair_value
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w : Good}
    (h : SteepStaffedContext v x y E F t u w) (i : Agent) :
    value v i (steepNativePair x t) = v i x + v i t := by
  have htx : t ≠ x := (mem_pureGoods.mp (Finset.mem_sdiff.mp h.top_mem).1).1
  simp [steepNativePair,value,htx.symm]

theorem SteepStaffedContext.quartet_card
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w : Good}
    (h : SteepStaffedContext v x y E F t u w) : (steepQuartet F u w).card = 4 := by
  have hu : u ∉ insert w F := by simp [h.left_right,h.not_right h.left_mem]
  rw [steepQuartet,Finset.card_insert_of_notMem hu,
    Finset.card_insert_of_notMem (h.not_right h.right_mem),h.pareto.2.1.2.1]

theorem SteepStaffedContext.quartet_pure
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w : Good}
    (h : SteepStaffedContext v x y E F t u w) : steepQuartet F u w ⊆ pureGoods x y :=
  Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp h.left_mem).1,
    Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp h.right_mem).1,h.pareto.2.1.1⟩⟩

theorem SteepStaffedContext.quartet_disjoint
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w : Good}
    (h : SteepStaffedContext v x y E F t u w) : Disjoint (steepQuartet F u w) E := by
  apply Finset.disjoint_left.mpr
  intro a ha haE
  rcases Finset.mem_insert.mp ha with he | ha
  · exact h.not_left h.left_mem (he ▸ haE)
  rcases Finset.mem_insert.mp ha with he | ha
  · exact h.not_left h.right_mem (he ▸ haE)
  · exact Finset.disjoint_left.mp h.pareto.2.2.1 haE ha

theorem SteepStaffedContext.quartet_stock
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w : Good}
    (h : SteepStaffedContext v x y E F t u w) :
    Complete (![E,steepQuartet F u w,steepNativePair x t,{y}] : Agent → Finset Good) := by
  apply staffed_wide_split_partition h.distinct h.pareto.2.1.1 h.pareto.1.1
    h.pareto.2.1.2.1 h.pareto.1.2.1 h.pareto.2.2.1.symm
  · simpa [bankExterior,Finset.union_comm] using h.top_mem
  · simpa [bankExterior,Finset.union_comm] using h.left_mem
  · simpa [bankExterior,Finset.union_comm] using h.right_mem
  · exact h.top_left
  · exact h.top_right
  · exact h.left_right
  · simpa [bankExterior,Finset.union_comm] using h.outside_eq

theorem SteepStaffedContext.native_pair_floor
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w : Good}
    (h : SteepStaffedContext v x y E F t u w) (i : Agent) :
    v i x ≤ value v i (steepNativePair x t) := by
  rw [h.pair_value]
  linarith [h.nonnegative i t]

theorem SteepStaffedContext.quartet_pair_caps
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w : Good}
    (h : SteepStaffedContext v x y E F t u w)
    {P : Finset Good} (hP : P ⊆ steepQuartet F u w) (hPc : P.card = 2) :
    value v 0 P ≤ value v 0 E := by
  apply pair_cap_of_bank_and_pad_margins h.nonnegative 0 x (h.favorite 0)
    (value v 0 E) h.own ?_ hP hPc
  intro a ha haF
  rcases Finset.mem_insert.mp ha with he | ha
  · exact he.symm ▸ h.high u h.left_mem
  rcases Finset.mem_insert.mp ha with he | ha
  · exact he.symm ▸ h.high w h.right_mem
  · exact False.elim (haF ha)

theorem SteepStaffedContext.native_pair_buys_quartet
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w : Good}
    (h : SteepStaffedContext v x y E F t u w) :
    Buys v 1 (steepNativePair x t) (steepQuartet F u w) := by
  have hheads := native_pair_double_pad_heads 1 (h.not_right h.left_mem) (h.not_right h.right_mem)
    h.left_right (fun a ha => pareto_staffed_atom_ge_spare h.pareto.swap
      (Finset.mem_sdiff.mp h.left_mem).1 (h.not_right h.left_mem) (h.not_left h.left_mem) ha)
  intro a ha
  have hh := hheads a ha
  rw [h.pair_value]
  exact hh.trans h.steep.le

theorem SteepStaffedContext.y_pair_caps
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w : Good}
    (h : SteepStaffedContext v x y E F t u w) (hno : ¬ HasCompleteEFX v)
    (j : Agent) (hj : j = 2 ∨ j = 3) (P : Finset Good)
    (hP : P ⊆ steepQuartet F u w) (hPc : P.card = 2) : value v j P ≤ v j y :=
  (staffed_opposite_disjoint_pair_cap h.nonnegative h.distinct h.favorite hno
    h.pareto.1 h.pareto.2.1 j hj (hP.trans h.quartet_pure) hPc
    (Or.inl (h.quartet_disjoint.mono_left hP))).le

theorem SteepStaffedContext.y_quartet_heads
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w : Good}
    (h : SteepStaffedContext v x y E F t u w) (hno : ¬ HasCompleteEFX v)
    (j : Agent) (hj : j = 2 ∨ j = 3) : HeadBound v j (steepQuartet F u w) (v j y) := by
  intro g hg
  by_contra! hpay
  have htx : t ≠ x := (mem_pureGoods.mp (Finset.mem_sdiff.mp h.top_mem).1).1
  have hNc : (steepNativePair x t).card ≤ 2 := by simp [steepNativePair,htx.symm]
  apply hno (staffed_quartet_actual_head_spend h.nonnegative x y h.favorite
    E (steepNativePair x t) (steepQuartet F u w) (complete_swap_middle h.quartet_stock)
    (by rw [h.pareto.1.2.1]) hNc h.quartet_card h.pareto.1.2.2 (h.native_pair_floor 1)
    ?_ ?_ (h.y_pair_caps hno) j hj g hg hpay.le)
  · intro a ha b hb
    apply h.quartet_pair_caps ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
    rw [Finset.card_erase_of_mem hb,Finset.card_erase_of_mem ha,h.quartet_card]
  · intro a ha b hb
    exact (value_erase_le v h.nonnegative 1 ((steepQuartet F u w).erase a) b hb).trans
      (h.native_pair_buys_quartet a ha)

theorem staffed_steep_quartet_guard
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w : Good}
    (h : SteepStaffedContext v x y E F t u w)
    (hguard : Buys v 0 E (steepQuartet F u w)) : HasCompleteEFX v := by
  by_contra hno
  let Q := steepQuartet F u w
  let N := steepNativePair x t
  have htx : t ≠ x := (mem_pureGoods.mp (Finset.mem_sdiff.mp h.top_mem).1).1
  have hNc : N.card ≤ 2 := by simp [N,steepNativePair,htx.symm]
  have hFQ : F ⊆ Q := (Finset.subset_insert w F).trans (Finset.subset_insert u _)
  have hQfloor : v 1 x ≤ value v 1 Q := h.pareto.2.1.2.2.trans
    (value_subset_monotone h.nonnegative 1 hFQ)
  exact hno (raw_bank_market h.nonnegative E Q N y h.quartet_stock hguard
    (buys_pair_from_native_floor h.nonnegative 0 x (h.favorite 0) hNc h.pareto.1.2.2)
    (buys_pair_from_native_floor h.nonnegative 0 x (h.favorite 0)
      (by rw [h.pareto.1.2.1]) (h.native_pair_floor 0))
    (buys_pair_from_native_floor h.nonnegative 1 x (h.favorite 1) hNc hQfloor)
    h.native_pair_buys_quartet
    (buys_pair_from_native_floor h.nonnegative 1 x (h.favorite 1) (by rw [h.pareto.1.2.1]) hQfloor)
    (buys_pair_from_native_floor h.nonnegative 1 x (h.favorite 1)
      (by rw [h.pareto.1.2.1]) (h.native_pair_floor 1))
    (small_bundle_head_le_favorite v h.nonnegative 3 y (h.favorite 3) E (by rw [h.pareto.1.2.1]))
    (h.y_quartet_heads hno 3 (Or.inr rfl))
    (small_bundle_head_le_favorite v h.nonnegative 3 y (h.favorite 3) N hNc))

structure SteepCut (v : Valuation) (E F : Finset Good) (u w r : Good) : Prop where
  mem : r ∈ steepQuartet F u w
  minimum : ∀ a ∈ steepQuartet F u w, v 0 r ≤ v 0 a
  debt : value v 0 E < value v 0 ((steepQuartet F u w).erase r)

theorem exists_steep_cut
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w : Good}
    (h : SteepStaffedContext v x y E F t u w) (hno : ¬ HasCompleteEFX v) :
    ∃ r : Good, SteepCut v E F u w r := by
  classical
  obtain ⟨r,hr,hmin⟩ := Finset.exists_min_image (steepQuartet F u w) (v 0)
    (Finset.card_pos.mp (by rw [h.quartet_card]; decide))
  refine ⟨r,hr,hmin,?_⟩
  by_contra! hcap
  apply hno (staffed_steep_quartet_guard h ?_)
  intro a ha
  have hvr := value_erase v 0 r (steepQuartet F u w) hr
  have hva := value_erase v 0 a (steepQuartet F u w) ha
  linarith [hmin a ha]

theorem SteepCut.not_left
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w r : Good}
    (hc : SteepCut v E F u w r) (h : SteepStaffedContext v x y E F t u w) : r ∉ E :=
  fun hh => Finset.disjoint_left.mp h.quartet_disjoint hc.mem hh

theorem SteepCut.stock
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w r : Good}
    (hc : SteepCut v E F u w r) (h : SteepStaffedContext v x y E F t u w) :
    Complete (![insert r E,(steepQuartet F u w).erase r,steepNativePair x t,{y}] : Agent → Finset Good) := by
  have hs : ScalarStock (E ∪ steepQuartet F u w) E (steepQuartet F u w) :=
    ⟨h.quartet_disjoint.symm,rfl⟩
  exact complete_recut_first_two h.quartet_stock hs (hs.transfer hc.mem)

theorem SteepCut.scalar
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w r : Good}
    (hc : SteepCut v E F u w r) (h : SteepStaffedContext v x y E F t u w) :
    ScalarIsEFX v 0 (insert r E) ((steepQuartet F u w).erase r) := by
  have hrE := hc.not_left h
  have hTcard : ((steepQuartet F u w).erase r).card = 3 := by
    rw [Finset.card_erase_of_mem hc.mem,h.quartet_card]
  constructor
  · apply head_insert_pair_le 0 h.pareto.1.2.1 r hrE
      (value v 0 ((steepQuartet F u w).erase r)) hc.debt.le
    intro a ha
    have hru := hc.minimum u (Finset.mem_insert_self _ _)
    have hf : v 0 a ≤ v 0 x := h.favorite 0 a
    linarith [hf,h.high u h.left_mem,hc.debt]
  · intro a ha
    have hpair := h.quartet_pair_caps
      ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
      (show (((steepQuartet F u w).erase r).erase a).card = 2 by
        rw [Finset.card_erase_of_mem ha,hTcard])
    exact hpair.trans (value_subset_monotone h.nonnegative 0 (Finset.subset_insert r E))

/-- A core deletion funds both literal p-plus-exterior pairs at A. -/
theorem SteepCut.core_pairs
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w r : Good}
    (hc : SteepCut v E F u w r) (h : SteepStaffedContext v x y E F t u w)
    (hrF : r ∈ F) : ∃ p : Good, p ≠ r ∧ F = {p,r} ∧
      (steepQuartet F u w).erase r = ({p,u,w} : Finset Good) ∧
      NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 0 ({p,u} : Finset Good) ∧
      NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 0 ({p,w} : Finset Good) := by
  classical
  have hrem : (F.erase r).card = 1 := by rw [Finset.card_erase_of_mem hrF,h.pareto.2.1.2.1]
  obtain ⟨p,hpEq⟩ := Finset.card_eq_one.mp hrem
  have hpR : p ∈ F.erase r := by rw [hpEq]; simp
  have hpF : p ∈ F := Finset.mem_of_mem_erase hpR
  have hpr : p ≠ r := (Finset.mem_erase.mp hpR).1
  have hF : F = {p,r} := by
    have hh := Finset.insert_erase hrF
    rw [hpEq] at hh
    simpa [Finset.pair_comm] using hh.symm
  have hpu : p ≠ u := fun he => h.not_right h.left_mem (he ▸ hpF)
  have hpw : p ≠ w := fun he => h.not_right h.right_mem (he ▸ hpF)
  have hru : r ≠ u := fun he => h.not_right h.left_mem (he ▸ hrF)
  have hrw : r ≠ w := fun he => h.not_right h.right_mem (he ▸ hrF)
  have hT : (steepQuartet F u w).erase r = ({p,u,w} : Finset Good) := by
    rw [steepQuartet,hF]
    ext a
    simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
    aesop
  have hTv : value v 0 ((steepQuartet F u w).erase r) = v 0 p + v 0 u + v 0 w := by
    rw [hT]
    simp [value,hpu,hpw,h.left_right]
    ring
  have hdebt := hc.debt
  rw [hTv] at hdebt
  refine ⟨p,hpr,hF,hT,?_,?_⟩
  · refine ⟨Finset.insert_subset_iff.mpr ⟨h.pareto.2.1.1 hpF,
      Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp h.left_mem).1⟩,
      by simp [Finset.card_insert_of_notMem,hpu],?_⟩
    change v 0 x ≤ value v 0 ({p,u} : Finset Good)
    simp only [value,Finset.sum_pair hpu]
    linarith [h.high w h.right_mem]
  · refine ⟨Finset.insert_subset_iff.mpr ⟨h.pareto.2.1.1 hpF,
      Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp h.right_mem).1⟩,
      by simp [Finset.card_insert_of_notMem,hpw],?_⟩
    change v 0 x ≤ value v 0 ({p,w} : Finset Good)
    simp only [value,Finset.sum_pair hpw]
    linarith [h.high u h.left_mem]

theorem SteepCut.y_left_heads
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w r : Good}
    (hc : SteepCut v E F u w r) (h : SteepStaffedContext v x y E F t u w)
    (hno : ¬ HasCompleteEFX v) (j : Agent) (hj : j = 2 ∨ j = 3) :
    HeadBound v j (insert r E) (v j y) := by
  classical
  by_cases hrO : r ∈ bankExterior x y E F
  · exact (staffed_opposite_padded_bank_caps h.nonnegative h.distinct h.favorite hno
      h.pareto.1 h.pareto.2.1 h.pareto.2.2.1 j hj hrO).1
  have hrF : r ∈ F := by
    rcases Finset.mem_insert.mp hc.mem with he | he
    · exact False.elim (hrO (he.symm ▸ h.left_mem))
    rcases Finset.mem_insert.mp he with he | he
    · exact False.elim (hrO (he.symm ▸ h.right_mem))
    · exact he
  obtain ⟨p,hpr,hF,hT,hPU,hPW⟩ := hc.core_pairs h hrF
  have hpF : p ∈ F := by simp [hF]
  have hpE : p ∉ E := fun hh => Finset.disjoint_left.mp h.pareto.2.2.1 hh hpF
  have hpS : p ∉ insert r E := by simp [hpr,hpE]
  have hrL : r ∈ pureGoods x y := h.pareto.2.1.1 hrF
  have hSL : insert r E ⊆ pureGoods x y := Finset.insert_subset_iff.mpr ⟨hrL,h.pareto.1.1⟩
  have hSc : (insert r E).card = 3 := by
    rw [Finset.card_insert_of_notMem (hc.not_left h),h.pareto.1.2.1]
  intro a ha
  by_contra! hpay
  let P := (insert r E).erase a
  have hPc : P.card = 2 := by rw [Finset.card_erase_of_mem ha,hSc]
  have hjp : twoClanAnchors x y j = y := by rcases hj with rfl | rfl <;> rfl
  have hpaid : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) j P :=
    ⟨(Finset.erase_subset _ _).trans hSL,hPc,by simpa only [hjp] using hpay.le⟩
  have hPcore := staffed_opposite_paid_subset_core h.nonnegative h.distinct h.favorite hno
    h.pareto.1 h.pareto.2.1 h.pareto.2.2.1 j hj hpaid
  have huP : u ∉ P := fun hh => (Finset.mem_sdiff.mp h.left_mem).2 (hPcore hh)
  have hpP : p ∉ P := fun hh => hpS (Finset.mem_of_mem_erase hh)
  have hdis : Disjoint ({p,u} : Finset Good) P := by
    apply Finset.disjoint_left.mpr
    intro b hb hbP
    rcases Finset.mem_insert.mp hb with he | he
    · exact hpP (he ▸ hbP)
    · exact huP ((Finset.mem_singleton.mp he) ▸ hbP)
  exact hno (opposite_paid_pairs h.nonnegative x y h.distinct h.favorite
    (Or.inl rfl) hj hPU hpaid hdis)

theorem SteepCut.y_right_heads
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w r : Good}
    (hc : SteepCut v E F u w r) (h : SteepStaffedContext v x y E F t u w)
    (hno : ¬ HasCompleteEFX v) (j : Agent) (hj : j = 2 ∨ j = 3) :
    HeadBound v j ((steepQuartet F u w).erase r) (v j y) := by
  intro a ha
  apply h.y_pair_caps hno j hj _ ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
  rw [Finset.card_erase_of_mem ha,Finset.card_erase_of_mem hc.mem,h.quartet_card]

/-- Both concrete scalar gates of the cheapest-atom recut, with the
failed-pair-floor selection handled by the literal whole chooser. -/
theorem staffed_steep_scalar_gates
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w r : Good}
    (h : SteepStaffedContext v x y E F t u w) (hc : SteepCut v E F u w r)
    (hguard : Buys v 1 (steepNativePair x t) (insert r E))
    (hfloor : v 1 x ≤ max (value v 1 (insert r E)) (value v 1 ((steepQuartet F u w).erase r))) :
    HasCompleteEFX v := by
  by_contra hno
  have htx : t ≠ x := (mem_pureGoods.mp (Finset.mem_sdiff.mp h.top_mem).1).1
  have hNc : (steepNativePair x t).card ≤ 2 := by simp [steepNativePair,htx.symm]
  have hS0 : v 0 x ≤ value v 0 (insert r E) := h.pareto.1.2.2.trans
    (value_subset_monotone h.nonnegative 0 (Finset.subset_insert r E))
  have hT0 : v 0 x ≤ value v 0 ((steepQuartet F u w).erase r) := h.pareto.1.2.2.trans hc.debt.le
  have hguardT : Buys v 1 (steepNativePair x t) ((steepQuartet F u w).erase r) :=
    buys_of_whole_le h.nonnegative 1 (h.native_pair_buys_quartet r hc.mem)
  exact hno (scalar_pair_market_from_receipt_guards h.nonnegative x y (h.favorite 0) (h.favorite 1)
    (h.favorite 3) (insert r E) ((steepQuartet F u w).erase r) (steepNativePair x t)
    (hc.stock h) hNc hS0 hT0 (hc.scalar h) hfloor hguard hguardT
    (hc.y_left_heads h hno 3 (Or.inr rfl)) (hc.y_right_heads h hno 3 (Or.inr rfl)))

theorem SteepStaffedContext.swapY
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w : Good}
    (h : SteepStaffedContext v x y E F t u w) :
    SteepStaffedContext (swapYVal v) x y E F t u w := by
  refine ⟨fun i g => h.nonnegative _ _,h.distinct,?_,?_,?_,?_,h.top_mem,h.left_mem,h.right_mem,
    h.top_left,h.top_right,h.left_right,h.outside_eq,?_,?_,?_⟩
  · intro i g
    have hh := h.favorite ((Equiv.swap 2 3) i) g
    have hp : twoClanAnchors x y ((Equiv.swap 2 3) i) = twoClanAnchors x y i := by
      fin_cases i <;> simp [twoClanAnchors,Equiv.swap_apply_def]
    simpa only [hp,swapYVal] using hh
  · simpa [ParetoStaffedBanks,NativePaidPair,swapYVal,value,Equiv.swap_apply_def] using h.pareto
  · intro a ha
    simpa [swapYVal,value,Equiv.swap_apply_def] using h.high a ha
  · simpa [swapYVal,value,Equiv.swap_apply_def] using h.own
  · intro a ha
    simpa [swapYVal,Equiv.swap_apply_def] using h.top a ha
  · simpa [swapYVal,value,Equiv.swap_apply_def] using h.low_small
  · simpa [swapYVal,value,Equiv.swap_apply_def] using h.steep

theorem SteepCut.swapY
    {v : Valuation} {E F : Finset Good} {u w r : Good}
    (hc : SteepCut v E F u w r) : SteepCut (swapYVal v) E F u w r := by
  refine ⟨hc.mem,?_,?_⟩
  · intro a ha
    simpa [swapYVal,Equiv.swap_apply_def] using hc.minimum a ha
  · simpa [swapYVal,value,Equiv.swap_apply_def] using hc.debt

end Pro22TwoClans
