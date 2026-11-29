import Pro22TwoClans.OneDefectOmissionMarket

/-!
The capped Y mate's original-price three-versus-two market, including the
aligned physical mark and the bare-X actual-head spend. UNCHECKED.
-/

set_option maxHeartbeats 6000000
set_option maxRecDepth 5000

namespace Pro22TwoClans
open EFXThirdMethod.Foundation EFXFourThird

namespace OneDefect

structure OwnDMarket (v : Valuation) (x y : Good)
    (G K : Finset Good) (b : Good) : Prop where
  stock : TripleStock x y G K b
  paid_first : v 3 y < value v 3 G
  paid_second : v 3 y < value v 3 K
  side : ∀ i, i ≠ 3 →
    value v i G < v i y ∧ value v i K < v i y ∧ v i b ≤ v i y

theorem OwnDMarket.swapX
    {v : Valuation} {x y b : Good} {G K : Finset Good}
    (m : OwnDMarket v x y G K b) :
    OwnDMarket (fun i g => v ((Equiv.swap 0 1 : Equiv.Perm Agent) i) g) x y G K b := by
  refine ⟨m.stock,?_,?_,?_⟩
  · simpa [value,Equiv.swap_apply_def] using m.paid_first
  · simpa [value,Equiv.swap_apply_def] using m.paid_second
  · intro i hi
    fin_cases i
    · simpa [value,Equiv.swap_apply_def] using m.side 1 (by decide)
    · simpa [value,Equiv.swap_apply_def] using m.side 0 (by decide)
    · simpa [value,Equiv.swap_apply_def] using m.side 2 (by decide)
    · exact False.elim (hi rfl)

theorem OwnDMarket.symm
    {v : Valuation} {x y b : Good} {G K : Finset Good}
    (m : OwnDMarket v x y G K b) : OwnDMarket v x y K G b :=
  ⟨m.stock.symm,m.paid_second,m.paid_first,fun i hi =>
    ⟨(m.side i hi).2.1,(m.side i hi).1,(m.side i hi).2.2⟩⟩

theorem TripleStock.omission_stock
    {x y b r : Good} {G K : Finset Good}
    (s : TripleStock x y G K b) (hxy : x ≠ y) (hr : r ∈ G) :
    Complete (![insert b (G.erase r),{x},{y,r},K] : Agent → Finset Good) := by
  have hc := s.complete hxy
  have hold : ScalarStock (G ∪ ({y,b} : Finset Good)) G {y,b} :=
    ⟨complete_row_disjoint hc (by decide : (0 : Agent) ≠ 2),rfl⟩
  have hry := (mem_pureGoods.mp (s.left_pure hr)).2
  have hby := (mem_pureGoods.mp s.spare_pure).2
  have hbr : b ≠ r := fun he => s.spare_left (he.symm ▸ hr)
  have hnew : ScalarStock (G ∪ ({y,b} : Finset Good))
      (insert b (G.erase r)) {y,r} := by
    constructor
    · have hyG := pure_not_y s.left_pure
      simp [hyG,hby,hbr,hby.symm,hbr.symm]
    · ext g
      by_cases hgr : g = r
      · subst g
        simp [hr,or_comm,or_left_comm,or_assoc]
      · simp [hgr,or_comm,or_left_comm,or_assoc]
  exact complete_recut_first_third hc hold hnew

theorem omission_short_guard
    {v : Valuation} {x y b r : Good} {G K : Finset Good}
    (h : Context v x y) (m : OwnDMarket v x y G K b)
    (i : Agent) (hi : i ≠ 3) (hr : r ∈ G)
    (hguard : OmissionGuard v i G (v i y - v i b) r) :
    Buys v i ({y,r} : Finset Good) (insert b (G.erase r)) := by
  have hbG : b ∉ G.erase r := fun hh => m.stock.spare_left (Finset.mem_of_mem_erase hh)
  have hry := (mem_pureGoods.mp (m.stock.left_pure hr)).2
  have hc : (G.erase r).card = 2 := by
    rw [Finset.card_erase_of_mem hr,m.stock.left_card]
  apply head_insert_pair_le i hc b hbG (value v i ({y,r} : Finset Good))
  · have hraw := value_erase_le v h.nonnegative i G r hr
    have hsmall := (m.side i hi).1
    rw [show value v i ({y,r} : Finset Good) = v i y + v i r by
      simp only [value,Finset.sum_pair hry.symm]]
    linarith [h.nonnegative i r]
  · intro g hg
    have hh := hguard g hg
    simp only [value,Finset.sum_pair hry.symm]
    linarith

theorem omission_X_funded_port
    {v : Valuation} {x y b r : Good} {G K : Finset Good}
    (h : Context v x y) (m : OwnDMarket v x y G K b) (hr : r ∈ G)
    (hpay : v 0 y ≤ value v 0 (insert b (G.erase r)))
    (hguard : OmissionGuard v 2 G (v 2 y - v 2 b) r) :
    HasCompleteEFX v := by
  have hry := (mem_pureGoods.mp (m.stock.left_pure hr)).2
  have hQp : insert b (G.erase r) ⊆ pureGoods x y :=
    Finset.insert_subset_iff.mpr ⟨m.stock.spare_pure,
      (Finset.erase_subset _ _).trans m.stock.left_pure⟩
  have hQc : (insert b (G.erase r)).card = 3 := by
    rw [Finset.card_insert_of_notMem (fun hh => m.stock.spare_left (Finset.mem_of_mem_erase hh)),
      Finset.card_erase_of_mem hr,m.stock.left_card]
  apply complete_bare_X h (insert b (G.erase r)) {y,r} K
    (m.stock.omission_stock h.distinct hr)
    (Or.inl ⟨hQp,hQc.le⟩) (Or.inr Finset.card_le_two)
    (Or.inl ⟨m.stock.right_pure,m.stock.right_card.le⟩) m.paid_second.le
  · exact pair_buys 0 hry.symm hpay
      ((atom_le h.nonnegative 0 hr).trans ((m.side 0 (by decide)).1.le.trans hpay))
  · exact fun g hg => (value_erase_le v h.nonnegative 0 K g hg).trans
      ((m.side 0 (by decide)).2.1.le.trans hpay)
  · exact omission_short_guard h m 2 (by decide) hr hguard
  · exact fun g hg => (value_erase_le v h.nonnegative 2 K g hg).trans
      ((m.side 2 (by decide)).2.1.le.trans
        (atom_le h.nonnegative 2 (by simp)))

theorem omission_C_funded_port
    {v : Valuation} {x y b r : Good} {G K : Finset Good}
    (h : Context v x y) (m : OwnDMarket v x y G K b) (hr : r ∈ G)
    (hpay : v 2 y ≤ value v 2 (insert b (G.erase r)))
    (hguard : OmissionGuard v 0 G (v 0 y - v 0 b) r) :
    HasCompleteEFX v := by
  have hry := (mem_pureGoods.mp (m.stock.left_pure hr)).2
  have hQp : insert b (G.erase r) ⊆ pureGoods x y :=
    Finset.insert_subset_iff.mpr ⟨m.stock.spare_pure,
      (Finset.erase_subset _ _).trans m.stock.left_pure⟩
  have hQc : (insert b (G.erase r)).card = 3 := by
    rw [Finset.card_insert_of_notMem (fun hh => m.stock.spare_left (Finset.mem_of_mem_erase hh)),
      Finset.card_erase_of_mem hr,m.stock.left_card]
  apply complete_bare_X h {y,r} (insert b (G.erase r)) K
    (complete_swap_active (m.stock.omission_stock h.distinct hr))
    (Or.inr Finset.card_le_two) (Or.inl ⟨hQp,hQc.le⟩)
    (Or.inl ⟨m.stock.right_pure,m.stock.right_card.le⟩) m.paid_second.le
  · exact omission_short_guard h m 0 (by decide) hr hguard
  · exact fun g hg => (value_erase_le v h.nonnegative 0 K g hg).trans
      ((m.side 0 (by decide)).2.1.le.trans
        (atom_le h.nonnegative 0 (by simp)))
  · exact pair_buys 2 hry.symm hpay ((h.favorite 2 r).trans hpay)
  · exact fun g hg => (value_erase_le v h.nonnegative 2 K g hg).trans
      ((m.side 2 (by decide)).2.1.le.trans hpay)

theorem own_market_no_cross
    {v : Valuation} {x y b r : Good} {G K : Finset Good}
    (h : Context v x y) (m : OwnDMarket v x y G K b)
    (hno : ¬ HasCompleteEFX v) (i : Agent) (hi : i = 0 ∨ i = 1) (hr : r ∈ G) :
    ((v i y - v i b ≤ value v i (G.erase r)) →
      ¬ OmissionGuard v 2 G (v 2 y - v 2 b) r) ∧
    ((v 2 y - v 2 b ≤ value v 2 (G.erase r)) →
      ¬ OmissionGuard v i G (v i y - v i b) r) := by
  have hbG : b ∉ G.erase r := fun hh => m.stock.spare_left (Finset.mem_of_mem_erase hh)
  rcases hi with rfl | rfl
  · constructor
    · intro hp hg
      apply hno
      apply omission_X_funded_port h m hr
      · rw [value_insert v 0 b (G.erase r) hbG]
        linarith
      · exact hg
    · intro hp hg
      apply hno
      apply omission_C_funded_port h m hr
      · rw [value_insert v 2 b (G.erase r) hbG]
        linarith
      · exact hg
  · let e : Equiv.Perm Agent := Equiv.swap 0 1
    constructor
    · intro hp hg
      apply hno
      apply unpermute_rows_complete_efx e
      apply omission_X_funded_port h.swapX m.swapX hr
      · change v 1 y ≤ value v 1 (insert b (G.erase r))
        rw [value_insert v 1 b (G.erase r) hbG]
        linarith
      · simpa [OmissionGuard,Equiv.swap_apply_def] using hg
    · intro hp hg
      apply hno
      apply unpermute_rows_complete_efx e
      apply omission_C_funded_port h.swapX m.swapX hr
      · change v 2 y ≤ value v 2 (insert b (G.erase r))
        rw [value_insert v 2 b (G.erase r) hbG]
        linarith
      · simpa [OmissionGuard,Equiv.swap_apply_def] using hg

theorem aligned_market_stock
    {v : Valuation} {x y b w r s : Good} {G K : Finset Good}
    (h : Context v x y) (m : OwnDMarket v x y G K b)
    (hw : w ∈ G) (hrs : r ≠ s) (hwr : w ≠ r) (hws : w ≠ s)
    (hG : G = {w,r,s}) :
    Complete (![({b,w} : Finset Good),{x},{y,r},insert s K] : Agent → Finset Good) := by
  have hrG : r ∈ G := by simp [hG]
  have hsG : s ∈ G := by simp [hG]
  have hwK : w ∉ K := Finset.disjoint_left.mp m.stock.disjoint hw
  have hrK : r ∉ K := Finset.disjoint_left.mp m.stock.disjoint hrG
  have hsK : s ∉ K := Finset.disjoint_left.mp m.stock.disjoint hsG
  have hbw : b ≠ w := fun he => m.stock.spare_left (he.symm ▸ hw)
  have hbr : b ≠ r := fun he => m.stock.spare_left (he.symm ▸ hrG)
  have hbs : b ≠ s := fun he => m.stock.spare_left (he.symm ▸ hsG)
  have hbx := (mem_pureGoods.mp m.stock.spare_pure).1
  have hby := (mem_pureGoods.mp m.stock.spare_pure).2
  have hwx := (mem_pureGoods.mp (m.stock.left_pure hw)).1
  have hwy := (mem_pureGoods.mp (m.stock.left_pure hw)).2
  have hrx := (mem_pureGoods.mp (m.stock.left_pure hrG)).1
  have hry := (mem_pureGoods.mp (m.stock.left_pure hrG)).2
  have hsx := (mem_pureGoods.mp (m.stock.left_pure hsG)).1
  have hsy := (mem_pureGoods.mp (m.stock.left_pure hsG)).2
  have hxK := pure_not_x m.stock.right_pure
  have hyK := pure_not_y m.stock.right_pure
  apply complete_of_disjoint_card
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [Finset.disjoint_insert_left,Finset.disjoint_insert_right,
        h.distinct,h.distinct.symm,hbx.symm,hby.symm,hwx.symm,hwy.symm,
        hrx.symm,hry.symm,hsx.symm,hsy.symm,hbr.symm,hbs.symm,hwr.symm,
        hws.symm,hrs.symm,m.stock.spare_right]
  · rw [Fin.sum_univ_four]
    simp [Finset.card_insert_of_notMem,hsK,m.stock.right_card,hbw,hry.symm]

/-- The aligned physical mark is closed by the literal 2/1/2/4 trial
or by spending the bare X mate's actual three-head. -/
theorem aligned_market_complete
    {v : Valuation} {x y b w : Good} {G K : Finset Good}
    (h : Context v x y) (m : OwnDMarket v x y G K b)
    (hw : w ∈ G)
    (hgap : ∀ i, i ≠ 3 → ∀ r ∈ G, r ≠ w →
      v i y - v i b + v i r < v i w) :
    HasCompleteEFX v := by
  classical
  have hrem : (G.erase w).card = 2 := by
    rw [Finset.card_erase_of_mem hw,m.stock.left_card]
  obtain ⟨r,s,hrs,hrem⟩ := Finset.card_eq_two.mp hrem
  obtain ⟨r,s,hrs,hrem,hsr⟩ :
      ∃ r s : Good, r ≠ s ∧ G.erase w = {r,s} ∧ v 2 s ≤ v 2 r := by
    by_cases hh : v 2 s ≤ v 2 r
    · exact ⟨r,s,hrs,hrem,hh⟩
    · exact ⟨s,r,hrs.symm,by simpa only [Finset.pair_comm] using hrem,
        (lt_of_not_ge hh).le⟩
  have hr : r ∈ G.erase w := by rw [hrem]; simp
  have hs : s ∈ G.erase w := by rw [hrem]; simp
  have hrG := Finset.mem_of_mem_erase hr
  have hsG := Finset.mem_of_mem_erase hs
  have hwr := (Finset.mem_erase.mp hr).1.symm
  have hws := (Finset.mem_erase.mp hs).1.symm
  have hG : G = ({w,r,s} : Finset Good) := by
    rw [← Finset.insert_erase hw,hrem]
  have hstock := aligned_market_stock h m hw hrs hwr hws hG
  have hsK : s ∉ K := Finset.disjoint_left.mp m.stock.disjoint hsG
  have hbw : b ≠ w := fun he => m.stock.spare_left (he.symm ▸ hw)
  have hry := (mem_pureGoods.mp (m.stock.left_pure hrG)).2
  have hWpure : insert s K ⊆ pureGoods x y :=
    Finset.insert_subset_iff.mpr ⟨m.stock.left_pure hsG,m.stock.right_pure⟩
  have hWc : (insert s K).card = 4 := by
    rw [Finset.card_insert_of_notMem hsK,m.stock.right_card]
  have hAwidth : value v 0 (insert s K) < value v 0 ({b,w} : Finset Good) := by
    have hh := hgap 0 (by decide) s hsG hws.symm
    have hk := (m.side 0 (by decide)).2.1
    rw [value_insert v 0 s K hsK]
    rw [show value v 0 ({b,w} : Finset Good) = v 0 b + v 0 w by
      simp only [value,Finset.sum_pair hbw]]
    linarith
  have hCwidth : value v 2 (insert s K) < value v 2 ({y,r} : Finset Good) := by
    have hk := (m.side 2 (by decide)).2.1
    rw [value_insert v 2 s K hsK]
    rw [show value v 2 ({y,r} : Finset Good) = v 2 y + v 2 r by
      simp only [value,Finset.sum_pair hry.symm]]
    linarith
  have hCgap : value v 2 ({y,r} : Finset Good) <
      value v 2 ({b,w} : Finset Good) := by
    have hh := hgap 2 (by decide) r hrG hwr.symm
    simp only [value,Finset.sum_pair hry.symm,Finset.sum_pair hbw]
    linarith
  have hAy : v 0 y ≤ value v 0 ({b,w} : Finset Good) := by
    have hh := hgap 0 (by decide) r hrG hwr.symm
    simp only [value,Finset.sum_pair hbw]
    linarith [h.nonnegative 0 r]
  have hAr : v 0 r ≤ value v 0 ({b,w} : Finset Good) :=
    (atom_le h.nonnegative 0 hrG).trans ((m.side 0 (by decide)).1.le.trans hAy)
  have hDfloor : v 3 y ≤ value v 3 (insert s K) :=
    m.paid_second.le.trans (value_subset_monotone h.nonnegative 3 (Finset.subset_insert _ _))
  have hCfloor : v 2 y ≤ value v 2 ({y,r} : Finset Good) :=
    atom_le h.nonnegative 2 (by simp)
  by_cases hB : HeadBound v 1 (insert s K) (v 1 x)
  · apply all_literal h.nonnegative
      (![({b,w} : Finset Good),{x},{y,r},insert s K] : Agent → Finset Good) hstock
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first | exact False.elim (hij rfl) | skip
    · exact singleton_buys h.nonnegative 0 {b,w} x
    · exact pair_buys 0 hry.symm hAy hAr
    · exact buys_of_whole_le h.nonnegative 0 hAwidth.le
    · exact buys_pair_from_native_floor h.nonnegative 1 x (h.favorite 1)
        Finset.card_le_two (by simp [value])
    · exact buys_pair_from_native_floor h.nonnegative 1 x (h.favorite 1)
        Finset.card_le_two (by simp [value])
    · simpa [Buys,HeadBound,value] using hB
    · exact buys_pair_from_native_floor h.nonnegative 2 y (h.favorite 2)
        Finset.card_le_two hCfloor
    · exact singleton_buys h.nonnegative 2 {y,r} x
    · exact buys_of_whole_le h.nonnegative 2 hCwidth.le
    · exact buys_pair_from_native_floor h.nonnegative 3 y (h.favorite 3)
        Finset.card_le_two hDfloor
    · exact singleton_buys h.nonnegative 3 (insert s K) x
    · exact buys_pair_from_native_floor h.nonnegative 3 y (h.favorite 3)
        Finset.card_le_two hDfloor
  · obtain ⟨u,hu,hpay⟩ := (not_headBound_iff v 1 (insert s K) (v 1 x)).mp hB
    let F := (insert s K).erase u
    have hFc : F.card = 3 := by rw [Finset.card_erase_of_mem hu,hWc]
    have hFp : F ⊆ pureGoods x y := (Finset.erase_subset _ _).trans hWpure
    have huL := hWpure hu
    have hmove := complete_movePhysical hstock (by decide : (3 : Agent) ≠ 1) hu
    have he : movePhysical
        (![({b,w} : Finset Good),{x},{y,r},insert s K] : Agent → Finset Good) 3 1 u =
        (![({b,w} : Finset Good),insert u {x},{y,r},F] : Agent → Finset Good) := by
      funext i
      fin_cases i <;> simp [movePhysical,F]
    rw [he] at hmove
    have hc : Complete
        (![insert u ({x} : Finset Good),F,{b,w},{y,r}] : Agent → Finset Good) :=
      complete_swap_last (complete_swap_middle (complete_swap_last (complete_cycle_three hmove)))
    have hshape : ∀ j,
        ((![insert u ({x} : Finset Good),F,{b,w},{y,r}] : Agent → Finset Good) j ⊆
          pureGoods x y ∧
          ((![insert u ({x} : Finset Good),F,{b,w},{y,r}] : Agent → Finset Good) j).card ≤ 3) ∨
        ((![insert u ({x} : Finset Good),F,{b,w},{y,r}] : Agent → Finset Good) j).card ≤ 2 := by
      intro j
      fin_cases j
      · right; exact Finset.card_le_two
      · left; exact ⟨hFp,hFc.le⟩
      · right; exact Finset.card_le_two
      · right; exact Finset.card_le_two
    apply all_native_except h _ hc hshape
    · intro i hi
      fin_cases i
      · exact atom_le h.nonnegative 0 (by simp)
      · exact hpay.le
      · exact False.elim (hi rfl)
      · exact atom_le h.nonnegative 3 (by simp)
    · intro j
      fin_cases j
      · have hfloor : v 2 y ≤ value v 2 ({b,w} : Finset Good) :=
          hCfloor.trans hCgap.le
        exact buys_pair_from_native_floor h.nonnegative 2 y (h.favorite 2)
          Finset.card_le_two hfloor
      · exact fun g hg => (value_erase_le v h.nonnegative 2 F g hg).trans
          ((value_subset_monotone h.nonnegative 2 (Finset.erase_subset _ _)).trans
            (hCwidth.le.trans hCgap.le))
      · exact buys_self h.nonnegative 2 {b,w}
      · exact buys_of_whole_le h.nonnegative 2 hCgap.le

/-- If the physical market does not complete, every actual three-head
of G+b is strictly below original y at A, B, and C. -/
theorem own_market_restricted_heads
    {v : Valuation} {x y b : Good} {G K : Finset Good}
    (h : Context v x y) (m : OwnDMarket v x y G K b)
    (hno : ¬ HasCompleteEFX v) :
    ∀ i, i ≠ 3 → ∀ g ∈ insert b G, value v i ((insert b G).erase g) < v i y := by
  let d : Agent → ℝ := fun i => v i y - v i b
  have hd (i : Agent) (hi : i ≠ 3) : 0 ≤ d i := by
    have hh := (m.side i hi).2.2
    dsimp [d]
    linarith
  have hx (i : Agent) (hi : i = 0 ∨ i = 1) (r : Good) (hr : r ∈ G) :=
    own_market_no_cross h m hno i hi hr
  rcases marked_three_omission_dichotomy h.nonnegative G
      (by rw [m.stock.left_card]; decide) d hd
      (fun i hi r hr => (hx i hi r hr).1)
      (fun i hi r hr => (hx i hi r hr).2) with hlow | ⟨w,hw,hgap⟩
  · intro i hi g hg
    by_cases hgb : g = b
    · subst g
      simpa [m.stock.spare_left] using (m.side i hi).1
    · have hgG : g ∈ G := (Finset.mem_insert.mp hg).resolve_left hgb
      have hhead : (insert b G).erase g = insert b (G.erase g) := by
        ext z
        simp only [Finset.mem_erase,Finset.mem_insert]
        aesop
      have hbG : b ∉ G.erase g := fun hh => m.stock.spare_left (Finset.mem_of_mem_erase hh)
      rw [hhead,value_insert v i b (G.erase g) hbG]
      have hh := hlow i hi g hgG
      dsimp [d] at hh
      linarith
  · exact False.elim (hno (aligned_market_complete h m hw hgap))

end OneDefect
end Pro22TwoClans

