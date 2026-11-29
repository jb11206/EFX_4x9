import Pro22TwoClans.StaffedCommonComplete
import Pro22TwoClans.RowReindex

/-!
The entire staffed disjoint-paid-pair sector of the pinned two-clan route.
This export includes every high/low margin, mate-price and physical recut
case; it has no unfinished same-route theorem parameter.
                                                            
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

theorem swapX_favorite {v : Valuation} {x y : Good}
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i)) :
    ∀ i, Favorite (swapXVal v) i (twoClanAnchors x y i) := by
  intro i g
  have hh := hp ((Equiv.swap 0 1) i) g
  have he : twoClanAnchors x y ((Equiv.swap 0 1) i) = twoClanAnchors x y i := by
    fin_cases i <;> simp [twoClanAnchors,Equiv.swap_apply_def]
  simpa only [he,swapXVal] using hh

theorem swapX_pareto {v : Valuation} {x y : Good} {E F : Finset Good}
    (h : ParetoStaffedBanks v (twoClanAnchors x y) (pureGoods x y) 0 1 E F) :
    ParetoStaffedBanks (swapXVal v) (twoClanAnchors x y) (pureGoods x y) 0 1 F E := by
  simpa [ParetoStaffedBanks,NativePaidPair,swapXVal,value] using h.swap

theorem complete_crossed_staffed
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r : Good}
    (h : CrossedStaffedContext v x y E F t s r) : HasCompleteEFX v := by
  classical
  by_contra hno
  by_cases hB : Buys v 1 (insert r F) (insert s E)
  · by_cases hA : Buys v 0 (insert r E) (insert t F)
    · by_cases horder : v 2 t ≤ v 2 s
      · exact hno (h.variant_left hno hB 2 (Or.inl rfl) horder)
      · exact hno (h.variant_right hno hA 2 (Or.inl rfl) (lt_of_not_ge horder).le)
    · have hn' : ¬ HasCompleteEFX (swapXVal v) :=
        fun hh => hno (unpermute_rows_complete_efx (Equiv.swap 0 1) hh)
      have hA' : ¬ Buys (swapXVal v) 1 (insert r E) (insert t F) := by
        simpa [Buys,HeadBound,swapXVal,value] using hA
      obtain ⟨e,b,hcommon⟩ := h.swapX.exists_common hn' hA'
      exact hn' (complete_staffed_common_order hcommon)
  · obtain ⟨e,b,hcommon⟩ := h.exists_common hno hB
    exact hno (complete_staffed_common_order hcommon)

/-- Two low native margins with weak raw-own preference. Native top
cross-funding is spent first; the remaining physical tops are crossed. -/
theorem complete_staffed_low_own
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i)) {E F : Finset Good}
    (h : ParetoStaffedBanks v (twoClanAnchors x y) (pureGoods x y) 0 1 E F)
    (hown0 : value v 0 F ≤ value v 0 E) (hown1 : value v 1 E ≤ value v 1 F)
    (hlow0 : ∃ c ∈ bankExterior x y E F, value v 0 E ≤ v 0 x + v 0 c)
    (hlow1 : ∃ c ∈ bankExterior x y E F, value v 1 F ≤ v 1 x + v 1 c) :
    HasCompleteEFX v := by
  classical
  let O := bankExterior x y E F
  have hOc : O.card = 3 := staffed_exterior_card hxy h.1.1 h.2.1.1 h.1.2.1 h.2.1.2.1 h.2.2.1
  have hOn : O.Nonempty := Finset.card_pos.mp (by rw [hOc]; decide)
  obtain ⟨t,ht,htop⟩ := Finset.exists_max_image O (v 0) hOn
  obtain ⟨s,hs,hstop⟩ := Finset.exists_max_image O (v 1) hOn
  have hlowt : value v 0 E ≤ v 0 x + v 0 t := by
    obtain ⟨c,hc,hcv⟩ := hlow0
    linarith [htop c hc]
  have hlows : value v 1 F ≤ v 1 x + v 1 s := by
    obtain ⟨c,hc,hcv⟩ := hlow1
    linarith [hstop c hc]
  by_cases hcross1 : value v 1 F ≤ v 1 x + v 1 t
  · exact staffed_own_cross_funded_top hn hxy hp h hown0 hown1 t ht htop hlowt hcross1
  by_cases hcross0 : value v 0 E ≤ v 0 x + v 0 s
  · have hO : bankExterior x y F E = O := by simp [O,bankExterior,Finset.union_comm]
    apply unpermute_rows_complete_efx (Equiv.swap 0 1)
    apply staffed_own_cross_funded_top (fun i g => hn _ _) hxy (swapX_favorite hp) (swapX_pareto h)
      (by simpa [swapXVal,value] using hown1) (by simpa [swapXVal,value] using hown0) s
    · simpa only [hO] using hs
    · intro c hc
      simpa [swapXVal] using hstop c (by simpa only [hO] using hc)
    · simpa [swapXVal,value] using hlows
    · simpa [swapXVal,value] using hcross0
  have hts : t ≠ s := by
    intro he
    subst s
    exact hcross0 hlowt
  have hOt : (O.erase t).card = 2 := by rw [Finset.card_erase_of_mem ht,hOc]
  have hsT : s ∈ O.erase t := Finset.mem_erase.mpr ⟨hts.symm,hs⟩
  have hOts : ((O.erase t).erase s).card = 1 := by rw [Finset.card_erase_of_mem hsT,hOt]
  obtain ⟨r,hrEq⟩ := Finset.card_eq_one.mp hOts
  have hrR : r ∈ (O.erase t).erase s := by rw [hrEq]; simp
  have hrT : r ∈ O.erase t := Finset.mem_of_mem_erase hrR
  have hr : r ∈ O := Finset.mem_of_mem_erase hrT
  have htr : t ≠ r := (Finset.mem_erase.mp hrT).1.symm
  have hsr : s ≠ r := (Finset.mem_erase.mp hrR).1.symm
  have hrest : O.erase t = ({s,r} : Finset Good) := by
    have hh := Finset.insert_erase hsT
    rw [hrEq] at hh
    exact hh.symm
  have hOeq : O = ({t,s,r} : Finset Good) := by
    have hh := Finset.insert_erase ht
    rw [hrest] at hh
    exact hh.symm
  exact complete_crossed_staffed
    ⟨hn,hxy,hp,h,hown0,hown1,ht,hs,hr,hts,htr,hsr,hOeq,htop,hstop,hlowt,hlows,
      lt_of_not_ge hcross0,lt_of_not_ge hcross1⟩

/-- Every Pareto-staffed pair assignment completes: the native margins
are high/low tested, and each raw mate-price orientation is discharged. -/
theorem complete_pareto_staffed
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i)) {E F : Finset Good}
    (h : ParetoStaffedBanks v (twoClanAnchors x y) (pureGoods x y) 0 1 E F) :
    HasCompleteEFX v := by
  classical
  by_cases hhigh0 : ∀ c ∈ bankExterior x y E F, v 0 x + v 0 c ≤ value v 0 E
  · exact complete_staffed_high hn hxy hp h hhigh0
  by_cases hhigh1 : ∀ c ∈ bankExterior x y E F, v 1 x + v 1 c ≤ value v 1 F
  · apply unpermute_rows_complete_efx (Equiv.swap 0 1)
    apply complete_staffed_high (fun i g => hn _ _) hxy (swapX_favorite hp) (swapX_pareto h)
    intro c hc
    have hc' : c ∈ bankExterior x y E F := by simpa [bankExterior,Finset.union_comm] using hc
    simpa [swapXVal,value] using hhigh1 c hc'
  have hlow0 : ∃ c ∈ bankExterior x y E F, value v 0 E ≤ v 0 x + v 0 c := by
    push_neg at hhigh0
    obtain ⟨c,hc,hcv⟩ := hhigh0
    exact ⟨c,hc,hcv.le⟩
  have hlow1 : ∃ c ∈ bankExterior x y E F, value v 1 F ≤ v 1 x + v 1 c := by
    push_neg at hhigh1
    obtain ⟨c,hc,hcv⟩ := hhigh1
    exact ⟨c,hc,hcv.le⟩
  by_cases hown0 : value v 0 F ≤ value v 0 E
  · by_cases hown1 : value v 1 E ≤ value v 1 F
    · exact complete_staffed_low_own hn hxy hp h hown0 hown1 hlow0 hlow1
    · apply unpermute_rows_complete_efx (Equiv.swap 0 1)
      apply staffed_preferred_mate_low_native (fun i g => hn _ _) hxy (swapX_favorite hp) (swapX_pareto h)
        (by simpa [swapXVal,value] using lt_of_not_ge hown1)
      obtain ⟨c,hc,hcv⟩ := hlow0
      refine ⟨c,by simpa [bankExterior,Finset.union_comm] using hc,?_⟩
      simpa [swapXVal,value] using hcv
  · exact staffed_preferred_mate_low_native hn hxy hp h (lt_of_not_ge hown0) hlow1

theorem complete_staffed_zero_one
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    (hstaff : ∃ E F : Finset Good,
      NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 0 E ∧
      NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 1 F ∧ Disjoint E F) :
    HasCompleteEFX v := by
  obtain ⟨E,F,h⟩ := exists_pareto_staffed_banks v (twoClanAnchors x y) (pureGoods x y) 0 1 hstaff
  exact complete_pareto_staffed hn hxy hp h

/-- Entire staffed entrance, with arbitrary actual funders. Same-clan
funders are normalized by row permutation only; opposite funders reuse
the checked native paid-pair infrastructure. -/
theorem complete_of_cross_staffed
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    (hstaff : CrossStaffed v (twoClanAnchors x y) (pureGoods x y)) : HasCompleteEFX v := by
  classical
  obtain ⟨i,j,hij,E,F,hE,hF,hEF⟩ := hstaff
  by_cases hsame : twoClanAnchors x y i = twoClanAnchors x y j
  · have hj : j = clanMate i := same_clan_mate hxy hij hsame
    let e := cutterOrder i
    let a := twoClanAnchors x y i
    let b := twoClanAnchors x y (oppositeRow i)
    let w : Valuation := fun k g => v (e k) g
    have he0 : e 0 = i := cutterOrder_zero i
    have he1 : e 1 = j := (cutterOrder_one i).trans hj.symm
    have hab : a ≠ b := oppositeRow_native hxy i
    have hL : pureGoods a b = pureGoods x y := cutterOrder_pure x y i
    have hnative (k : Agent) : twoClanAnchors x y (e k) = twoClanAnchors a b k :=
      congrFun (cutterOrder_native x y i) k
    have paid_transport (k : Agent) (T : Finset Good) :
        NativePaidPair w (twoClanAnchors a b) (pureGoods a b) k T ↔
          NativePaidPair v (twoClanAnchors x y) (pureGoods x y) (e k) T := by
      change (T ⊆ pureGoods a b ∧ T.card = 2 ∧
        v (e k) (twoClanAnchors a b k) ≤ value v (e k) T) ↔
        (T ⊆ pureGoods x y ∧ T.card = 2 ∧
        v (e k) (twoClanAnchors x y (e k)) ≤ value v (e k) T)
      rw [hL,← hnative k]
    have hp' (k : Agent) : Favorite w k (twoClanAnchors a b k) := by
      intro g
      have hh := hp (e k) g
      simpa only [hnative k] using hh
    apply unpermute_rows_complete_efx e
    apply complete_staffed_zero_one (fun k g => hn (e k) g) hab hp'
    refine ⟨E,F,(paid_transport 0 E).mpr ?_,(paid_transport 1 F).mpr ?_,hEF⟩
    · simpa only [he0] using hE
    · simpa only [he1] using hF
  · have split (k : Agent) : (k = 0 ∨ k = 1) ∨ (k = 2 ∨ k = 3) := by
      fin_cases k <;> simp
    have atX (k : Agent) (hk : k = 0 ∨ k = 1) : twoClanAnchors x y k = x := by
      rcases hk with rfl | rfl <;> rfl
    have atY (k : Agent) (hk : k = 2 ∨ k = 3) : twoClanAnchors x y k = y := by
      rcases hk with rfl | rfl <;> rfl
    rcases split i with hiX | hiY <;> rcases split j with hjX | hjY
    · exact False.elim (hsame ((atX i hiX).trans (atX j hjX).symm))
    · exact opposite_paid_pairs hn x y hxy hp hiX hjY hE hF hEF
    · exact opposite_paid_pairs hn x y hxy hp hjX hiY hF hE hEF.symm
    · exact False.elim (hsame ((atY i hiY).trans (atY j hjY).symm))

end Pro22TwoClans
