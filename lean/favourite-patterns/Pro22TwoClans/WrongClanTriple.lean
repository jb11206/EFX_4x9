import Pro22TwoClans.MinimalQuote

/-!
The full banked-native scalar market and minimum-depth demand swap from
the zero-common triangle's paid-three branch. Every price premise is an
explicit cap/funding inequality; there is no completion theorem parameter.
                                            
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

/-- Normalized wrong-clan paid-three recut. Row 0 cuts x/e plus four
outsiders; row 1 owns the complementary paid pair. The three other rows
cap clean three-heads, and all outside-containing pair heads have their
actual native/raw-pair budgets. These are exactly the triangle invoices. -/
theorem wrong_clan_paid_three_market
    {v : Valuation} (hn : Nonnegative v) {x y e : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    (O P : Finset Good) (hO : O.card = 4) (heO : e ∉ O) (hP : P.card = 2)
    (hs : ScalarStock (pureGoods x y) (insert e O) P)
    (hpaidP : v 1 x ≤ value v 1 P)
    (hpool2 : PureCap v (twoClanAnchors x y) (insert e O) 2)
    (hother3 : ∀ i : Agent, i ≠ 0 → ∀ T : Finset Good,
      T ⊆ insert e O → T.card ≤ 3 →
      value v i T ≤ v i (twoClanAnchors x y i))
    (hO3 : ∀ T : Finset Good, T ⊆ O → T.card ≤ 3 → value v 0 T ≤ v 0 x)
    (hpad : ∀ u ∈ O, ∀ i : Agent, HeadBound v i (insert u P)
      (if i = 1 then value v i P else v i (twoClanAnchors x y i)))
    (hfund : ∃ F : Finset Good, F ⊆ O ∧ F.card = 2 ∧
      v 0 x ≤ v 0 e + value v 0 F) :
    HasCompleteEFX v := by
  classical
  have hxM : x ∉ insert e O := fun hh => (mem_pureGoods.mp (hs.left_subset hh)).1 rfl
  have hxO : x ∉ O := fun hh => hxM (Finset.mem_insert_of_mem hh)
  have hxe : x ≠ e := fun heq => hxM (by simp [heq])
  obtain ⟨F,hFO,hFc,hFpay⟩ := hfund
  obtain ⟨N,W,hcut,hhN,heW,hNlo,hNhi,hWlo,hWhi,hpayN,hpayW,hscalar⟩ :=
    anchored_six_scalar_from_paid_three hn 0 x e O F hxe hxO heO hO hFO hFc
      (hp 0) hO3 hFpay
  obtain ⟨V,hVO,hNe,hWe⟩ := separated_scalar_outsider_view x e O N W hxO hcut hhN heW
  subst N
  subst W
  let N := insert x V
  let W := insert e (O \ V)
  have hxV : x ∉ V := fun hh => hxO (hVO hh)
  have hVcard : 1 ≤ V.card ∧ V.card ≤ 3 := by
    rw [Finset.card_insert_of_notMem hxV] at hNlo hNhi
    omega
  have hVstock := anchored_outsider_complete_stock hxy O P V hs heO hVO
  have hWL : W ⊆ insert e O := Finset.insert_subset_insert e Finset.sdiff_subset
  have hWcap : W.card ≤ 4 := hWhi
  have Whead (i : Agent) (hi : i ≠ 0) :
      HeadBound v i W (v i (twoClanAnchors x y i)) := by
    intro g hg
    exact hother3 i hi (W.erase g) ((Finset.erase_subset _ _).trans hWL)
      (by rw [Finset.card_erase_of_mem hg]; omega)
  let J : Finset Agent := Finset.univ.erase 0
  let budget (i : Agent) := if i = 1 then value v i P else v i (twoClanAnchors x y i)
  have budget_floor (i : Agent) : v i (twoClanAnchors x y i) ≤ budget i := by
    by_cases hi : i = 1
    · subst i
      simpa [budget] using hpaidP
    · simp [budget,hi]
  have base_paid (i : Agent) (hi : i ∈ J) : v i x ≤ budget i :=
    (hp i x).trans (budget_floor i)
  have pure_paid (i : Agent) (hi : i ∈ J) : value v i V ≤ budget i :=
    (hother3 i (Finset.mem_erase.mp hi).1 V
      (fun _ hg => Finset.mem_insert_of_mem (hVO hg)) hVcard.2).trans (budget_floor i)
  by_cases hguards : ∀ i ∈ J, HeadBound v i N (budget i)
  · apply scalar_pair_market_from_receipt_guards hn x y (hp 0) (hp 1) (hp 3)
      N W P hVstock (by omega) hpayN hpayW hscalar
    · have hN1 : v 1 x ≤ value v 1 N :=
        Finset.single_le_sum (fun g _ => hn 1 g) (Finset.mem_insert_self _ _)
      exact hN1.trans (le_max_left _ _)
    · simpa [budget,Buys] using hguards 1 (by simp [J])
    · intro g hg
      exact (Whead 1 (by decide) g hg).trans hpaidP
    · simpa [budget] using hguards 3 (by simp [J])
    · exact Whead 3 (by decide)
  have hbad : ∃ i ∈ J, ∃ g ∈ insert x V,
      budget i < value v i ((insert x V).erase g) := by
    by_contra hnone
    apply hguards
    intro i hi g hg
    by_contra! hdebt
    exact hnone ⟨i,hi,g,hg,hdebt⟩
  obtain ⟨Z,hZV,hZpos,hZless,hquote,hheads⟩ :=
    exists_minimal_anchor_quote hn J budget x V hxV base_paid pure_paid hbad
  have hZO : Z ⊆ O := hZV.trans hVO
  have hZsmall : Z.card ≤ 2 := by omega
  have hex : (V \ Z).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_sdiff_of_subset hZV]
    omega
  obtain ⟨u,hu⟩ := hex
  have huV := (Finset.mem_sdiff.mp hu).1
  have huZ := (Finset.mem_sdiff.mp hu).2
  have huO := hVO huV
  have hux : u ≠ x := fun heq => hxO (heq ▸ huO)
  have hue : u ≠ e := fun heq => heO (heq ▸ huO)
  let Y := insert x Z
  let R := insert e (O \ Z)
  have hYheadN : Y ⊆ N.erase u := by
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hgZ
    · exact Finset.mem_erase.mpr ⟨hux.symm,Finset.mem_insert_self _ _⟩
    · refine Finset.mem_erase.mpr ⟨?_,Finset.mem_insert_of_mem (hZV hgZ)⟩
      intro heq
      exact huZ (heq ▸ hgZ)
  have hYN : value v 0 Y ≤ value v 0 W :=
    (value_subset_monotone hn 0 hYheadN).trans
      (hscalar.1 u (Finset.mem_insert_of_mem huV))
  have keep (A : Finset Good) (hAV : A ⊆ V) : W ⊆ insert e (O \ A) := by
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hgO
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr
        ⟨(Finset.mem_sdiff.mp hgO).1,fun hh => (Finset.mem_sdiff.mp hgO).2 (hAV hh)⟩)
  have hWR : W ⊆ R := keep Z hZV
  have hRfloor : v 0 x ≤ value v 0 R :=
    hpayW.trans (value_subset_monotone hn 0 hWR)
  have hRc : R.card ≤ 4 := by
    rw [Finset.card_insert_of_notMem
      (fun hh => heO (Finset.mem_sdiff.mp hh).1),
      Finset.card_sdiff_of_subset hZO,hO]
    omega
  have hRL : R ⊆ insert e O := Finset.insert_subset_insert e Finset.sdiff_subset
  have hRhead (i : Agent) (hi : i ≠ 0) :
      HeadBound v i R (v i (twoClanAnchors x y i)) := by
    intro g hg
    exact hother3 i hi (R.erase g) ((Finset.erase_subset _ _).trans hRL)
      (by rw [Finset.card_erase_of_mem hg]; omega)
  have hYfloor0 : v 0 x ≤ value v 0 Y :=
    Finset.single_le_sum (fun g _ => hn 0 g) (Finset.mem_insert_self _ _)
  have hstockR : Complete (![R,P,Y,{y}] : Agent → Finset Good) :=
    complete_cycle_three (anchored_outsider_complete_stock hxy O P Z hs heO hZO)
  obtain ⟨r,hrJ,hrquote⟩ := hquote
  by_cases hr1 : r = 1
  · subst r
    have hPY : value v 1 P < value v 1 Y := by simpa [budget] using hrquote
    let Z' := insert u Z
    let R' := insert e (O \ Z')
    let P' := insert u P
    have hZ'V : Z' ⊆ V := Finset.insert_subset_iff.mpr ⟨huV,hZV⟩
    have hZ'O : Z' ⊆ O := hZ'V.trans hVO
    have hZ'c : Z'.card = Z.card + 1 := Finset.card_insert_of_notMem huZ
    have hWR' : W ⊆ R' := keep Z' hZ'V
    have hR'floor : v 0 x ≤ value v 0 R' :=
      hpayW.trans (value_subset_monotone hn 0 hWR')
    have hR'c : R'.card ≤ 3 := by
      rw [Finset.card_insert_of_notMem
        (fun hh => heO (Finset.mem_sdiff.mp hh).1),
        Finset.card_sdiff_of_subset hZ'O,hO,hZ'c]
      omega
    have hR'L : R' ⊆ insert e O := Finset.insert_subset_insert e Finset.sdiff_subset
    have hR'head (i : Agent) : HeadBound v i R' (v i (twoClanAnchors x y i)) :=
      hpool2.head i R' hR'L (by omega)
    have huR : u ∈ R := Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨huO,huZ⟩)
    have hRP : ScalarStock (R ∪ P) R P :=
      ⟨complete_row_disjoint hstockR (by decide : (0 : Agent) ≠ 1),rfl⟩
    have heq : R.erase u = R' := by
      ext g
      simp only [R,R',Z',Finset.mem_erase,Finset.mem_insert,Finset.mem_sdiff]
      aesop
    have hstock : Complete (![R',P',Y,{y}] : Agent → Finset Good) := by
      have hh := complete_recut_first_two hstockR hRP ((hRP.symm.transfer huR).symm)
      simpa only [heq] using hh
    have hPP' (i : Agent) : value v i P ≤ value v i P' :=
      value_subset_monotone hn i (Finset.subset_insert _ _)
    have h1Pf : v 1 x ≤ value v 1 P' := hpaidP.trans (hPP' 1)
    have h1Yf : v 1 x ≤ value v 1 Y := hpaidP.trans hPY.le
    have h0YP : Buys v 0 Y P' := by
      intro g hg
      have hh : value v 0 (P'.erase g) ≤ v 0 x := by simpa using hpad u huO 0 g hg
      exact hh.trans hYfloor0
    have h0YR : Buys v 0 Y R' := fun g hg => (hR'head 0 g hg).trans hYfloor0
    have h0RP : Buys v 0 R' P' := by
      intro g hg
      have hh : value v 0 (P'.erase g) ≤ v 0 x := by simpa using hpad u huO 0 g hg
      exact hh.trans hR'floor
    have h0RY : Buys v 0 R' Y := fun g hg =>
      (value_erase_le v hn 0 Y g hg).trans
        (hYN.trans (value_subset_monotone hn 0 hWR'))
    have h1PY : Buys v 1 P' Y := by
      intro g hg
      have hh : value v 1 (Y.erase g) ≤ value v 1 P := by
        simpa [budget] using hheads 1 (by simp [J]) g hg
      exact hh.trans (hPP' 1)
    have h1PR : Buys v 1 P' R' := fun g hg => (hR'head 1 g hg).trans h1Pf
    have h1YR : Buys v 1 Y R' := fun g hg => (hR'head 1 g hg).trans h1Yf
    have h1YP : Buys v 1 Y P' := by
      intro g hg
      have hh : value v 1 (P'.erase g) ≤ value v 1 P := by simpa using hpad u huO 1 g hg
      exact hh.trans hPY.le
    apply three_packet_market hn R' P' Y y hstock
    · exact Or.inr ⟨h0YP,h0YR,h1PY,h1PR⟩
    · exact Or.inl ⟨h0RY,h0RP,h1YR,h1YP⟩
    · exact Or.inl ⟨h0RP,h0RY,h1PR,h1PY⟩
    · exact hR'head 3
    · simpa using hpad u huO 3
    · simpa [budget] using hheads 3 (by simp [J])
  · have hr0 : r ≠ 0 := (Finset.mem_erase.mp hrJ).1
    have hr : r = 2 ∨ r = 3 := by
      fin_cases r <;> simp_all
    have hrfloor : v r (twoClanAnchors x y r) ≤ value v r Y := by
      have hh : v r (twoClanAnchors x y r) < value v r Y := by
        simpa [budget,hr1] using hrquote
      exact hh.le
    let X : Agent → Finset Good := fun j =>
      if j = 0 then R else if j = 1 then P else if j = r then Y else {y}
    have X0 : X 0 = R := by simp [X]
    have X1 : X 1 = P := by simp [X]
    have Xr : X r = Y := by simp [X,hr0,hr1]
    have Xother (j : Agent) (h0 : j ≠ 0) (h1 : j ≠ 1) (hjr : j ≠ r) :
        X j = {y} := by simp [X,h0,h1,hjr]
    have hcomplete : Complete X := by
      rcases hr with rfl | rfl
      · have heq : X = (![R,P,Y,{y}] : Agent → Finset Good) := by
          funext j
          fin_cases j <;> simp [X]
        rw [heq]
        exact hstockR
      · have heq : X = (![R,P,{y},Y] : Agent → Finset Good) := by
          funext j
          fin_cases j <;> simp [X]
        rw [heq]
        exact complete_swap_last hstockR
    have hfloor (j : Agent) : v j (twoClanAnchors x y j) ≤ value v j (X j) := by
      by_cases hj0 : j = 0
      · subst j
        rw [X0]
        exact hRfloor
      by_cases hj1 : j = 1
      · subst j
        rw [X1]
        exact hpaidP
      by_cases hjr : j = r
      · subst j
        rw [Xr]
        exact hrfloor
      rw [Xother j hj0 hj1 hjr]
      have hpj : twoClanAnchors x y j = y := by
        fin_cases j <;> simp_all [twoClanAnchors]
      simp [value,hpj]
    have hblocks : ∀ j, X j = R ∨ X j = P ∨ X j = Y ∨ X j = {y} := by
      intro j
      by_cases hj0 : j = 0
      · exact Or.inl (by simpa [hj0] using X0)
      by_cases hj1 : j = 1
      · exact Or.inr (Or.inl (by simpa [hj1] using X1))
      by_cases hjr : j = r
      · exact Or.inr (Or.inr (Or.inl (by simpa [hjr] using Xr)))
      · exact Or.inr (Or.inr (Or.inr (Xother j hj0 hj1 hjr)))
    apply complete_three_packets_bare_by_budgets hn R P Y y X hcomplete hblocks
    · intro j g hg
      by_cases hj0 : j = 0
      · subst j
        rw [X0]
        exact value_erase_le v hn 0 R g hg
      · exact (hRhead j hj0 g hg).trans (hfloor j)
    · intro j g hg
      exact (small_bundle_head_le_favorite v hn j _ (hp j) P (by omega) g hg).trans (hfloor j)
    · intro j g hg
      by_cases hj0 : j = 0
      · subst j
        rw [X0]
        exact (value_erase_le v hn 0 Y g hg).trans
          (hYN.trans (value_subset_monotone hn 0 hWR))
      by_cases hj1 : j = 1
      · subst j
        rw [X1]
        simpa [budget] using hheads 1 (by simp [J]) g hg
      · have hh := hheads j (by simp [J,hj0]) g hg
        have hb : value v j (Y.erase g) ≤ v j (twoClanAnchors x y j) := by
          simpa [budget,hj1] using hh
        exact hb.trans (hfloor j)

end Pro22TwoClans

