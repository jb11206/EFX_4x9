import EFXFourThird.NoMarketsLift

/-! Exact common-strict-dominance terminal of the shared pure-atom proof at
21ec19824fc1bc2f7b8c2d1597c4aaee30ecfc24. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

/-- All literal at-most-three heads of p+S are bought by one greatest
atom and a pad which buys any two actual labels in S. -/
theorem padded_favorite_pays_insert_three_heads
    {v : Valuation} (hn : Nonnegative v) (i : Agent) (f u p : Good)
    (hf : Favorite v i f) (S : Finset Good) (hS : 2 ≤ S.card)
    (hcap : ∀ T : Finset Good, T ⊆ S → T.card = 2 → value v i T ≤ v i u)
    (H : Finset Good) (hH : H ⊆ insert p S) (hc : H.card ≤ 3) :
    value v i H ≤ v i f + v i u := by
  have shortCap (T : Finset Good) (hT : T ⊆ S) (htc : T.card ≤ 2) :
      value v i T ≤ v i u := by
    obtain ⟨K,hTK,hKS,hK⟩ := Finset.exists_subsuperset_card_eq hT htc hS
    exact (value_subset_monotone hn i hTK).trans (hcap K hKS hK)
  have erasePay (a : Good) (ha : a ∈ H) (hs : H.erase a ⊆ S) :
      value v i H ≤ v i f + v i u := by
    have htwo : (H.erase a).card ≤ 2 := by rw [Finset.card_erase_of_mem ha]; omega
    linarith [shortCap (H.erase a) hs htwo, value_erase v i a H ha, hf a]
  by_cases hpm : p ∈ H
  · apply erasePay p hpm
    intro a ha
    obtain ⟨han,haH⟩ := Finset.mem_erase.mp ha
    exact (Finset.mem_insert.mp (hH haH)).resolve_left han
  have hsubS : H ⊆ S := by
    intro t ht
    exact (Finset.mem_insert.mp (hH ht)).resolve_left (fun h => hpm (h ▸ ht))
  by_cases hs : H.card ≤ 2
  · exact (shortCap H hsubS hs).trans (le_add_of_nonneg_left (hn i f))
  · obtain ⟨t,ht⟩ := Finset.card_pos.mp (by omega : 0 < H.card)
    exact erasePay t ht ((Finset.erase_subset _ _).trans hsubS)

/-- The neither-market common-dominant residual case, including both
physical choices of which detached row receives the q-pad. -/
theorem three_anchors_neither_market_common_dominant
    {v : Valuation} (hn : Nonnegative v) (x y z p q d : Good)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hpq : p ≠ q)
    (hp : ∀ i, Favorite v i (threeAnchors x y z i))
    (hno : ¬ ∃ Q g, PairSeed v (threeAnchors x y z) Q g)
    (hpL : p ∈ threeTails x y z) (hqL : q ∈ threeTails x y z)
    (hpm : ∀ a ∈ threeTails x y z, v 1 a ≤ v 1 p)
    (hqm : ∀ a ∈ threeTails x y z \ ({p,q} : Finset Good), v 1 a ≤ v 1 q)
    (hpy : v 1 y ≤ v 1 p) (hpz : v 1 z ≤ v 1 p)
    (hAZ : ∀ a ∈ threeTails x y z \ ({p,q} : Finset Good), v 0 z + v 0 a ≤ v 0 x)
    (hCpeak : TailPeak v (threeTails x y z \ ({p,q} : Finset Good)) 2 d)
    (_hDpeak : TailPeak v (threeTails x y z \ ({p,q} : Finset Good)) 3 d)
    (hdomC : ∀ T : Finset Good, T ⊆ (threeTails x y z \ ({p,q} : Finset Good)).erase d →
      T.card = 2 → value v 2 T < v 2 d)
    (hdomD : ∀ T : Finset Good, T ⊆ (threeTails x y z \ ({p,q} : Finset Good)).erase d →
      T.card = 2 → value v 3 T < v 3 d) :
    HasCompleteEFX v := by
  classical
  let L := threeTails x y z
  let P : Finset Good := {p,q}
  let R := L \ P
  let S := R.erase d
  have hP : P ⊆ L := Finset.insert_subset_iff.mpr ⟨hpL,Finset.singleton_subset_iff.mpr hqL⟩
  have hcP : P.card = 2 := by simp [P,Finset.card_insert_of_notMem,hpq]
  have hcR : R.card = 4 := by rw [Finset.card_sdiff_of_subset hP,threeTails_card x y z hxy hxz hyz,hcP]
  have hdR : d ∈ R := hCpeak.1
  have hdL : d ∈ L := (Finset.mem_sdiff.mp hdR).1
  have hcS : S.card = 3 := by rw [Finset.card_erase_of_mem hdR,hcR]
  have hSR : S ⊆ R := Finset.erase_subset _ _
  have hSL : S ⊆ L := fun _ h => (Finset.mem_sdiff.mp (hSR h)).1
  have hdNe : d ≠ p ∧ d ≠ q := by simpa [P] using (Finset.mem_sdiff.mp hdR).2
  have pS : p ∉ S := fun h => (Finset.mem_sdiff.mp (hSR h)).2 (by simp [P])
  have qS : q ∉ S := fun h => (Finset.mem_sdiff.mp (hSR h)).2 (by simp [P])
  have favC : Favorite v 2 y := hp 2
  have favD : Favorite v 3 z := hp 3
  have high (u w : Good) (roles : (u = q ∧ w = d) ∨ (u = d ∧ w = q))
      (cCap : ∀ T : Finset Good, T ⊆ S → T.card = 2 → value v 2 T ≤ v 2 u)
      (dCap : ∀ T : Finset Good, T ⊆ S → T.card = 2 → value v 3 T ≤ v 3 w) :
      HasCompleteEFX v := by
    let W := insert p S
    let C : Finset Good := {y,u}
    let D : Finset Good := {z,w}
    have wL : W ⊆ L := Finset.insert_subset_iff.mpr ⟨hpL,hSL⟩
    have wC : W.card = 4 := by rw [Finset.card_insert_of_notMem pS,hcS]
    have qun : q ∉ W := by simp [W,hpq.symm,qS]
    have dun : d ∉ W := by simp [W,hdNe.1,S]
    have uL : u ∈ L := by rcases roles with h | h <;> rw [h.1] <;> assumption
    have wTail : w ∈ L := by rcases roles with h | h <;> rw [h.2] <;> assumption
    have un : u ∉ W := by rcases roles with h | h <;> rw [h.1] <;> assumption
    have wn : w ∉ W := by rcases roles with h | h <;> rw [h.2] <;> assumption
    have huw : u ≠ w := by
      rcases roles with h | h
      · rw [h.1,h.2]; exact hdNe.2.symm
      · rw [h.1,h.2]; exact hdNe.2
    have yu : y ≠ u := (threeTails_avoids uL).2.1.symm
    have zw : z ≠ w := (threeTails_avoids wTail).2.2.symm
    have cc : C.card = 2 := by simp [C,Finset.card_insert_of_notMem,yu]
    have dc : D.card = 2 := by simp [D,Finset.card_insert_of_notMem,zw]
    have stock : Complete (![({x} : Finset Good),W,C,D] : Agent → Finset Good) :=
      complete_three_anchor_layout hxy hxz hyz W {u} {w} wL
        (Finset.singleton_subset_iff.mpr uL) (Finset.singleton_subset_iff.mpr wTail)
        (by simp [un]) (by simp [wn]) (by simp [huw]) (by simp [wC])
    have Cprice : value v 2 C = v 2 y + v 2 u := value_physical_pair v 2 yu
    have Dprice : value v 3 D = v 3 z + v 3 w := value_physical_pair v 3 zw
    apply shared_quartet_cut hn x y z hp W C D wC cc dc stock
    · intro T hT hTc
      exact (three_anchors_shared_pure_pair_caps hn x y z hxy hxz hyz hno 0 (Or.inl rfl)
        T (hT.trans wL) hTc).le
    · intro t ht
      have hh : v 1 t ≤ v 1 p := by
        simp only [C,D,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at ht
        rcases ht with (h | h) | (h | h)
        · rw [h]; exact hpy
        · rw [h]; exact hpm u uL
        · rw [h]; exact hpz
        · rw [h]; exact hpm w wTail
      exact hh.trans (atom_le_whole_of_member hn 1 W (Finset.mem_insert_self p S))
    · rw [Cprice]; exact le_add_of_nonneg_right (hn 2 u)
    · rw [Dprice]; exact le_add_of_nonneg_right (hn 3 w)
    · intro T hT hTc
      rw [Cprice]
      exact padded_favorite_pays_insert_three_heads hn 2 y u p favC S (by rw [hcS]; decide)
        cCap T hT hTc
    · intro T hT hTc
      rw [Dprice]
      exact padded_favorite_pays_insert_three_heads hn 3 z w p favD S (by rw [hcS]; decide)
        dCap T hT hTc
  by_cases hCq : ∀ T : Finset Good, T ⊆ S → T.card = 2 → value v 2 T ≤ v 2 q
  · exact high q d (Or.inl ⟨rfl,rfl⟩) hCq (fun T hs hc => (hdomD T hs hc).le)
  by_cases hDq : ∀ T : Finset Good, T ⊆ S → T.card = 2 → value v 3 T ≤ v 3 q
  · exact high d q (Or.inr ⟨rfl,rfl⟩) (fun T hs hc => (hdomC T hs hc).le) hDq
  push Not at hCq hDq
  obtain ⟨TC,hTC,hTCc,hqC⟩ := hCq
  obtain ⟨TD,hTD,hTDc,hqD⟩ := hDq
  have hqB : v 2 q ≤ v 2 d := (hqC.trans (hdomC TC hTC hTCc)).le
  obtain ⟨t,ht,hDt⟩ := Finset.exists_min_image S (v 3) (Finset.card_pos.mp (by omega))
  let V := S.erase t
  have hcV : V.card = 2 := by rw [Finset.card_erase_of_mem ht,hcS]
  have hVR : V ⊆ R := (Finset.erase_subset _ _).trans hSR
  have hVL : V ⊆ L := fun _ h => (Finset.mem_sdiff.mp (hVR h)).1
  have htR : t ∈ R := hSR ht
  have htL : t ∈ L := hSL ht
  have htNe : t ≠ p ∧ t ≠ q := by simpa [P] using (Finset.mem_sdiff.mp htR).2
  have pV : p ∉ V := fun h => pS (Finset.mem_of_mem_erase h)
  have qV : q ∉ V := fun h => qS (Finset.mem_of_mem_erase h)
  have dV : d ∉ V := fun h => Finset.notMem_erase _ _ (Finset.mem_of_mem_erase h)
  have tV : t ∉ V := Finset.notMem_erase _ _
  have buyD := erase_min_majorizes_two hn 3 S hcS t ht hDt TD hTD hTDc.le
  have invD : v 3 p + v 3 q ≤ v 3 z + value v 3 V := by linarith [favD p]
  have htC : v 2 t ≤ v 2 d := hCpeak.2 t htR
  apply three_anchor_low_market_invoice hn x y z p q d t hxy hxz hyz hpq hp hno V hcV
    _ htNe.1 htNe.2 hdNe.1 hdNe.2 (Ne.symm (Finset.mem_erase.mp ht).1)
    pV qV dV tV hpm _ hpy hpz (fun a ha => hAZ a (hVR ha))
    (fun a ha => hCpeak.2 a (hVR ha)) _ (fun a ha => hDt a (Finset.mem_of_mem_erase ha)) invD
  · intro a ha
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with (h | h | h | h) | h
    · simpa [h] using hpL
    · simpa [h] using hqL
    · simpa [h] using hdL
    · simpa [h] using htL
    · exact hVL h
  · intro a ha
    simp only [Finset.mem_insert] at ha
    rcases ha with h | h | h
    · exact hqm a (h.symm ▸ hdR)
    · exact hqm a (h.symm ▸ htR)
    · exact hqm a (hVR h)
  · intro T hT hTc
    have capNonP (a : Good) (ha : a ∈ T) (han : a ≠ p) : v 2 a ≤ v 2 d := by
      have hb := hT ha
      simp only [Finset.mem_insert,Finset.mem_singleton] at hb
      rcases hb with h | h | h
      · rw [h]; exact htC
      · exact False.elim (han h)
      · rw [h]; exact hqB
    by_cases h : p ∈ T
    · have hC : (T.erase p).card = 1 := by rw [Finset.card_erase_of_mem h,hTc]
      obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hC
      have ham : a ∈ T.erase p := by simp [ha]
      have hprice := capNonP a (Finset.mem_of_mem_erase ham) (Finset.mem_erase.mp ham).1
      have hval := value_erase v 2 p T h
      rw [ha] at hval
      simp only [value,Finset.sum_singleton] at hval
      -- Keep the original whole value folded for the budget arithmetic.
      change value v 2 T = v 2 p + v 2 a at hval
      linarith [favC p]
    · exact two_atom_budgets 2 T hTc _ _ (fun a _ => favC a)
        (fun a ha => capNonP a ha (fun he => h (he ▸ ha)))

end EFXFourThird
