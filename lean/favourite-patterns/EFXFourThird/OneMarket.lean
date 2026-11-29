import EFXFourThird.LowMarketInvoice

/-! The exactly-one-market branch of three-anchors-shared-pure-atom-complete.md. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

/-- Omitting the cheapest of three physical goods gives a pair that pays
every subset of that stock of size at most two, also when prices tie. -/
theorem erase_min_majorizes_two
    {v : Valuation} (hn : Nonnegative v) (i : Agent)
    (S : Finset Good) (hS : S.card = 3) (t : Good) (ht : t ∈ S)
    (htmin : ∀ a ∈ S, v i t ≤ v i a)
    (W : Finset Good) (hW : W ⊆ S) (hWc : W.card ≤ 2) :
    value v i W ≤ value v i (S.erase t) := by
  let V := S.erase t
  by_cases htW : t ∈ W
  · have hv : V.card = 2 := by rw [Finset.card_erase_of_mem ht,hS]
    have hw : (W.erase t).card < V.card := by rw [Finset.card_erase_of_mem htW,hv]; omega
    obtain ⟨a,ha,hna⟩ := Finset.exists_mem_notMem_of_card_lt_card hw
    have hin : insert a (W.erase t) ⊆ V := by
      apply Finset.insert_subset_iff.mpr
      refine ⟨ha,?_⟩
      intro b hb
      obtain ⟨hbne,hbW⟩ := Finset.mem_erase.mp hb
      exact Finset.mem_erase.mpr ⟨hbne,hW hbW⟩
    have hc := value_subset_monotone hn i hin
    rw [value_insert _ _ _ _ hna] at hc
    linarith [value_erase v i t W htW,htmin a (Finset.mem_of_mem_erase ha)]
  · apply value_subset_monotone hn i
    intro a ha
    exact Finset.mem_erase.mpr ⟨fun h => htW (h ▸ ha),hW ha⟩

/-- One market meets the four residual tails (at C); the opposite market
does not meet them at A. This is the exact pair-invoice fork. The omitted
weaker condition at B is unnecessary because the top pure atom pays z. -/
theorem three_anchors_exactly_one_market
    {v : Valuation} (hn : Nonnegative v) (x y z p q : Good)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hpq : p ≠ q)
    (hp : ∀ i, Favorite v i (threeAnchors x y z i))
    (hno : ¬ ∃ Q g, PairSeed v (threeAnchors x y z) Q g)
    (hpL : p ∈ threeTails x y z) (hqL : q ∈ threeTails x y z)
    (hpm : ∀ a ∈ threeTails x y z, v 1 a ≤ v 1 p)
    (hqm : ∀ a ∈ threeTails x y z \ ({p,q} : Finset Good), v 1 a ≤ v 1 q)
    (hpy : v 1 y ≤ v 1 p) (hpz : v 1 z ≤ v 1 p)
    {a : Agent} (ha : a = 0 ∨ a = 1)
    {m : Good} (hm : m ∈ threeTails x y z \ ({p,q} : Finset Good))
    (hmarket : v a x ≤ v a y + v a m)
    (hother : ∀ t ∈ threeTails x y z \ ({p,q} : Finset Good), v 0 z + v 0 t ≤ v 0 x) :
    HasCompleteEFX v := by
  classical
  let L := threeTails x y z
  let P : Finset Good := {p,q}
  let R := L \ P
  have hP : P ⊆ L := Finset.insert_subset_iff.mpr ⟨hpL,Finset.singleton_subset_iff.mpr hqL⟩
  have hcP : P.card = 2 := by simp [P,Finset.card_insert_of_notMem,hpq]
  have hcR : R.card = 4 := by
    rw [Finset.card_sdiff_of_subset hP,threeTails_card x y z hxy hxz hyz,hcP]
  obtain ⟨r,hr,hCr⟩ := Finset.exists_max_image R (v 2) (Finset.card_pos.mp (by omega))
  let S := R.erase r
  have hcS : S.card = 3 := by rw [Finset.card_erase_of_mem hr,hcR]
  obtain ⟨t,ht,hDt⟩ := Finset.exists_min_image S (v 3) (Finset.card_pos.mp (by omega))
  let V := S.erase t
  have hcV : V.card = 2 := by rw [Finset.card_erase_of_mem ht,hcS]
  have hSR : S ⊆ R := Finset.erase_subset _ _
  have hVR : V ⊆ R := (Finset.erase_subset _ _).trans hSR
  have hrL := (Finset.mem_sdiff.mp hr).1
  have tR := hSR ht
  have htL := (Finset.mem_sdiff.mp tR).1
  have V_L : V ⊆ L := fun _ h => (Finset.mem_sdiff.mp (hVR h)).1
  have S_L : S ⊆ L := fun _ h => (Finset.mem_sdiff.mp (hSR h)).1
  have rne : r ≠ p ∧ r ≠ q := by simpa [P] using (Finset.mem_sdiff.mp hr).2
  have tne : t ≠ p ∧ t ≠ q := by simpa [P] using (Finset.mem_sdiff.mp tR).2
  have pV : p ∉ V := fun hm => (Finset.mem_sdiff.mp (hVR hm)).2 (by simp [P])
  have qV : q ∉ V := fun hm => (Finset.mem_sdiff.mp (hVR hm)).2 (by simp [P])
  have noR : r ∉ S := Finset.notMem_erase _ _
  have rV : r ∉ V := fun h => noR (Finset.mem_of_mem_erase h)
  have tV : t ∉ V := Finset.notMem_erase _ _
  by_cases hInv : v 3 p + v 3 q ≤ v 3 z + value v 3 V
  · apply three_anchor_low_market_invoice hn x y z p q r t hxy hxz hyz hpq hp hno V hcV
      _ tne.1 tne.2 rne.1 rne.2 (Ne.symm (Finset.mem_erase.mp ht).1) pV qV rV tV
      hpm _ hpy hpz (fun u hu => hother u (hVR hu))
      (fun u hu => hCr u (hVR hu)) _ (fun u hu => hDt u (Finset.mem_of_mem_erase hu)) hInv
    · intro u hu
      simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hu
      rcases hu with (h | h | h | h) | h
      · simpa [h] using hpL
      · simpa [h] using hqL
      · simpa [h] using hrL
      · simpa [h] using htL
      · exact V_L h
    · intro u hu
      simp only [Finset.mem_insert] at hu
      rcases hu with h | h | h
      · exact hqm u (h.symm ▸ hr)
      · exact hqm u (h.symm ▸ tR)
      · exact hqm u (hVR h)
    · intro H hSub hCard
      have hHL : H ⊆ L := by
        intro u hu
        have hh := hSub hu
        simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with h | h | h
        · exact h.symm ▸ htL
        · exact h.symm ▸ hpL
        · exact h.symm ▸ hqL
      exact three_anchors_market_pad_guard hn x y z hxy hxz hyz hno ha (Or.inl rfl)
        (hp 2) r m (Finset.mem_sdiff.mp hm).1 hmarket R H hm hHL (by omega)
        (fun h => by omega) (fun u _ hu => hCr u hu)
  · have favD : Favorite v 3 z := hp 3
    have hVlow : value v 3 V < v 3 q := by linarith [favD p]
    have pS : p ∉ S := fun h => (Finset.mem_sdiff.mp (hSR h)).2 (by simp [P])
    have qS : q ∉ S := fun h => (Finset.mem_sdiff.mp (hSR h)).2 (by simp [P])
    let W := insert p S
    let C : Finset Good := {y,r}
    let D : Finset Good := {z,q}
    have wL : W ⊆ L := Finset.insert_subset_iff.mpr ⟨hpL,S_L⟩
    have hWc : W.card = 4 := by rw [Finset.card_insert_of_notMem pS,hcS]
    have yNeR : y ≠ r := (threeTails_avoids hrL).2.1.symm
    have zNeQ : z ≠ q := (threeTails_avoids hqL).2.2.symm
    have hCc : C.card = 2 := by simp [C,Finset.card_insert_of_notMem,yNeR]
    have hDc : D.card = 2 := by simp [D,Finset.card_insert_of_notMem,zNeQ]
    have disR : Disjoint W ({r} : Finset Good) := by simp [W,rne.1,noR]
    have disQ : Disjoint W ({q} : Finset Good) := by simp [W,hpq.symm,qS]
    have disRQ : Disjoint ({r} : Finset Good) {q} := by simp [rne.2]
    have hStock : Complete (![({x} : Finset Good),W,C,D] : Agent → Finset Good) :=
      complete_three_anchor_layout hxy hxz hyz W {r} {q} wL
        (Finset.singleton_subset_iff.mpr hrL) (Finset.singleton_subset_iff.mpr hqL)
        disR disQ disRQ (by simp [hWc])
    have cprice : value v 2 C = v 2 y + v 2 r := value_physical_pair v 2 yNeR
    have dprice : value v 3 D = v 3 z + v 3 q := value_physical_pair v 3 zNeQ
    have vmax : ∀ H : Finset Good, H ⊆ S → H.card ≤ 2 → value v 3 H ≤ value v 3 V :=
      fun H hi hj => erase_min_majorizes_two hn 3 S hcS t ht hDt H hi hj
    apply shared_quartet_cut hn x y z hp W C D hWc hCc hDc hStock
    · intro H hSub hCard
      exact (three_anchors_shared_pure_pair_caps hn x y z hxy hxz hyz hno 0 (Or.inl rfl)
        H (hSub.trans wL) hCard).le
    · intro u hu
      have hpPay : v 1 p ≤ value v 1 W := by
        simpa [value] using value_subset_monotone hn 1
          (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self p S))
      have hUp : v 1 u ≤ v 1 p := by
        simp only [C,D,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hu
        rcases hu with (h | h) | (h | h)
        · simpa [h] using hpy
        · rw [h]; exact hpm r hrL
        · simpa [h] using hpz
        · rw [h]; exact hpm q hqL
      exact hUp.trans hpPay
    · rw [cprice]; exact le_add_of_nonneg_right (hn 2 r)
    · rw [dprice]; exact le_add_of_nonneg_right (hn 3 q)
    · intro H hSub hCard
      rw [cprice]
      apply three_anchors_market_pad_guard hn x y z hxy hxz hyz hno ha (Or.inl rfl)
        (hp 2) r m (Finset.mem_sdiff.mp hm).1 hmarket R H hm (hSub.trans wL) hCard
      · intro hc
        by_contra! he
        have hHsingle : H ⊆ ({p} : Finset Good) := by
          intro b hb
          rcases Finset.mem_insert.mp (hSub hb) with hh | hh
          · exact Finset.mem_singleton.mpr hh
          · exact False.elim (he b hb (hSR hh))
        have hCa := Finset.card_le_card hHsingle
        simp [hc] at hCa
      · intro u hu hUR
        exact hCr u hUR
    · intro H hSub hCard
      rw [dprice]
      by_cases he : p ∈ H
      · have hHS : H.erase p ⊆ S := by
          intro b hb
          obtain ⟨ne,hbH⟩ := Finset.mem_erase.mp hb
          exact (Finset.mem_insert.mp (hSub hbH)).resolve_left ne
        have hC : (H.erase p).card ≤ 2 := by rw [Finset.card_erase_of_mem he]; omega
        have hBudget := vmax (H.erase p) hHS hC
        linarith [value_erase v 3 p H he,favD p]
      · have subS : H ⊆ S := by
          intro b hb
          exact (Finset.mem_insert.mp (hSub hb)).resolve_left (fun h => he (h ▸ hb))
        have gold := value_subset_monotone hn 3 subS
        linarith [value_erase v 3 t S ht,favD t]

end EFXFourThird
