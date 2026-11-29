import EFXFourThird.ThreeLayout

/-! The shared pure-atom low invoice, used in both the exactly-one-market
and the neither-market/common-dominance branches of the pinned proof. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

/-- The exact physical allocation x, P+t, y+r, z+V from the pinned proof.
The premise Ccap allows either a paid market or the later direct dominance
budget to discharge the three actual heads of P+t at the C row. -/
theorem three_anchor_low_market_invoice
    {v : Valuation} (hn : Nonnegative v) (x y z p q r t : Good)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hpq : p ≠ q)
    (hp : ∀ i, Favorite v i (threeAnchors x y z i))
    (hno : ¬ ∃ Q g, PairSeed v (threeAnchors x y z) Q g)
    (V : Finset Good) (hVc : V.card = 2)
    (hL : ∀ a ∈ ({p,q,r,t} : Finset Good) ∪ V, a ∈ threeTails x y z)
    (htp : t ≠ p) (htq : t ≠ q)
    (hrp : r ≠ p) (hrq : r ≠ q) (hrt : r ≠ t)
    (hpV : p ∉ V) (hqV : q ∉ V) (hrV : r ∉ V) (htV : t ∉ V)
    (hBMax : ∀ a ∈ threeTails x y z, v 1 a ≤ v 1 p)
    (hBsecond : ∀ a ∈ insert r (insert t V), v 1 a ≤ v 1 q)
    (hBy : v 1 y ≤ v 1 p) (hBz : v 1 z ≤ v 1 p)
    (hAmixed : ∀ a ∈ V, v 0 z + v 0 a ≤ v 0 x)
    (hCpad : ∀ a ∈ V, v 2 a ≤ v 2 r)
    (hCcap : ∀ H : Finset Good, H ⊆ ({t,p,q} : Finset Good) → H.card = 2 →
      value v 2 H ≤ v 2 y + v 2 r)
    (hDpad : ∀ a ∈ V, v 3 t ≤ v 3 a)
    (hInvoice : v 3 p + v 3 q ≤ v 3 z + value v 3 V) :
    HasCompleteEFX v := by
  classical
  let P : Finset Good := {p,q}
  let B : Finset Good := insert t P
  let C : Finset Good := {y,r}
  let D : Finset Good := insert z V
  let X : Agent → Finset Good := ![{x},B,C,D]
  have hBsub : B ⊆ threeTails x y z := by
    intro a ha
    apply hL a
    change a ∈ ({t,p,q} : Finset Good) at ha
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at ha ⊢
    tauto
  have hrL : r ∈ threeTails x y z := hL r (by simp)
  have hVL : V ⊆ threeTails x y z := fun a ha => hL a (Finset.mem_union_right _ ha)
  have hPcard : P.card = 2 := by simp [P,Finset.card_insert_of_notMem,hpq]
  have htP : t ∉ P := by simp [P,htp,htq]
  have hBcard : B.card = 3 := by rw [Finset.card_insert_of_notMem htP,hPcard]
  have hCB : Disjoint B ({r} : Finset Good) := by simp [B,P,hrt,hrp,hrq]
  have hBV : Disjoint B V := by simp [B,P,Finset.disjoint_insert_left,hpV,hqV,htV]
  have hCV : Disjoint ({r} : Finset Good) V := by simp [hrV]
  have hYdif : y ≠ r := (threeTails_avoids hrL).2.1.symm
  have hZV : z ∉ V := fun h => (threeTails_avoids (hVL h)).2.2 rfl
  have hCcard : C.card = 2 := by simp [C,Finset.card_insert_of_notMem,hYdif]
  have receipt (i : Agent) : value v i P = v i p + v i q := value_physical_pair v i hpq
  have hBbank : v 1 p + v 1 q ≤ value v 1 B := by
    rw [← receipt 1]
    exact value_subset_monotone hn 1 (Finset.subset_insert _ _)
  have hCbank : value v 2 C = v 2 y + v 2 r := value_physical_pair v 2 hYdif
  have hDbank : value v 3 D = v 3 z + value v 3 V := value_insert v 3 z V hZV
  have favorite0 : Favorite v 0 x := hp 0
  have favorite2 : Favorite v 2 y := hp 2
  have favorite3 : Favorite v 3 z := hp 3
  have pairCapA (W : Finset Good) (hWL : W ⊆ threeTails x y z) (hc : W.card = 2) :
      value v 0 W ≤ v 0 x :=
    (three_anchors_shared_pure_pair_caps hn x y z hxy hxz hyz hno 0 (Or.inl rfl) W hWL hc).le
  have VBoundOne (i : Agent) (price : ℝ) (hprice : ∀ a ∈ V, v i a ≤ price) :
      value v i V ≤ price + price := by
    calc
      value v i V ≤ ∑ _a ∈ V, price := Finset.sum_le_sum hprice
      _ = price + price := by simp [hVc,two_mul]
  have tCost : v 3 t ≤ value v 3 V := by
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (by rw [hVc]; decide)
    have hau : value v 3 ({a} : Finset Good) ≤ value v 3 V :=
      value_subset_monotone hn 3 (Finset.singleton_subset_iff.mpr ha)
    have hb : v 3 a ≤ value v 3 V := by simpa [value] using hau
    exact (hDpad a ha).trans hb
  have fundingB (a : Good) (ha : v 1 a ≤ v 1 p) : v 1 a ≤ value v 1 B := by
    exact ha.trans ((le_add_of_nonneg_right (hn 1 q)).trans hBbank)
  have headB (a : Good) (ha : a ∈ B) (i : Agent) :
      value v i (B.erase a) ≤ value v i (X i) := by
    have hc : (B.erase a).card = 2 := by rw [Finset.card_erase_of_mem ha,hBcard]
    fin_cases i
    · have h := pairCapA (B.erase a) ((Finset.erase_subset _ _).trans hBsub) hc
      simpa [X,value] using h
    · exact value_erase_le v hn 1 B a ha
    · change value v 2 (B.erase a) ≤ value v 2 C
      rw [hCbank]
      exact hCcap (B.erase a) (Finset.erase_subset _ _) hc
    · change value v 3 (B.erase a) ≤ value v 3 D
      rw [hDbank]
      apply literal_insert_pair_heads 3 P t (v 3 z + value v 3 V) hPcard htP _ _ a ha
      · rw [receipt 3]
        exact hInvoice
      · intro b hb
        linarith [favorite3 b,tCost]
  have headC (a : Good) (ha : a ∈ C) (i : Agent) :
      value v i (C.erase a) ≤ value v i (X i) := by
    fin_cases i
    · have hh := small_bundle_head_le_favorite v hn 0 x favorite0 C hCcard.le a ha
      simpa [X,value] using hh
    · have hc : (C.erase a).card = 1 := by rw [Finset.card_erase_of_mem ha,hCcard]
      obtain ⟨b,hb⟩ := Finset.card_eq_one.mp hc
      have hbm : b ∈ C := Finset.mem_of_mem_erase (show b ∈ C.erase a by simp [hb])
      have hprice : v 1 b ≤ v 1 p := by
        rcases Finset.mem_insert.mp hbm with h | h
        · rw [h]; exact hBy
        · rw [Finset.mem_singleton.mp h]; exact hBMax r hrL
      rw [hb]
      simpa [X,value] using fundingB b hprice
    · exact value_erase_le v hn 2 C a ha
    · have hh := small_bundle_head_le_favorite v hn 3 z favorite3 C hCcard.le a ha
      change value v 3 (C.erase a) ≤ value v 3 D
      rw [hDbank]
      exact hh.trans (le_add_of_nonneg_right (value_nonnegative v hn 3 V))
  have headD (a : Good) (ha : a ∈ D) (i : Agent) :
      value v i (D.erase a) ≤ value v i (X i) := by
    fin_cases i
    · change value v 0 (D.erase a) ≤ value v 0 ({x} : Finset Good)
      rw [show value v 0 ({x} : Finset Good) = v 0 x by simp [value]]
      exact literal_insert_pair_heads 0 V z (v 0 x) hVc hZV (pairCapA V hVL hVc) hAmixed a ha
    · have hV := VBoundOne 1 (v 1 q) (fun b hb => hBsecond b (by simp [hb]))
      have hqprice := hBMax q (hL q (by simp))
      have buy : value v 1 V ≤ value v 1 B := by linarith
      have mix (b : Good) (hb : b ∈ V) : v 1 z + v 1 b ≤ value v 1 B := by
        linarith [hBsecond b (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hb))]
      exact literal_insert_pair_heads 1 V z (value v 1 B) hVc hZV buy mix a ha
    · have hV := VBoundOne 2 (v 2 r) hCpad
      have buy : value v 2 V ≤ value v 2 C := by linarith [favorite2 r]
      have mix (b : Good) (hb : b ∈ V) : v 2 z + v 2 b ≤ value v 2 C := by
        linarith [favorite2 z,hCpad b hb]
      exact literal_insert_pair_heads 2 V z (value v 2 C) hVc hZV buy mix a ha
    · exact value_erase_le v hn 3 D a ha
  have hStock : Complete X := complete_three_anchor_layout hxy hxz hyz B {r} V hBsub
    (Finset.singleton_subset_iff.mpr hrL) hVL hCB hBV hCV (by simp [hBcard,hVc])
  refine ⟨X,hStock,?_⟩
  intro i j a ha
  fin_cases j
  · have he : a = x := by simpa [X] using ha
    subst a
    simpa [X] using value_nonnegative v hn i (X i)
  · exact headB a ha i
  · exact headC a ha i
  · exact headD a ha i

end EFXFourThird
