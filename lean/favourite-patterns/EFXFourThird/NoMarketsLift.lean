import EFXFourThird.TailPairSplit

/-! Lift the exact 2/2 tail split in the pinned no-market proof. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

/-- Two literal single-atom upper bounds, one for each physical budget. -/
theorem two_atom_budgets
    {v : Valuation} (i : Agent) (T : Finset Good) (hc : T.card = 2) (a b : ℝ)
    (ha : ∀ g ∈ T, v i g ≤ a) (hb : ∀ g ∈ T, v i g ≤ b) :
    value v i T ≤ a + b := by
  obtain ⟨g,h,hgh,hT⟩ := Finset.card_eq_two.mp hc
  rw [hT,value_physical_pair v i hgh]
  have hg : g ∈ T := by simp [hT]
  have hh : h ∈ T := by simp [hT]
  exact add_le_add (ha g hg) (hb h hh)

/-- The exact twelve resulting rival head types are covered by pure caps,
unmarked-anchor caps, and the literal 2/2 tail split. -/
theorem three_anchors_neither_market_tail_lift
    {v : Valuation} (hn : Nonnegative v) (x y z p q : Good)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hpq : p ≠ q)
    (hp : ∀ i, Favorite v i (threeAnchors x y z i))
    (hno : ¬ ∃ Q g, PairSeed v (threeAnchors x y z) Q g)
    (hpL : p ∈ threeTails x y z) (hqL : q ∈ threeTails x y z)
    (hqm : ∀ a ∈ threeTails x y z \ ({p,q} : Finset Good), v 1 a ≤ v 1 q)
    (hpqPrice : v 1 q ≤ v 1 p) (hpy : v 1 y ≤ v 1 p) (hpz : v 1 z ≤ v 1 p)
    (hAY : ∀ a ∈ threeTails x y z \ ({p,q} : Finset Good), v 0 y + v 0 a ≤ v 0 x)
    (hAZ : ∀ a ∈ threeTails x y z \ ({p,q} : Finset Good), v 0 z + v 0 a ≤ v 0 x)
    (U V : Finset Good) (hcut : TailPairSplit v (threeTails x y z \ ({p,q} : Finset Good)) U V) :
    HasCompleteEFX v := by
  classical
  let L := threeTails x y z
  let P : Finset Good := {p,q}
  let R := L \ P
  let C := insert y U
  let D := insert z V
  let X : Agent → Finset Good := ![{x},P,C,D]
  have hP : P ⊆ L := Finset.insert_subset_iff.mpr ⟨hpL,Finset.singleton_subset_iff.mpr hqL⟩
  have hPc : P.card = 2 := by simp [P,Finset.card_insert_of_notMem,hpq]
  have hUR : U ⊆ R := hcut.stock.left_subset
  have hVR : V ⊆ R := hcut.stock.right_subset
  have hUL : U ⊆ L := fun _ h => (Finset.mem_sdiff.mp (hUR h)).1
  have hVL : V ⊆ L := fun _ h => (Finset.mem_sdiff.mp (hVR h)).1
  have hPU : Disjoint P U := Finset.disjoint_left.mpr
    (fun {_} hp hu => (Finset.mem_sdiff.mp (hUR hu)).2 hp)
  have hPV : Disjoint P V := Finset.disjoint_left.mpr
    (fun {_} hp hv => (Finset.mem_sdiff.mp (hVR hv)).2 hp)
  have hYn : y ∉ U := fun h => (threeTails_avoids (hUL h)).2.1 rfl
  have hZn : z ∉ V := fun h => (threeTails_avoids (hVL h)).2.2 rfl
  have recB : value v 1 P = v 1 p + v 1 q := value_physical_pair v 1 hpq
  have recC : value v 2 C = v 2 y + value v 2 U := value_insert v 2 y U hYn
  have recD : value v 3 D = v 3 z + value v 3 V := value_insert v 3 z V hZn
  have fA : Favorite v 0 x := hp 0
  have fC : Favorite v 2 y := hp 2
  have fD : Favorite v 3 z := hp 3
  have capA (T : Finset Good) (hT : T ⊆ L) (hc : T.card = 2) :
      value v 0 T ≤ v 0 x :=
    (three_anchors_shared_pure_pair_caps hn x y z hxy hxz hyz hno 0 (Or.inl rfl) T hT hc).le
  have capB (T : Finset Good) (hT : T ⊆ R) (hc : T.card = 2) :
      value v 1 T ≤ value v 1 P := by
    rw [recB]
    exact two_atom_budgets 1 T hc _ _ (fun a ha => (hqm a (hT ha)).trans hpqPrice)
      (fun a ha => hqm a (hT ha))
  have guardsC (a : Good) (ha : a ∈ C) (i : Agent) :
      value v i (C.erase a) ≤ value v i (X i) := by
    fin_cases i
    · change value v 0 (C.erase a) ≤ value v 0 ({x} : Finset Good)
      rw [show value v 0 ({x} : Finset Good) = v 0 x by simp [value]]
      exact literal_insert_pair_heads 0 U y (v 0 x) hcut.card_left hYn
        (capA U hUL hcut.card_left) (fun b hb => hAY b (hUR hb)) a ha
    · exact literal_insert_pair_heads 1 U y (value v 1 P) hcut.card_left hYn
        (capB U hUR hcut.card_left) (fun b hb => by rw [recB]; linarith [hpy,hqm b (hUR hb)]) a ha
    · exact value_erase_le v hn 2 C a ha
    · change value v 3 (C.erase a) ≤ value v 3 D
      rw [recD]
      exact literal_insert_pair_heads 3 U y _ hcut.card_left hYn
        (two_atom_budgets 3 U hcut.card_left _ _ (fun b _ => fD b) hcut.cap_right)
        (fun b hb => add_le_add (fD y) (hcut.cap_right b hb)) a ha
  have guardsD (a : Good) (ha : a ∈ D) (i : Agent) :
      value v i (D.erase a) ≤ value v i (X i) := by
    fin_cases i
    · change value v 0 (D.erase a) ≤ value v 0 ({x} : Finset Good)
      rw [show value v 0 ({x} : Finset Good) = v 0 x by simp [value]]
      exact literal_insert_pair_heads 0 V z (v 0 x) hcut.card_right hZn
        (capA V hVL hcut.card_right) (fun b hb => hAZ b (hVR hb)) a ha
    · exact literal_insert_pair_heads 1 V z (value v 1 P) hcut.card_right hZn
        (capB V hVR hcut.card_right) (fun b hb => by rw [recB]; linarith [hpz,hqm b (hVR hb)]) a ha
    · change value v 2 (D.erase a) ≤ value v 2 C
      rw [recC]
      exact literal_insert_pair_heads 2 V z _ hcut.card_right hZn
        (two_atom_budgets 2 V hcut.card_right _ _ (fun b _ => fC b) hcut.cap_left)
        (fun b hb => add_le_add (fC z) (hcut.cap_left b hb)) a ha
    · exact value_erase_le v hn 3 D a ha
  have stock : Complete X := complete_three_anchor_layout hxy hxz hyz P U V hP hUL hVL
    hPU hPV hcut.stock.disjoint (by rw [hPc,hcut.card_left,hcut.card_right])
  refine ⟨X,stock,?_⟩
  intro i j a ha
  fin_cases j
  · have he : a = x := by simpa [X] using ha
    subst a
    simpa [X] using value_nonnegative v hn i (X i)
  · fin_cases i
    · have hh := small_bundle_head_le_favorite v hn 0 x fA P hPc.le a ha
      simpa [X,value] using hh
    · exact value_erase_le v hn 1 P a ha
    · change value v 2 (P.erase a) ≤ value v 2 C
      rw [recC]
      exact (small_bundle_head_le_favorite v hn 2 y fC P hPc.le a ha).trans
        (le_add_of_nonneg_right (value_nonnegative v hn 2 U))
    · change value v 3 (P.erase a) ≤ value v 3 D
      rw [recD]
      exact (small_bundle_head_le_favorite v hn 3 z fD P hPc.le a ha).trans
        (le_add_of_nonneg_right (value_nonnegative v hn 3 V))
  · exact guardsC a ha i
  · exact guardsD a ha i

end EFXFourThird
