import Pro211HigherCap.OpposedRaw

/-!
# Complete opposed-maxima two-cheap recut

This ports three-anchors-weak-d-ordinary-cheap-pair-complete.md at the
pinned third-method hand-proof commit. Both actual B tariff types, both
literal A crops and the final native-triple recut are proved here.
No unfinished endpoint is a parameter. UNCHECKED Lean 4.36.0 source.
-/

namespace Pro211HigherCap
open EFXFourThird EFXThirdMethod.Foundation

/-- Exact physical initial arrangement for the two-cheap trial. -/
theorem opposed_cheap_initial_layout
    {v : Valuation} {x y z p q a g e f : Good}
    (h : HigherCapNative v x y z p q)
    (outside : ScalarStock (higherOutside x y z p q)
      ({a,g} : Finset Good) ({e,f} : Finset Good))
    (ag : a ≠ g) (ef : e ≠ f) :
    Complete (![{x},insert y ({e,f} : Finset Good),{z,a},
      insert g ({p,q} : Finset Good)] : Agent → Finset Good) := by
  classical
  let L := threeTails x y z
  let P : Finset Good := {p,q}
  let U : Finset Good := {e,f}
  let N := insert g P
  have aS : a ∈ higherOutside x y z p q := outside.left_subset (by simp)
  have gS : g ∈ higherOutside x y z p q := outside.left_subset (by simp)
  have aL : a ∈ L := (Finset.mem_sdiff.mp aS).1
  have gL : g ∈ L := (Finset.mem_sdiff.mp gS).1
  have aNoP : a ∉ P := (Finset.mem_sdiff.mp aS).2
  have gNoP : g ∉ P := (Finset.mem_sdiff.mp gS).2
  have uSub : U ⊆ L := fun t ht =>
    (Finset.mem_sdiff.mp (outside.right_subset ht)).1
  have aNoU : a ∉ U := Finset.disjoint_left.mp outside.disjoint (by simp)
  have gNoU : g ∉ U := Finset.disjoint_left.mp outside.disjoint (by simp)
  have nSub : N ⊆ L := by
    intro t ht
    rcases Finset.mem_insert.mp ht with he | hp
    · rw [he]
      exact gL
    · exact h.topD.pair_subset hp
  have nCard : N.card = 3 := by
    rw [Finset.card_insert_of_notMem gNoP,h.topD.pair_size]
  have uCard : U.card = 2 := by simp [U,Finset.card_insert_of_notMem,ef]
  have nu : Disjoint N U := by
    apply Finset.disjoint_left.mpr
    intro t ht hu
    rcases Finset.mem_insert.mp ht with he | hp
    · exact gNoU (he ▸ hu)
    · exact (Finset.mem_sdiff.mp (outside.right_subset hu)).2 hp
  have na : Disjoint N ({a} : Finset Good) := by
    apply Finset.disjoint_left.mpr
    intro t ht ha
    have ta : t = a := Finset.mem_singleton.mp ha
    subst t
    rcases Finset.mem_insert.mp ht with he | hp
    · exact ag he
    · exact aNoP hp
  have ua : Disjoint U ({a} : Finset Good) :=
    (Finset.disjoint_singleton_left.mpr aNoU).symm
  have stock : Complete (![{x},N,insert y U,{z,a}] : Agent → Finset Good) := by
    apply complete_three_anchor_layout h.ctx.xy h.ctx.xz h.ctx.yz N U
      ({a} : Finset Good) nSub uSub (Finset.singleton_subset_iff.mpr aL) nu na ua
    rw [nCard,uCard]
    simp
  apply complete_permute_packets stock
    ((Equiv.swap (1 : Agent) 2).trans (Equiv.swap (1 : Agent) 3))
  intro i
  fin_cases i <;> rfl

/-- Spend an actual y+one debt at A, leaving the pure D triple unchanged.
No D mixed-head or B tariff hypothesis is used in this crop. -/
theorem higher_cap_y_pair_A_crop
    {v : Valuation} {x y z p q : Good}
    (h : HigherCapNative v x y z p q)
    (U C N : Finset Good)
    (physical : Complete (![{x},insert y U,C,N] : Agent → Finset Good))
    (uSub : U ⊆ threeTails x y z) (uCard : U.card = 2)
    (cSmall : C.card ≤ 2) (cFloor : v 2 y ≤ value v 2 C)
    (nSub : N ⊆ threeTails x y z) (nCard : N.card = 3)
    (dFloor : v 3 z ≤ value v 3 N)
    {j : Good} (hj : j ∈ U) (debt : v 0 x < v 0 y + v 0 j) :
    HasCompleteEFX v := by
  classical
  let M := insert y U
  have one : (U.erase j).card = 1 := by
    rw [Finset.card_erase_of_mem hj,uCard]
  obtain ⟨k,hkEq⟩ := Finset.card_eq_one.mp one
  have hk : k ∈ U.erase j := by rw [hkEq]; simp
  have kU : k ∈ U := Finset.mem_of_mem_erase hk
  have jk : j ≠ k := (Finset.mem_erase.mp hk).1.symm
  have uEq : U = ({j,k} : Finset Good) := by
    calc
      U = insert j (U.erase j) := (Finset.insert_erase hj).symm
      _ = {j,k} := by rw [hkEq]
  have jL := uSub hj
  have kL := uSub kU
  have yj : y ≠ j := (threeTails_avoids jL).2.1.symm
  have yk : y ≠ k := (threeTails_avoids kL).2.1.symm
  have jx : j ≠ x := (threeTails_avoids jL).1
  have xk : x ≠ k := (threeTails_avoids kL).1.symm
  have xNoM : x ∉ M := by
    intro hx
    rcases Finset.mem_insert.mp hx with he | ht
    · exact h.ctx.xy he
    · exact (threeTails_avoids (uSub ht)).1 rfl
  have oldStock : ScalarStock (insert x M) ({x} : Finset Good) M :=
    ⟨Finset.disjoint_singleton_left.mpr xNoM,by simp⟩
  have newStock : ScalarStock (insert x M)
      ({y,j} : Finset Good) ({x,k} : Finset Good) := by
    constructor
    · apply Finset.disjoint_left.mpr
      intro t ht hu
      simp only [Finset.mem_insert,Finset.mem_singleton] at ht hu
      rcases ht with rfl | rfl
      · exact hu.elim h.ctx.xy.symm yk
      · exact hu.elim jx jk
    · change ({y,j} : Finset Good) ∪ ({x,k} : Finset Good) = insert x (insert y U)
      rw [uEq]
      ext t
      simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
      tauto
  have cropPhysical : Complete (![{y,j},{x,k},C,N] : Agent → Finset Good) :=
    complete_recut_first_two physical oldStock newStock
  apply higher_cap_three_pairs_pure_triple h {y,j} {x,k} C N cropPhysical
    (by simp [Finset.card_insert_of_notMem,yj])
    (by simp [Finset.card_insert_of_notMem,xk]) cSmall nSub nCard
  · rw [value_physical_pair v 0 yj]
    exact debt.le
  · rw [value_physical_pair v 1 xk]
    exact le_add_of_nonneg_right (h.ctx.nonnegative 1 k)
  · exact cFloor
  · exact dFloor

/-- The last actual B tariff: P+f is dearer than y+g and raw P buys y+e.
The invariant tariff layout then completes without any raw-P maximum
condition, C-gap condition, or B price-order inference on native P. -/
theorem opposed_above_y_g_tariff_complete
    {v : Valuation} {x y z p q a g e f : Good}
    (h : HigherCapNative v x y z p q)
    (outside : ScalarStock (higherOutside x y z p q)
      ({a,f} : Finset Good) ({g,e} : Finset Good))
    (af : a ≠ f) (ge : g ≠ e)
    (aMaxC : ∀ t ∈ higherOutside x y z p q, v 2 t ≤ v 2 a)
    (fundedG : higherDelta v z p q ≤ v 3 g)
    (large : v 1 y + v 1 g < value v 1 (insert f ({p,q} : Finset Good)))
    (raw : v 1 y + v 1 e < value v 1 ({p,q} : Finset Good)) :
    HasCompleteEFX v := by
  let P : Finset Good := {p,q}
  have fS : f ∈ higherOutside x y z p q := outside.left_subset (by simp)
  have gS : g ∈ higherOutside x y z p q := outside.right_subset (by simp)
  have fNoP : f ∉ P := (Finset.mem_sdiff.mp fS).2
  have gL := (Finset.mem_sdiff.mp gS).1
  have bValue : value v 1 (insert f P) = v 1 f + value v 1 P :=
    value_insert v 1 f P fNoP
  have zCeiling : v 1 z ≤ v 1 y := h.ctx.anchor_order
  have gCeiling : v 1 g ≤ v 1 y := h.ctx.pure_ceiling g gL
  have vSub : ({g,e} : Finset Good) ⊆ threeTails x y z :=
    fun t ht => (Finset.mem_sdiff.mp (outside.right_subset ht)).1
  have vCard : ({g,e} : Finset Good).card = 2 := by
    simp [Finset.card_insert_of_notMem,ge]
  have zNoV : z ∉ ({g,e} : Finset Good) :=
    fun ht => (threeTails_avoids (vSub ht)).2.2 rfl
  apply opposed_native_triple_y_pair_complete h outside af ge aMaxC fundedG
  · linarith [h.ctx.nonnegative 1 g]
  · apply literal_insert_pair_heads 1 ({g,e} : Finset Good) z
      (value v 1 (insert f P)) vCard zNoV
    · rw [value_physical_pair v 1 ge,bValue]
      linarith [h.ctx.nonnegative 1 f]
    · intro t ht
      rcases Finset.mem_insert.mp ht with he | he
      · rw [he]
        linarith
      · rw [Finset.mem_singleton.mp he,bValue]
        linarith [h.ctx.nonnegative 1 f]

set_option maxHeartbeats 3200000 in
theorem opposed_two_cheap_complete
    {v : Valuation} {x y z p q a g e f : Good}
    (h : HigherCapNative v x y z p q)
    (_noHall : NoShiftedHall v x y z)
    (outside : ScalarStock (higherOutside x y z p q)
      ({a,f} : Finset Good) ({g,e} : Finset Good))
    (af : a ≠ f) (ge : g ≠ e)
    (aMaxC : ∀ t ∈ higherOutside x y z p q, v 2 t ≤ v 2 a)
    (gMaxD : ∀ t ∈ higherOutside x y z p q, v 3 t ≤ v 3 g)
    (weak : higherDelta v z p q < v 3 g)
    (small : higherGamma v y z < v 2 a)
    (cheapE : v 2 e ≤ v 2 a - higherGamma v y z)
    (cheapF : v 2 f ≤ v 2 a - higherGamma v y z) :
    HasCompleteEFX v := by
  classical
  let L := threeTails x y z
  let P : Finset Good := {p,q}
  let U : Finset Good := {e,f}
  let M := insert y U
  let C : Finset Good := {z,a}
  let N := insert g P
  let B : Finset Good := {y,g}
  let Q := insert e (insert f P)
  let Y : Finset Good := {y,a}
  let K : Finset Good := {z,g}
  obtain ⟨_,ag,ae,fg,fe,_⟩ := four_stock_distinct outside af ge
  have ef : e ≠ f := fe.symm
  have crossed : ScalarStock (higherOutside x y z p q)
      ({a,g} : Finset Good) ({e,f} : Finset Good) := by
    simpa only [Finset.pair_comm f e] using four_stock_cross outside af ge
  have crossedSwap : ScalarStock (higherOutside x y z p q)
      ({g,a} : Finset Good) ({e,f} : Finset Good) := by
    simpa only [Finset.pair_comm g a] using crossed
  have aS : a ∈ higherOutside x y z p q := crossed.left_subset (by simp)
  have gS : g ∈ higherOutside x y z p q := crossed.left_subset (by simp)
  have eS : e ∈ higherOutside x y z p q := crossed.right_subset (by simp)
  have fS : f ∈ higherOutside x y z p q := crossed.right_subset (by simp)
  have aL : a ∈ L := (Finset.mem_sdiff.mp aS).1
  have gL : g ∈ L := (Finset.mem_sdiff.mp gS).1
  have eL : e ∈ L := (Finset.mem_sdiff.mp eS).1
  have fL : f ∈ L := (Finset.mem_sdiff.mp fS).1
  have gNoP : g ∉ P := (Finset.mem_sdiff.mp gS).2
  have eNoP : e ∉ P := (Finset.mem_sdiff.mp eS).2
  have fNoP : f ∉ P := (Finset.mem_sdiff.mp fS).2
  have uSub : U ⊆ L := fun t ht =>
    (Finset.mem_sdiff.mp (crossed.right_subset ht)).1
  have pSub : P ⊆ L := h.topD.pair_subset
  have pCard : P.card = 2 := h.topD.pair_size
  have uCard : U.card = 2 := by simp [U,Finset.card_insert_of_notMem,ef]
  have yNoU : y ∉ U := fun ht => (threeTails_avoids (uSub ht)).2.1 rfl
  have za : z ≠ a := (threeTails_avoids aL).2.2.symm
  have yg : y ≠ g := (threeTails_avoids gL).2.1.symm
  have ya : y ≠ a := (threeTails_avoids aL).2.1.symm
  have zg : z ≠ g := (threeTails_avoids gL).2.2.symm
  have cCard : C.card = 2 := by simp [C,Finset.card_insert_of_notMem,za]
  have bCard : B.card = 2 := by simp [B,Finset.card_insert_of_notMem,yg]
  have yCard : Y.card = 2 := by simp [Y,Finset.card_insert_of_notMem,ya]
  have kCard : K.card = 2 := by simp [K,Finset.card_insert_of_notMem,zg]
  have nCard : N.card = 3 := by
    rw [Finset.card_insert_of_notMem gNoP,pCard]
  have cValue (i : Agent) : value v i C = v i z + v i a :=
    value_physical_pair v i za
  have bValue (i : Agent) : value v i B = v i y + v i g :=
    value_physical_pair v i yg
  have yValue (i : Agent) : value v i Y = v i y + v i a :=
    value_physical_pair v i ya
  have kValue (i : Agent) : value v i K = v i z + v i g :=
    value_physical_pair v i zg
  have mValue (i : Agent) : value v i M = v i y + (v i e + v i f) := by
    rw [value_insert v i y U yNoU,value_physical_pair v i ef]
  have nValue (i : Agent) : value v i N = v i g + value v i P :=
    value_insert v i g P gNoP
  have eNoFP : e ∉ insert f P := by simp [ef,eNoP]
  have qValue (i : Agent) : value v i Q = v i e + (v i f + value v i P) := by
    rw [value_insert v i e (insert f P) eNoFP,value_insert v i f P fNoP]
  have qCard : Q.card = 4 := by
    rw [Finset.card_insert_of_notMem eNoFP,Finset.card_insert_of_notMem fNoP,pCard]
  have nSub : N ⊆ L := by
    intro t ht
    rcases Finset.mem_insert.mp ht with he | hp
    · rw [he]
      exact gL
    · exact pSub hp
  have qSub : Q ⊆ L := by
    intro t ht
    rcases Finset.mem_insert.mp ht with he | ht
    · rw [he]
      exact eL
    rcases Finset.mem_insert.mp ht with he | ht
    · rw [he]
      exact fL
    · exact pSub ht
  have cFloor : v 2 y ≤ value v 2 C := by
    have hs : v 2 y - v 2 z < v 2 a := small
    rw [cValue]
    linarith
  have pN : value v 3 P ≤ value v 3 N := by
    rw [nValue]
    linarith [h.ctx.nonnegative 3 g]
  have dFloor : v 3 z ≤ value v 3 N := h.paidD.le.trans pN
  have mFloor (i : Agent) : v i y ≤ value v i M := by
    rw [value_insert v i y U yNoU]
    exact le_add_of_nonneg_right (value_nonnegative v h.ctx.nonnegative i U)
  have cheap (t : Good) (ht : t ∈ U) : v 2 t ≤ v 2 a - higherGamma v y z := by
    rcases Finset.mem_insert.mp ht with he | he
    · rw [he]
      exact cheapE
    · rw [Finset.mem_singleton.mp he]
      exact cheapF
  have cM : ∀ t ∈ M, value v 2 (M.erase t) ≤ value v 2 C := by
    apply literal_insert_pair_heads 2 U y (value v 2 C) uCard yNoU
      ((h.capC U uSub uCard).trans cFloor)
    intro t ht
    have hc := cheap t ht
    dsimp [higherGamma] at hc
    rw [cValue]
    linarith
  have cN : ∀ t ∈ N, value v 2 (N.erase t) ≤ v 2 y := by
    intro t ht
    apply h.capC (N.erase t) ((Finset.erase_subset _ _).trans nSub)
    rw [Finset.card_erase_of_mem ht,nCard]
  have dM : ∀ t ∈ M, value v 3 (M.erase t) ≤ value v 3 N := by
    apply literal_insert_pair_heads 3 U y (value v 3 N) uCard yNoU
      ((h.topD.value_maximal uSub uCard).trans pN)
    intro t ht
    have hm := gMaxD t (crossed.right_subset ht)
    have hy : v 3 y ≤ v 3 z := h.ctx.favorites 3 y
    have hp : v 3 z < value v 3 P := h.paidD
    rw [nValue]
    linarith
  have aC : ∀ t ∈ C, value v 0 (C.erase t) ≤ v 0 x :=
    small_bundle_head_le_favorite v h.ctx.nonnegative 0 x (h.ctx.favorites 0) C cCard.le
  have aN : ∀ t ∈ N, value v 0 (N.erase t) ≤ v 0 x := by
    intro t ht
    apply (h.shared_pure 0 (Or.inl rfl) (N.erase t)
      ((Finset.erase_subset _ _).trans nSub) ?_).le
    rw [Finset.card_erase_of_mem ht,nCard]
  have bCbase : ∀ t ∈ C, value v 1 (C.erase t) ≤ v 1 y := by
    apply literal_small_packet_head_from_atom_caps h.ctx.nonnegative 1 C
      (v 1 y) cCard.le (h.ctx.nonnegative 1 y)
    intro t ht
    rcases Finset.mem_insert.mp ht with he | he
    · rw [he]
      exact h.ctx.anchor_order
    · rw [Finset.mem_singleton.mp he]
      exact h.ctx.pure_ceiling a aL
  have initial : Complete (![{x},M,C,N] : Agent → Finset Good) :=
    opposed_cheap_initial_layout h crossed ag ef
  by_cases aMixed : ∀ t ∈ U, v 0 y + v 0 t ≤ v 0 x
  swap
  · push Not at aMixed
    obtain ⟨j,hj,debt⟩ := aMixed
    exact higher_cap_y_pair_A_crop h U C N initial uSub uCard cCard.le cFloor
      nSub nCard dFloor hj debt
  have aM : ∀ t ∈ M, value v 0 (M.erase t) ≤ v 0 x :=
    literal_insert_pair_heads 0 U y (v 0 x) uCard yNoU
      (h.shared_pure 0 (Or.inl rfl) U uSub uCard).le aMixed
  by_cases bNative : ∀ t ∈ N, value v 1 (N.erase t) ≤ value v 1 M
  · exact finish_three_packets h.ctx.nonnegative M C N initial aM aC aN
      (fun t ht => (bCbase t ht).trans (mFloor 1)) bNative cM
      (fun t ht => (cN t ht).trans cFloor) dM
      (fun t ht => (small_bundle_head_le_favorite v h.ctx.nonnegative 3 z
        (h.ctx.favorites 3) C cCard.le t ht).trans dFloor)
  push Not at bNative
  obtain ⟨bad,badN,debt⟩ := bNative
  let headPrices : Valuation := fun i t => value v i (N.erase t)
  obtain ⟨w,firstHead⟩ := exists_firstMax headPrices 1 N
    (Finset.card_pos.mp (by rw [nCard]; decide))
  have wN : w ∈ N := firstHead.mem
  have greatest (t : Good) (ht : t ∈ N) :
      value v 1 (N.erase t) ≤ value v 1 (N.erase w) := firstHead.greatest t ht
  have expensive : value v 1 M < value v 1 (N.erase w) :=
    debt.trans_le (greatest bad badN)
  have rawHead : N.erase g = P := Finset.erase_insert gNoP
  by_cases wg : w = g
  · subst w
    rw [rawHead] at expensive
    have minNative : ∀ t ∈ P, v 1 g ≤ v 1 t := by
      intro t ht
      have tN : t ∈ N := Finset.mem_insert_of_mem ht
      have cost := greatest t tN
      rw [rawHead] at cost
      have total := value_erase v 1 t N tN
      rw [nValue] at total
      linarith
    have rawPaid : v 1 y + v 1 e < value v 1 P := by
      rw [mValue] at expensive
      linarith [h.ctx.nonnegative 1 f]
    exact opposed_raw_pair_complete v x y z p q a g e f h outside af ge
      aMaxC weak minNative rawPaid
  have wP : w ∈ P := (Finset.mem_insert.mp wN).resolve_left wg
  have one : (P.erase w).card = 1 := by rw [Finset.card_erase_of_mem wP,pCard]
  obtain ⟨t,htEq⟩ := Finset.card_eq_one.mp one
  have tP : t ∈ P :=
    Finset.mem_of_mem_erase (show t ∈ P.erase w by rw [htEq]; simp)
  have gt : g ≠ t := fun he => gNoP (he.symm ▸ tP)
  have headValue : value v 1 (N.erase w) = v 1 t + v 1 g := by
    change value v 1 ((insert g P).erase w) = _
    rw [Finset.erase_insert_of_ne (Ne.symm wg),htEq,value_physical_pair v 1 gt]
    ring
  have more : v 1 e + v 1 f < v 1 g := by
    have ceil := h.ctx.pure_ceiling t (pSub tP)
    rw [mValue,headValue] at expensive
    linarith
  have baseStable : Complete (![{x},Q,Y,K] : Agent → Finset Good) :=
    opposed_quartet_layout h crossed ag ef
  have yFloor : v 2 y ≤ value v 2 Y := by
    rw [yValue]
    linarith [h.ctx.nonnegative 2 a]
  have kPaid : value v 3 P ≤ value v 3 K := by
    have hw : value v 3 P - v 3 z < v 3 g := weak
    rw [kValue]
    linarith
  by_cases aWide : ∀ u ∈ Q, value v 0 (Q.erase u) ≤ v 0 x
  swap
  · push Not at aWide
    obtain ⟨u,hu,paid⟩ := aWide
    exact higher_cap_pure_three_A_crop h Q Y K baseStable qSub qCard
      yCard.le kCard.le yFloor kPaid hu paid
  have trialBase : Complete (![{x},Q,B,C] : Agent → Finset Good) :=
    opposed_quartet_layout h crossedSwap ag.symm ef
  have trial : Complete (![{x},B,C,Q] : Agent → Finset Good) := by
    apply complete_permute_packets trialBase
      ((Equiv.swap (1 : Agent) 2).trans (Equiv.swap (1 : Agent) 3))
    intro i
    fin_cases i <;> rfl
  have bFloor : v 1 y ≤ value v 1 B := by
    rw [bValue]
    linarith [h.ctx.nonnegative 1 g]
  have qFloor : v 3 z ≤ value v 3 Q := by
    rw [qValue]
    have paidP : v 3 z < value v 3 P := h.paidD
    linarith [h.ctx.nonnegative 3 e,h.ctx.nonnegative 3 f]
  have cQ : ∀ u ∈ Q, value v 2 (Q.erase u) ≤ value v 2 C := by
    intro u hu
    have guard : value v 2 (Q.erase u) ≤
        v 2 y + (v 2 a - higherGamma v y z) := by
      apply pure_three_from_pair_budget (P := P) pCard.le
        (by rw [Finset.card_erase_of_mem hu,qCard])
        ((Finset.erase_subset _ _).trans qSub)
        (fun T hT hc => h.capC T hT hc)
      intro s hs hsP
      have sQ : s ∈ Q := Finset.mem_of_mem_erase hs
      rcases Finset.mem_insert.mp sQ with he | hs
      · rw [he]
        exact cheapE
      rcases Finset.mem_insert.mp hs with he | hs
      · rw [he]
        exact cheapF
      · exact (hsP hs).elim
    dsimp [higherGamma] at guard
    rw [cValue]
    linarith
  have aB : ∀ u ∈ B, value v 0 (B.erase u) ≤ v 0 x :=
    small_bundle_head_le_favorite v h.ctx.nonnegative 0 x (h.ctx.favorites 0) B bCard.le
  by_cases bWide : ∀ u ∈ Q, value v 1 (Q.erase u) ≤ value v 1 B
  · exact finish_three_packets h.ctx.nonnegative B C Q trial aB aC aWide
      (fun u hu => (bCbase u hu).trans bFloor) bWide
      (fun u hu => (small_bundle_head_le_favorite v h.ctx.nonnegative 2 y
        (h.ctx.favorites 2) B bCard.le u hu).trans cFloor) cQ
      (fun u hu => (small_bundle_head_le_favorite v h.ctx.nonnegative 3 z
        (h.ctx.favorites 3) B bCard.le u hu).trans qFloor)
      (fun u hu => (small_bundle_head_le_favorite v h.ctx.nonnegative 3 z
        (h.ctx.favorites 3) C cCard.le u hu).trans qFloor)
  push Not at bWide
  obtain ⟨badQ,badInQ,lastDebt⟩ := bWide
  let qHeadPrices : Valuation := fun i u => value v i (Q.erase u)
  obtain ⟨u,firstQHead⟩ := exists_firstMax qHeadPrices 1 Q
    (Finset.card_pos.mp (by rw [qCard]; decide))
  have uQ : u ∈ Q := firstQHead.mem
  have lastCost : value v 1 B < value v 1 (Q.erase u) :=
    lastDebt.trans_le (firstQHead.greatest badQ badInQ)
  have qTotal := value_erase v 1 u Q uQ
  rw [qValue] at qTotal
  have lastPrice : v 1 y + v 1 g < value v 1 (Q.erase u) := by
    simpa only [bValue] using lastCost
  rcases Finset.mem_insert.mp uQ with ue | uQ
  · rw [ue] at qTotal lastPrice
    have large : v 1 y + v 1 g < value v 1 (insert f P) := by
      rw [value_insert v 1 f P fNoP]
      linarith
    have raw : v 1 y + v 1 e < value v 1 P := by
      linarith
    exact opposed_above_y_g_tariff_complete h outside af ge aMaxC weak.le large raw
  rcases Finset.mem_insert.mp uQ with uf | uP
  · rw [uf] at qTotal lastPrice
    have large : v 1 y + v 1 g < value v 1 (insert e P) := by
      rw [value_insert v 1 e P eNoP]
      linarith
    have raw : v 1 y + v 1 f < value v 1 P := by
      linarith
    exact opposed_above_y_g_tariff_complete h (four_stock_exchange outside af ge)
      ae fg.symm aMaxC weak.le large raw
  · have pHead : value v 1 (P.erase u) ≤ v 1 y := by
      apply literal_small_packet_head_from_atom_caps h.ctx.nonnegative 1 P
        (v 1 y) pCard.le (h.ctx.nonnegative 1 y)
        (fun s hs => h.ctx.pure_ceiling s (pSub hs)) u uP
    have pTotal := value_erase v 1 u P uP
    linarith

end Pro211HigherCap
