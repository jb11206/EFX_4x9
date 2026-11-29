import Pro211HigherCap.Basic
import Pro211HigherCap.Hinge

/-!
# Opposed low-D prices: chooser and native-plus-g tariff

The initial chooser and every actual native-plus-g tariff are proved.
Only the raw-P three-layout recut remains an explicit theorem parameter,
with its own exact, smaller list of price hypotheses.

Source: three-anchors-weak-d-ordinary-opposed-maxima-complete.md at
21ec19824fc1bc2f7b8c2d1597c4aaee30ecfc24.
UNCHECKED: no Lean 4.36.0 replay was possible in the writing environment.
-/

namespace Pro211HigherCap
open EFXFourThird EFXThirdMethod.Foundation

/-- Exact unresolved raw-P recut from the pinned opposed-maxima proof.
Unlike the original opposed-low sector, it needs neither a small C gap,
a C-guarding e, a D maximum g, nor either low-D scalar inequality.
The only D margin needed is that z+g strictly pays P. The B hypotheses
say raw P is an actual maximum head of P+g and strictly buys y+e.
This is a theorem TYPE; no proof or axiom is asserted here. -/
def OpposedRawPairEndpoint : Prop :=
  ∀ (v : Valuation) (x y z p q a g e f : Good),
    HigherCapNative v x y z p q →
    ScalarStock (higherOutside x y z p q)
      ({a,f} : Finset Good) ({g,e} : Finset Good) →
    a ≠ f → g ≠ e →
    (∀ s ∈ higherOutside x y z p q, v 2 s ≤ v 2 a) →
    higherDelta v z p q < v 3 g →
    (∀ t ∈ ({p,q} : Finset Good), v 1 g ≤ v 1 t) →
    v 1 y + v 1 e < value v 1 ({p,q} : Finset Good) →
    HasCompleteEFX v

/-- The native pure triple, a y-pair and a z-triple use exactly the
nine physical labels. This is independent of all price comparisons. -/
theorem opposed_native_pair_layout
    {v : Valuation} {x y z p q a r s f : Good}
    (h : HigherCapNative v x y z p q)
    (outside : ScalarStock (higherOutside x y z p q)
      ({a,f} : Finset Good) ({r,s} : Finset Good))
    (af : a ≠ f) (rs : r ≠ s) :
    Complete (![{x},insert r ({p,q} : Finset Good),{y,s},
      insert z ({a,f} : Finset Good)] : Agent → Finset Good) := by
  classical
  let L := threeTails x y z
  let P : Finset Good := {p,q}
  let U : Finset Good := {a,f}
  let N := insert r P
  have rS : r ∈ higherOutside x y z p q := outside.right_subset (by simp)
  have sS : s ∈ higherOutside x y z p q := outside.right_subset (by simp)
  have rL : r ∈ L := (Finset.mem_sdiff.mp rS).1
  have sL : s ∈ L := (Finset.mem_sdiff.mp sS).1
  have rNoP : r ∉ P := (Finset.mem_sdiff.mp rS).2
  have sNoP : s ∉ P := (Finset.mem_sdiff.mp sS).2
  have uSub : U ⊆ L := fun t ht =>
    (Finset.mem_sdiff.mp (outside.left_subset ht)).1
  have rNoU : r ∉ U := Finset.disjoint_left.mp outside.disjoint.symm (by simp)
  have sNoU : s ∉ U := Finset.disjoint_left.mp outside.disjoint.symm (by simp)
  have nSub : N ⊆ L := by
    intro t ht
    rcases Finset.mem_insert.mp ht with he | hp
    · rw [he]
      exact rL
    · exact h.topD.pair_subset hp
  have nCard : N.card = 3 := by
    rw [Finset.card_insert_of_notMem rNoP,h.topD.pair_size]
  have uCard : U.card = 2 := by
    simp [U,Finset.card_insert_of_notMem,af]
  have nsDisjoint : Disjoint N ({s} : Finset Good) := by
    apply Finset.disjoint_left.mpr
    intro t ht hs
    have ts : t = s := Finset.mem_singleton.mp hs
    subst t
    rcases Finset.mem_insert.mp ht with sr | hp
    · exact rs sr.symm
    · exact sNoP hp
  have nuDisjoint : Disjoint N U := by
    apply Finset.disjoint_left.mpr
    intro t ht hu
    rcases Finset.mem_insert.mp ht with tr | hp
    · exact rNoU (tr ▸ hu)
    · exact (Finset.mem_sdiff.mp (outside.left_subset hu)).2 hp
  have suDisjoint : Disjoint ({s} : Finset Good) U :=
    Finset.disjoint_singleton_left.mpr sNoU
  apply complete_three_anchor_layout h.ctx.xy h.ctx.xz h.ctx.yz N
    ({s} : Finset Good) U nSub (Finset.singleton_subset_iff.mpr sL) uSub
    nsDisjoint nuDisjoint suDisjoint
  rw [nCard,uCard]
  simp

/-- A guarded C scalar cut with B choosing the greater whole and D fixed.
Every comparison uses a literal deletion, including a zero-price one. -/
theorem opposed_scalar_choice_complete
    {v : Valuation} {x : Good} (hn : Nonnegative v)
    (T W N : Finset Good)
    (physical : Complete (![{x},N,W,T] : Agent → Finset Good))
    (aT : ∀ t ∈ T, value v 0 (T.erase t) ≤ v 0 x)
    (aW : ∀ t ∈ W, value v 0 (W.erase t) ≤ v 0 x)
    (aN : ∀ t ∈ N, value v 0 (N.erase t) ≤ v 0 x)
    (cScalar : ScalarIsEFX v 2 T W)
    (cNT : ∀ t ∈ N, value v 2 (N.erase t) ≤ value v 2 T)
    (cNW : ∀ t ∈ N, value v 2 (N.erase t) ≤ value v 2 W)
    (dT : ∀ t ∈ T, value v 3 (T.erase t) ≤ value v 3 N)
    (dW : ∀ t ∈ W, value v 3 (W.erase t) ≤ value v 3 N)
    (bN : ∀ t ∈ N, value v 1 (N.erase t) ≤
      max (value v 1 T) (value v 1 W)) :
    HasCompleteEFX v := by
  rcases le_total (value v 1 W) (value v 1 T) with hWT | hTW
  · have stock : Complete (![{x},T,W,N] : Agent → Finset Good) := by
      apply complete_permute_packets physical (Equiv.swap (1 : Agent) 3)
      intro i
      fin_cases i <;> rfl
    refine finish_three_packets hn T W N stock aT aW aN
      (fun t ht => (value_erase_le v hn 1 W t ht).trans hWT)
      ?_ cScalar.1 cNW dT dW
    intro t ht
    simpa only [max_eq_left hWT] using bN t ht
  · have stock : Complete (![{x},W,T,N] : Agent → Finset Good) := by
      apply complete_permute_packets physical
        ((Equiv.swap (1 : Agent) 2).trans (Equiv.swap (1 : Agent) 3))
      intro i
      fin_cases i <;> rfl
    refine finish_three_packets hn W T N stock aW aT aN
      (fun t ht => (value_erase_le v hn 1 T t ht).trans hTW)
      ?_ cScalar.2 cNT dW dT
    intro t ht
    simpa only [max_eq_right hTW] using bN t ht

/-- The entire old opposed-low tariff field, conditional only on the exact
raw-P recut above. The chooser and native-plus-g cases are proved here.

The NoShiftedHall, g-maximality and second strict low-D premise are
retained for signature compatibility with the exhaustive router. They
are unnecessary after this particular low packet has been selected.
No lower-detached-cap theorem is used. -/
theorem opposed_low_tariff_from_raw_pair
    (rawPair : OpposedRawPairEndpoint)
    {v : Valuation} {x y z p q a g e f : Good}
    (h : HigherCapNative v x y z p q)
    (_noHall : NoShiftedHall v x y z)
    (outside : ScalarStock (higherOutside x y z p q)
      ({a,f} : Finset Good) ({g,e} : Finset Good))
    (af : a ≠ f) (ge : g ≠ e)
    (aMaxC : ∀ s ∈ higherOutside x y z p q, v 2 s ≤ v 2 a)
    (_gMaxD : ∀ s ∈ higherOutside x y z p q, v 3 s ≤ v 3 g)
    (weak : higherDelta v z p q < v 3 g)
    (small : higherGamma v y z < v 2 a)
    (cGuard : v 2 a - higherGamma v y z ≤ v 2 e)
    (low : v 3 a + v 3 f < higherDelta v z p q)
    (_secondLow : higherDelta v z p q + v 3 f < v 3 g) :
    HasCompleteEFX v := by
  classical
  let L := threeTails x y z
  let P : Finset Good := {p,q}
  let U : Finset Good := {a,f}
  let T := insert z U
  let W : Finset Good := {y,e}
  let N := insert g P
  have pSub : P ⊆ L := h.topD.pair_subset
  have pCard : P.card = 2 := h.topD.pair_size
  have uSub : U ⊆ L := fun t ht =>
    (Finset.mem_sdiff.mp (outside.left_subset ht)).1
  have uCard : U.card = 2 := by
    simp [U,Finset.card_insert_of_notMem,af]
  have gS : g ∈ higherOutside x y z p q := outside.right_subset (by simp)
  have eS : e ∈ higherOutside x y z p q := outside.right_subset (by simp)
  have gL : g ∈ L := (Finset.mem_sdiff.mp gS).1
  have eL : e ∈ L := (Finset.mem_sdiff.mp eS).1
  have gNoP : g ∉ P := (Finset.mem_sdiff.mp gS).2
  have eNoP : e ∉ P := (Finset.mem_sdiff.mp eS).2
  have zNoU : z ∉ U := fun ht => (threeTails_avoids (uSub ht)).2.2 rfl
  have ye : y ≠ e := (threeTails_avoids eL).2.1.symm
  have yg : y ≠ g := (threeTails_avoids gL).2.1.symm
  have wCard : W.card = 2 := by
    simp [W,Finset.card_insert_of_notMem,ye]
  have nCard : N.card = 3 := by
    rw [Finset.card_insert_of_notMem gNoP,pCard]
  have nSub : N ⊆ L := by
    intro t ht
    rcases Finset.mem_insert.mp ht with he | hp
    · rw [he]
      exact gL
    · exact pSub hp
  have physical : Complete (![{x},N,W,T] : Agent → Finset Good) :=
    opposed_native_pair_layout h outside af ge
  have wValue (i : Agent) : value v i W = v i y + v i e :=
    value_physical_pair v i ye
  have tValue (i : Agent) : value v i T = v i z + (v i a + v i f) := by
    rw [value_insert v i z U zNoU,value_physical_pair v i af]
  have nValue (i : Agent) : value v i N = v i g + value v i P :=
    value_insert v i g P gNoP
  have pN : value v 3 P ≤ value v 3 N := by
    rw [nValue]
    linarith [h.ctx.nonnegative 3 g]
  have cTfloor : v 2 y ≤ value v 2 T := by
    have hs : v 2 y - v 2 z < v 2 a := small
    rw [tValue]
    linarith [h.ctx.nonnegative 2 f]
  have cWfloor : v 2 y ≤ value v 2 W := by
    rw [wValue]
    linarith [h.ctx.nonnegative 2 e]
  have nDFloor : v 3 z ≤ value v 3 N := h.paidD.le.trans pN
  have aT : ∀ t ∈ T, value v 0 (T.erase t) ≤ v 0 x := by
    apply literal_insert_pair_heads 0 U z (v 0 x) uCard zNoU
      (h.shared_pure 0 (Or.inl rfl) U uSub uCard).le
    intro t ht
    exact (h.shared_outside_z 0 (Or.inl rfl) t (outside.left_subset ht)).le
  have aW : ∀ t ∈ W, value v 0 (W.erase t) ≤ v 0 x :=
    small_bundle_head_le_favorite v h.ctx.nonnegative 0 x (h.ctx.favorites 0) W wCard.le
  have aN : ∀ t ∈ N, value v 0 (N.erase t) ≤ v 0 x := by
    intro t ht
    apply (h.shared_pure 0 (Or.inl rfl) (N.erase t)
      ((Finset.erase_subset _ _).trans nSub) ?_).le
    rw [Finset.card_erase_of_mem ht,nCard]
  have cN : ∀ t ∈ N, value v 2 (N.erase t) ≤ v 2 y := by
    intro t ht
    apply h.capC (N.erase t) ((Finset.erase_subset _ _).trans nSub)
    rw [Finset.card_erase_of_mem ht,nCard]
  have cScalar : ScalarIsEFX v 2 T W := by
    constructor
    · apply literal_insert_pair_heads 2 U z (value v 2 W) uCard zNoU
        ((h.capC U uSub uCard).trans cWfloor)
      intro t ht
      have hm := aMaxC t (outside.left_subset ht)
      have guard : v 2 a - (v 2 y - v 2 z) ≤ v 2 e := cGuard
      rw [wValue]
      linarith
    · intro t ht
      exact (small_bundle_head_le_favorite v h.ctx.nonnegative 2 y (h.ctx.favorites 2)
        W wCard.le t ht).trans cTfloor
  have dTP : ∀ t ∈ T, value v 3 (T.erase t) ≤ value v 3 P := by
    apply literal_insert_pair_heads 3 U z (value v 3 P) uCard zNoU
      (h.topD.value_maximal uSub uCard)
    intro t ht
    have atomSum : v 3 t ≤ v 3 a + v 3 f := by
      rcases Finset.mem_insert.mp ht with he | he
      · rw [he]
        linarith [h.ctx.nonnegative 3 f]
      · rw [Finset.mem_singleton.mp he]
        linarith [h.ctx.nonnegative 3 a]
    have hl : v 3 a + v 3 f < value v 3 P - v 3 z := low
    linarith
  have dW : ∀ t ∈ W, value v 3 (W.erase t) ≤ value v 3 N := by
    intro t ht
    exact (small_bundle_head_le_favorite v h.ctx.nonnegative 3 z (h.ctx.favorites 3)
      W wCard.le t ht).trans nDFloor
  by_cases bChoice : ∀ t ∈ N, value v 1 (N.erase t) ≤
      max (value v 1 T) (value v 1 W)
  · exact opposed_scalar_choice_complete h.ctx.nonnegative T W N physical aT aW aN
      cScalar (fun t ht => (cN t ht).trans cTfloor)
      (fun t ht => (cN t ht).trans cWfloor)
      (fun t ht => (dTP t ht).trans pN) dW bChoice
  push Not at bChoice
  obtain ⟨bad,badN,debt⟩ := bChoice
  let headPrices : Valuation := fun _ t => value v 1 (N.erase t)
  obtain ⟨w,firstHead⟩ := exists_firstMax headPrices 1 N
    (Finset.card_pos.mp (by rw [nCard]; decide))
  have wN : w ∈ N := firstHead.mem
  have greatest (t : Good) (ht : t ∈ N) :
      value v 1 (N.erase t) ≤ value v 1 (N.erase w) :=
    firstHead.greatest t ht
  have expensive : max (value v 1 T) (value v 1 W) <
      value v 1 (N.erase w) := debt.trans_le (greatest bad badN)
  have gN : g ∈ N := Finset.mem_insert_self _ _
  have rawHead : N.erase g = P := Finset.erase_insert gNoP
  by_cases wg : w = g
  · subst w
    rw [rawHead] at expensive
    have nativeMin : ∀ t ∈ P, v 1 g ≤ v 1 t := by
      intro t ht
      have tN : t ∈ N := Finset.mem_insert_of_mem ht
      have cost := greatest t tN
      rw [rawHead] at cost
      have total := value_erase v 1 t N tN
      rw [nValue] at total
      linarith
    have rawPaid : v 1 y + v 1 e < value v 1 P := by
      have hw : value v 1 W < value v 1 P :=
        (le_max_right _ _).trans_lt expensive
      rwa [wValue] at hw
    exact rawPair v x y z p q a g e f h outside af ge aMaxC weak nativeMin rawPaid
  have wP : w ∈ P := (Finset.mem_insert.mp wN).resolve_left wg
  have one : (P.erase w).card = 1 := by
    rw [Finset.card_erase_of_mem wP,pCard]
  obtain ⟨t,htEq⟩ := Finset.card_eq_one.mp one
  have tP : t ∈ P := Finset.mem_of_mem_erase (show t ∈ P.erase w by rw [htEq]; simp)
  have gt : g ≠ t := fun he => gNoP (he.symm ▸ tP)
  have headValue : value v 1 (N.erase w) = v 1 t + v 1 g := by
    change value v 1 ((insert g P).erase w) = _
    rw [Finset.erase_insert_of_ne (Ne.symm wg),htEq,value_physical_pair v 1 gt]
    ring
  rw [headValue] at expensive
  have rawBudget : value v 1 P ≤ v 1 t + v 1 g := by
    have hg := greatest g gN
    rwa [rawHead,headValue] at hg
  have tCeiling : v 1 t ≤ v 1 y := h.ctx.pure_ceiling t (pSub tP)
  let B : Finset Good := {y,g}
  let D := insert e P
  have bCard : B.card = 2 := by simp [B,Finset.card_insert_of_notMem,yg]
  have dCard : D.card = 3 := by
    rw [Finset.card_insert_of_notMem eNoP,pCard]
  have bValue (i : Agent) : value v i B = v i y + v i g :=
    value_physical_pair v i yg
  have dValue (i : Agent) : value v i D = v i e + value v i P :=
    value_insert v i e P eNoP
  have tariffB : v 1 t + v 1 g ≤ value v 1 B := by
    rw [bValue]
    exact add_le_add_left tCeiling _
  have wholeT : value v 1 T ≤ value v 1 B :=
    ((le_max_left _ _).trans_lt expensive).le.trans tariffB
  have wholeW : value v 1 W ≤ value v 1 B :=
    ((le_max_right _ _).trans_lt expensive).le.trans tariffB
  have dSub : D ⊆ L := by
    intro u hu
    rcases Finset.mem_insert.mp hu with he | hp
    · rw [he]
      exact eL
    · exact pSub hp
  have pD : value v 3 P ≤ value v 3 D := by
    rw [dValue]
    linarith [h.ctx.nonnegative 3 e]
  have dFloor : v 3 z ≤ value v 3 D := h.paidD.le.trans pD
  have outsideSwap : ScalarStock (higherOutside x y z p q)
      ({a,f} : Finset Good) ({e,g} : Finset Good) := by
    simpa only [Finset.pair_comm e g] using outside
  have layout0 : Complete (![{x},D,B,T] : Agent → Finset Good) :=
    opposed_native_pair_layout h outsideSwap af ge.symm
  have layout : Complete (![{x},B,T,D] : Agent → Finset Good) := by
    apply complete_permute_packets layout0
      ((Equiv.swap (1 : Agent) 2).trans (Equiv.swap (1 : Agent) 3))
    intro i
    fin_cases i <;> rfl
  have aB : ∀ u ∈ B, value v 0 (B.erase u) ≤ v 0 x :=
    small_bundle_head_le_favorite v h.ctx.nonnegative 0 x (h.ctx.favorites 0) B bCard.le
  have aD : ∀ u ∈ D, value v 0 (D.erase u) ≤ v 0 x := by
    intro u hu
    apply (h.shared_pure 0 (Or.inl rfl) (D.erase u)
      ((Finset.erase_subset _ _).trans dSub) ?_).le
    rw [Finset.card_erase_of_mem hu,dCard]
  have bD : ∀ u ∈ D, value v 1 (D.erase u) ≤ value v 1 B := by
    apply literal_insert_pair_heads 1 P e (value v 1 B) pCard eNoP
      (rawBudget.trans tariffB)
    intro u hu
    have ceil := h.ctx.pure_ceiling u (pSub hu)
    have old : v 1 y + v 1 e ≤ value v 1 B := by
      rwa [wValue] at wholeW
    linarith
  have cD : ∀ u ∈ D, value v 2 (D.erase u) ≤ value v 2 T := by
    intro u hu
    apply (h.capC (D.erase u) ((Finset.erase_subset _ _).trans dSub) ?_).trans cTfloor
    rw [Finset.card_erase_of_mem hu,dCard]
  exact finish_three_packets h.ctx.nonnegative B T D layout aB aT aD
    (fun u hu => (value_erase_le v h.ctx.nonnegative 1 T u hu).trans wholeT) bD
    (fun u hu => (small_bundle_head_le_favorite v h.ctx.nonnegative 2 y
      (h.ctx.favorites 2) B bCard.le u hu).trans cTfloor) cD
    (fun u hu => (small_bundle_head_le_favorite v h.ctx.nonnegative 3 z
      (h.ctx.favorites 3) B bCard.le u hu).trans dFloor)
    (fun u hu => (dTP u hu).trans pD)

end Pro211HigherCap
