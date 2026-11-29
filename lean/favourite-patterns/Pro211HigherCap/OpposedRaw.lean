import Pro211HigherCap.OpposedTools
import Pro211HigherCap.OpposedLow

/-!
# Complete raw-P tariff recut

This proves OpposedRawPairEndpoint by all three physical layouts in the
pinned opposed-maxima manuscript, including the final actual A crop.
There are no unfinished theorem parameters. Source is unchecked in
Lean 4.36.0; the mathematical claims are supplied with full proof terms.
-/

namespace Pro211HigherCap
open EFXFourThird EFXThirdMethod.Foundation

set_option maxHeartbeats 2400000 in
theorem opposed_raw_pair_complete : OpposedRawPairEndpoint := by
  intro v x y z p q a g e f h outside af ge aMaxC weak nativeMin rawPaid
  classical
  let L := threeTails x y z
  let P : Finset Good := {p,q}
  let K : Finset Good := {z,g}
  let C : Finset Good := {y,a}
  let Q := insert e (insert f P)
  have aS : a ∈ higherOutside x y z p q := outside.left_subset (by simp)
  have fS : f ∈ higherOutside x y z p q := outside.left_subset (by simp)
  have gS : g ∈ higherOutside x y z p q := outside.right_subset (by simp)
  have eS : e ∈ higherOutside x y z p q := outside.right_subset (by simp)
  have aL : a ∈ L := (Finset.mem_sdiff.mp aS).1
  have fL : f ∈ L := (Finset.mem_sdiff.mp fS).1
  have gL : g ∈ L := (Finset.mem_sdiff.mp gS).1
  have eL : e ∈ L := (Finset.mem_sdiff.mp eS).1
  have fNoP : f ∉ P := (Finset.mem_sdiff.mp fS).2
  have eNoP : e ∉ P := (Finset.mem_sdiff.mp eS).2
  have pSub : P ⊆ L := h.topD.pair_subset
  have pCard : P.card = 2 := h.topD.pair_size
  obtain ⟨_,ag,ae,fg,fe,_⟩ := four_stock_distinct outside af ge
  have ef : e ≠ f := fe.symm
  have zg : z ≠ g := (threeTails_avoids gL).2.2.symm
  have ya : y ≠ a := (threeTails_avoids aL).2.1.symm
  have kCard : K.card = 2 := by simp [K,Finset.card_insert_of_notMem,zg]
  have cCard : C.card = 2 := by simp [C,Finset.card_insert_of_notMem,ya]
  have kValue (i : Agent) : value v i K = v i z + v i g :=
    value_physical_pair v i zg
  have cValue (i : Agent) : value v i C = v i y + v i a :=
    value_physical_pair v i ya
  have pfValue (i : Agent) : value v i (insert f P) = v i f + value v i P :=
    value_insert v i f P fNoP
  have peValue (i : Agent) : value v i (insert e P) = v i e + value v i P :=
    value_insert v i e P eNoP
  have eNoFP : e ∉ insert f P := by simp [ef,eNoP]
  have qValue (i : Agent) : value v i Q = v i e + (v i f + value v i P) := by
    rw [value_insert v i e (insert f P) eNoFP,pfValue]
  have raw : v 1 y + v 1 e < value v 1 P := rawPaid
  have pFloor : v 1 y ≤ value v 1 P := by
    linarith [h.ctx.nonnegative 1 e]
  have gCeiling : v 1 g ≤ v 1 y := h.ctx.pure_ceiling g gL
  have zCeiling : v 1 z ≤ v 1 y := h.ctx.anchor_order
  have gP : v 1 g ≤ value v 1 P := by
    have hp := nativeMin p (by simp)
    have pValue : value v 1 P = v 1 p + v 1 q :=
      value_physical_pair v 1 h.topD.distinct
    linarith [h.ctx.nonnegative 1 q]
  have eCheap : ∀ t ∈ P, v 1 e ≤ v 1 t := by
    intro t ht
    have pValue : value v 1 P = v 1 p + v 1 q :=
      value_physical_pair v 1 h.topD.distinct
    have cp : v 1 p ≤ v 1 y := h.ctx.pure_ceiling p h.topD.a_mem
    have cq : v 1 q ≤ v 1 y := h.ctx.pure_ceiling q h.topD.b_mem
    rcases Finset.mem_insert.mp ht with he | he
    · rw [he]
      linarith
    · rw [Finset.mem_singleton.mp he]
      linarith
  have vSub : ({g,e} : Finset Good) ⊆ L := by
    intro t ht
    exact (Finset.mem_sdiff.mp (outside.right_subset ht)).1
  have vCard : ({g,e} : Finset Good).card = 2 := by
    simp [Finset.card_insert_of_notMem,ge]
  have zNoV : z ∉ ({g,e} : Finset Good) :=
    fun ht => (threeTails_avoids (vSub ht)).2.2 rfl
  by_cases first : value v 1 K ≤ value v 1 (insert f P)
  · apply opposed_native_triple_y_pair_complete h outside af ge aMaxC weak.le
    · rw [pfValue]
      linarith [h.ctx.nonnegative 1 f]
    · apply literal_insert_pair_heads 1 ({g,e} : Finset Good) z
        (value v 1 (insert f P)) vCard zNoV
      · rw [value_physical_pair v 1 ge,pfValue]
        linarith [h.ctx.nonnegative 1 f]
      · intro t ht
        rcases Finset.mem_insert.mp ht with he | he
        · rw [he]
          simpa only [kValue] using first
        · rw [Finset.mem_singleton.mp he,pfValue]
          linarith [h.ctx.nonnegative 1 f]
  have firstLow : value v 1 (insert f P) < value v 1 K := lt_of_not_ge first
  have firstNumeric : v 1 f + value v 1 P < v 1 z + v 1 g := by
    simpa only [pfValue,kValue] using firstLow
  have fZ : v 1 f ≤ v 1 z := by linarith
  have fG : v 1 f ≤ v 1 g := by linarith
  have exchanged : ScalarStock (higherOutside x y z p q)
      ({a,e} : Finset Good) ({g,f} : Finset Good) :=
    four_stock_exchange outside af ge
  by_cases second : value v 1 K ≤ value v 1 (insert e P)
  · apply opposed_native_triple_y_pair_complete h exchanged ae fg.symm aMaxC weak.le
    · rw [peValue]
      linarith [h.ctx.nonnegative 1 e]
    · have gf : g ≠ f := fg.symm
      have sub : ({g,f} : Finset Good) ⊆ L := by
        intro t ht
        rcases Finset.mem_insert.mp ht with he | he
        · rw [he]
          exact gL
        · rw [Finset.mem_singleton.mp he]
          exact fL
      have noZ : z ∉ ({g,f} : Finset Good) :=
        fun ht => (threeTails_avoids (sub ht)).2.2 rfl
      have two : ({g,f} : Finset Good).card = 2 := by
        simp [Finset.card_insert_of_notMem,gf]
      have heads : ∀ t ∈ insert z ({g,f} : Finset Good),
          value v 1 ((insert z ({g,f} : Finset Good)).erase t) ≤ value v 1 K := by
        apply literal_insert_pair_heads 1 ({g,f} : Finset Good) z (value v 1 K) two noZ
        · rw [value_physical_pair v 1 gf,kValue]
          linarith
        · intro t ht
          rcases Finset.mem_insert.mp ht with he | he
          · simpa only [he] using (le_of_eq (kValue 1).symm)
          · rw [Finset.mem_singleton.mp he,kValue]
            exact add_le_add_right fG (v 1 z)
      exact fun t ht => (heads t ht).trans second
  have secondLow : value v 1 (insert e P) < value v 1 K := lt_of_not_ge second
  have secondNumeric : v 1 e + value v 1 P < v 1 z + v 1 g := by
    simpa only [peValue,kValue] using secondLow
  have crossed : ScalarStock (higherOutside x y z p q)
      ({a,g} : Finset Good) ({e,f} : Finset Good) := by
    simpa only [Finset.pair_comm f e] using four_stock_cross outside af ge
  have basePhysical : Complete (![{x},Q,C,K] : Agent → Finset Good) :=
    opposed_quartet_layout h crossed ag ef
  have physical : Complete (![{x},K,C,Q] : Agent → Finset Good) := by
    apply complete_permute_packets basePhysical (Equiv.swap (1 : Agent) 3)
    intro i
    fin_cases i <;> rfl
  have qSub : Q ⊆ L := by
    intro t ht
    rcases Finset.mem_insert.mp ht with he | ht
    · rw [he]
      exact eL
    rcases Finset.mem_insert.mp ht with he | ht
    · rw [he]
      exact fL
    · exact pSub ht
  have qCard : Q.card = 4 := by
    rw [Finset.card_insert_of_notMem eNoFP,Finset.card_insert_of_notMem fNoP,pCard]
  have cFloor : v 2 y ≤ value v 2 C := by
    rw [cValue]
    linarith [h.ctx.nonnegative 2 a]
  have kPaid : value v 3 P ≤ value v 3 K := by
    have hw : value v 3 P - v 3 z < v 3 g := weak
    rw [kValue]
    linarith
  by_cases aGuard : ∀ t ∈ Q, value v 0 (Q.erase t) ≤ v 0 x
  · have bFloor : v 1 y ≤ value v 1 K := by
      rw [kValue]
      linarith [h.ctx.nonnegative 1 e]
    have dFloor : v 3 z ≤ value v 3 Q := by
      rw [qValue]
      have hp : v 3 z < value v 3 P := h.paidD
      linarith [h.ctx.nonnegative 3 e,h.ctx.nonnegative 3 f]
    have aK : ∀ t ∈ K, value v 0 (K.erase t) ≤ v 0 x :=
      small_bundle_head_le_favorite v h.ctx.nonnegative 0 x (h.ctx.favorites 0) K kCard.le
    have aC : ∀ t ∈ C, value v 0 (C.erase t) ≤ v 0 x :=
      small_bundle_head_le_favorite v h.ctx.nonnegative 0 x (h.ctx.favorites 0) C cCard.le
    have bC : ∀ t ∈ C, value v 1 (C.erase t) ≤ value v 1 K := by
      apply literal_small_packet_head_from_atom_caps h.ctx.nonnegative 1 C
        (value v 1 K) cCard.le (value_nonnegative v h.ctx.nonnegative 1 K)
      intro t ht
      rcases Finset.mem_insert.mp ht with he | he
      · rw [he]
        exact bFloor
      · rw [Finset.mem_singleton.mp he]
        exact (h.ctx.pure_ceiling a aL).trans bFloor
    have bQ : ∀ t ∈ Q, value v 1 (Q.erase t) ≤ value v 1 K := by
      intro t ht
      have total := value_erase v 1 t Q ht
      rw [qValue] at total
      rw [kValue]
      rcases Finset.mem_insert.mp ht with he | ht
      · rw [he] at total ⊢
        linarith
      rcases Finset.mem_insert.mp ht with he | ht
      · rw [he] at total ⊢
        linarith
      · have cheap := eCheap t ht
        linarith
    have cQ : ∀ t ∈ Q, value v 2 (Q.erase t) ≤ value v 2 C := by
      intro t ht
      rw [cValue]
      apply pure_three_from_pair_budget (P := P) pCard.le
        (by rw [Finset.card_erase_of_mem ht,qCard])
        ((Finset.erase_subset _ _).trans qSub)
        (fun U hU hUc => h.capC U hU hUc)
      intro u hu huP
      have uQ : u ∈ Q := Finset.mem_of_mem_erase hu
      rcases Finset.mem_insert.mp uQ with he | hu
      · rw [he]
        exact aMaxC e eS
      rcases Finset.mem_insert.mp hu with he | hu
      · rw [he]
        exact aMaxC f fS
      · exact (huP hu).elim
    exact finish_three_packets h.ctx.nonnegative K C Q physical aK aC aGuard bC bQ
      (fun t ht => (small_bundle_head_le_favorite v h.ctx.nonnegative 2 y
        (h.ctx.favorites 2) K kCard.le t ht).trans cFloor) cQ
      (fun t ht => (small_bundle_head_le_favorite v h.ctx.nonnegative 3 z
        (h.ctx.favorites 3) K kCard.le t ht).trans dFloor)
      (fun t ht => (small_bundle_head_le_favorite v h.ctx.nonnegative 3 z
        (h.ctx.favorites 3) C cCard.le t ht).trans dFloor)
  · push Not at aGuard
    obtain ⟨w,hw,debt⟩ := aGuard
    exact higher_cap_pure_three_A_crop h Q C K basePhysical qSub qCard
      cCard.le kCard.le cFloor kPaid hw debt

end Pro211HigherCap
