import Pro31Custody
import Pro31Widths
import EFXFourThird.TwoBankSeed

/-!
Bare-minority normalization for the pinned 3+1 route.
All custody tests use complete physical allocations. UNCHECKED: the
execution environment became unavailable before pinned Lean replay.
-/
namespace Pro31ThreeAgainstOne
open EFXThirdMethod.Foundation EFXFourThird
set_option maxHeartbeats 10000000
set_option maxRecDepth 4000

/-- The y holder is at role A=0; no pure-source orientation is assumed. -/
structure BareState (v : Valuation) (x y : Good) (Y P Q : Finset Good) : Prop where
  nonnegative : Nonnegative v
  favorite : Peaks31 v x y
  complete : Complete (![Y,P,Q,({x} : Finset Good)] : Agent → Finset Good)
  efx : LiteralEFX (inflate v x y)
    (![Y,P,Q,({x} : Finset Good)] : Agent → Finset Good)
  y_mem : y ∈ Y
  y_card : Y.card = 2

namespace BareState
variable {v : Valuation} {x y : Good} {Y P Q : Finset Good}

theorem x_not_Y (h : BareState v x y Y P Q) : x ∉ Y := by
  have hd : Disjoint Y ({x} : Finset Good) :=
    complete_disjoint31 h.complete 0 3 (by decide)
  simpa using hd
theorem x_not_P (h : BareState v x y Y P Q) : x ∉ P := by
  have hd : Disjoint P ({x} : Finset Good) :=
    complete_disjoint31 h.complete 1 3 (by decide)
  simpa using hd
theorem x_not_Q (h : BareState v x y Y P Q) : x ∉ Q := by
  have hd : Disjoint Q ({x} : Finset Good) :=
    complete_disjoint31 h.complete 2 3 (by decide)
  simpa using hd
theorem y_not_P (h : BareState v x y Y P Q) : y ∉ P := by
  intro hy
  exact Finset.disjoint_left.mp
    (complete_disjoint31 h.complete 0 1 (by decide)) h.y_mem hy
theorem y_not_Q (h : BareState v x y Y P Q) : y ∉ Q := by
  intro hy
  exact Finset.disjoint_left.mp
    (complete_disjoint31 h.complete 0 2 (by decide)) h.y_mem hy
theorem disjoint_PQ (h : BareState v x y Y P Q) : Disjoint P Q :=
  complete_disjoint31 h.complete 1 2 (by decide)
theorem y_floor (h : BareState v x y Y P Q) : v 3 y ≤ value v 3 Y :=
  value_atom_le31 h.nonnegative 3 h.y_mem

theorem head_at_A (h : BareState v x y Y P Q) (j : Agent) (g : Good)
    (hg : g ∈ (![Y,P,Q,({x} : Finset Good)] : Agent → Finset Good) j) :
    value v 0 (((![Y,P,Q,({x} : Finset Good)] : Agent → Finset Good) j).erase g) ≤
      value v 0 Y := by
  simpa only [inflate_value_majority v x y 0 (by decide),
    Matrix.cons_val_zero] using h.efx 0 j g hg

theorem pure_card_sum (h : BareState v x y Y P Q) : P.card + Q.card = 6 := by
  have hh := complete_card31 h.complete
  change Y.card + P.card + Q.card + ({x} : Finset Good).card = 9 at hh
  simp only [Finset.card_singleton,h.y_card] at hh
  omega
end BareState

/-- If both pure holders are native, swap the physical anchors.
The y packet is a pair, so all newly exposed heads are single atoms. -/
theorem bare_both_native_return {v : Valuation} {x y : Good}
    {Y P Q : Finset Good} (h : BareState v x y Y P Q) (hxy : x ≠ y)
    (hP : v 1 x ≤ value v 1 P) (hQ : v 2 x ≤ value v 2 Q) :
    HasCompleteEFX v := by
  let X : Agent → Finset Good := ![Y,P,Q,{x}]
  let Z : Agent → Finset Good := ![insert x (Y.erase y),P,Q,{y}]
  have hc1 : Complete (widthMove X 3 0 y) :=
    width_move_complete h.complete (by decide : (3 : Agent) ≠ 0) h.y_mem
  have hxm : x ∈ widthMove X 3 0 y 3 := by simp [widthMove,X]
  have hc2 := width_move_complete hc1 (by decide : (0 : Agent) ≠ 3) hxm
  have hZ : widthMove (widthMove X 3 0 y) 0 3 x = Z := by
    funext i
    fin_cases i <;> simp [widthMove,X,Z,hxy,hxy.symm]
    simp only [Finset.erase_insert_of_ne (Ne.symm hxy), Finset.erase_singleton] <;> rfl
  rw [hZ] at hc2
  have hxE : x ∉ Y.erase y := fun hx => h.x_not_Y (Finset.mem_of_mem_erase hx)
  have hAreceipt : value v 0 Y ≤ value v 0 (insert x (Y.erase y)) := by
    have hy := value_erase v 0 y Y h.y_mem
    rw [value_insert v 0 x (Y.erase y) hxE]
    have hf := peaks31_majority h.favorite 0 (by decide) y
    linarith
  have hbudget : ∀ i, value (inflate v x y) i (X i) ≤ value v i (Z i) := by
    intro i
    fin_cases i
    · simpa [X,Z,inflate_value_majority v x y 0 (by decide)] using hAreceipt
    · simp [X,Z,inflate_value_majority v x y 1 (by decide)]
    · simp [X,Z,inflate_value_majority v x y 2 (by decide)]
    · simp [X,Z,value,inflate]
  have hfloor : ∀ i, v i ((![x,x,x,y] : Agent → Good) i) ≤ value v i (Z i) := by
    intro i
    fin_cases i
    · exact value_atom_le31 h.nonnegative 0 (Finset.mem_insert_self _ _)
    · exact hP
    · exact hQ
    · simp [Z,value]
  have hZA : (Z 0).card ≤ 2 := by
    simp [Z,Finset.card_insert_of_notMem hxE,Finset.card_erase_of_mem h.y_mem,h.y_card]
  refine ⟨Z,hc2,?_⟩
  intro i j g hg
  fin_cases j
  · exact (small_bundle_head_le_favorite v h.nonnegative i _ (h.favorite i)
      (Z 0) hZA g hg).trans (hfloor i)
  · exact (inflate_value_mono (peaks31_minority h.favorite) i (P.erase g)).trans
      ((h.efx i 1 g hg).trans (hbudget i))
  · exact (inflate_value_mono (peaks31_minority h.favorite) i (Q.erase g)).trans
      ((h.efx i 2 g hg).trans (hbudget i))
  · exact (small_bundle_head_le_favorite v h.nonnegative i _ (h.favorite i)
      (Z 3) (by simp [Z]) g hg).trans (hfloor i)

private theorem bare_heads_at_floor {v : Valuation} {x y : Good}
    {Y P Q : Finset Good} (h : BareState v x y Y P Q)
    (i : Agent) (hi : i ≠ 3)
    (hP : HeadBound v i P (v i x)) (hQ : HeadBound v i Q (v i x)) :
    ∀ j, HeadBound v i
      ((![Y,P,Q,({x} : Finset Good)] : Agent → Finset Good) j) (v i x) := by
  intro j g hg
  fin_cases j
  · exact small_bundle_head_le_favorite v h.nonnegative i x
      (peaks31_majority h.favorite i hi) Y h.y_card.le g hg
  · exact hP g hg
  · exact hQ g hg
  · exact small_bundle_head_le_favorite v h.nonnegative i x
      (peaks31_majority h.favorite i hi) {x} (by simp) g hg

/-- If A's bare x pays the two pure packets, whole-custody swap returns. -/
theorem bare_A_floor_return {v : Valuation} {x y : Good}
    {Y P Q : Finset Good} (h : BareState v x y Y P Q)
    (hP : HeadBound v 0 P (v 0 x)) (hQ : HeadBound v 0 Q (v 0 x)) :
    HasCompleteEFX v := by
  let e : Equiv.Perm Agent := Equiv.ofBijective
    (![3,1,2,0] : Agent → Agent) (by decide)
  apply custody_permute_return_except (peaks31_minority h.favorite) h.complete h.efx e {0}
  · intro i hi
    fin_cases i
    · exact False.elim (hi (by simp))
    · simp [e,inflate_value_majority v x y 1 (by decide)]
    · simp [e,inflate_value_majority v x y 2 (by decide)]
    · simpa [e,value,inflate] using h.y_floor
  · intro i hi j g hg
    have hi0 : i = 0 := Finset.mem_singleton.mp hi
    subst i
    simpa [e,value] using bare_heads_at_floor h 0 (by decide) hP hQ j g hg

private theorem bare_source_A_guards {v : Valuation} {x y : Good}
    {Y P Q : Finset Good} (h : BareState v x y Y P Q)
    {q : Good} (hq : q ∈ Q) (hnative : v 0 x < value v 0 (Q.erase q))
    (hP : HeadBound v 0 P (value v 0 (Q.erase q))) :
    ∀ j, HeadBound v 0
      ((![Y,P,Q,({x} : Finset Good)] : Agent → Finset Good) j) (value v 0 Q) := by
  intro j g hg
  have hwhole := value_erase_le v h.nonnegative 0 Q q hq
  have hx : v 0 x ≤ value v 0 Q := hnative.le.trans hwhole
  fin_cases j
  · exact (small_bundle_head_le_favorite v h.nonnegative 0 x
      (peaks31_majority h.favorite 0 (by decide)) Y h.y_card.le g hg).trans hx
  · exact (hP g hg).trans hwhole
  · exact value_erase_le v h.nonnegative 0 Q g hg
  · exact (small_bundle_head_le_favorite v h.nonnegative 0 x
      (peaks31_majority h.favorite 0 (by decide)) {x} (by simp) g hg).trans hx

/-- A largest obstructing source cannot be held by a subnative owner. -/
theorem bare_deficient_source_return {v : Valuation} {x y : Good}
    {Y P Q : Finset Good} (h : BareState v x y Y P Q)
    {q : Good} (hq : q ∈ Q) (hnative : v 0 x < value v 0 (Q.erase q))
    (hP : HeadBound v 0 P (value v 0 (Q.erase q)))
    (hdef : value v 2 Q ≤ v 2 x) : HasCompleteEFX v := by
  let e : Equiv.Perm Agent := Equiv.ofBijective
    (![2,1,3,0] : Agent → Agent) (by decide)
  apply custody_permute_return_except (peaks31_minority h.favorite) h.complete h.efx e {0}
  · intro i hi
    fin_cases i
    · exact False.elim (hi (by simp))
    · simp [e,inflate_value_majority v x y 1 (by decide)]
    · simpa [e,value,inflate_value_majority v x y 2 (by decide)] using hdef
    · simpa [e,value,inflate] using h.y_floor
  · intro i hi j g hg
    have hi0 : i = 0 := Finset.mem_singleton.mp hi
    subst i
    simpa [e] using bare_source_A_guards h hq hnative hP j g hg

/-- With the obstructing source given to A, the source holder at C can
take bare x whenever C pays both old pure packets from that floor. -/
theorem bare_source_holder_floor_return {v : Valuation} {x y : Good}
    {Y P Q : Finset Good} (h : BareState v x y Y P Q)
    {q : Good} (hq : q ∈ Q) (hnative : v 0 x < value v 0 (Q.erase q))
    (hPA : HeadBound v 0 P (value v 0 (Q.erase q)))
    (hPC : HeadBound v 2 P (v 2 x)) (hQC : HeadBound v 2 Q (v 2 x)) :
    HasCompleteEFX v := by
  let e : Equiv.Perm Agent := Equiv.ofBijective
    (![2,1,3,0] : Agent → Agent) (by decide)
  apply custody_permute_return_except (peaks31_minority h.favorite) h.complete h.efx e {0,2}
  · intro i hi
    fin_cases i
    · exact False.elim (hi (by simp))
    · simp [e,inflate_value_majority v x y 1 (by decide)]
    · exact False.elim (hi (by simp))
    · simpa [e,value,inflate] using h.y_floor
  · intro i hi j g hg
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · simpa [e] using bare_source_A_guards h hq hnative hPA j g hg
    · simpa [e,value] using bare_heads_at_floor h 2 (by decide) hPC hQC j g hg


/-- A selected maximum literal A-head orients the sole surviving source.
This proves the native self-head at C using the same-route four-pair portal,
including the balanced 3/3 subcase. -/
theorem bare_oriented_widthWitness {v : Valuation} {x y : Good}
    {Y P Q : Finset Good} (h : BareState v x y Y P Q) (hxy : x ≠ y)
    (hpos : ∀ i g, 0 < v i g) (hno : ¬ HasCompleteEFX v)
    {q : Good} (hq : q ∈ Q)
    (hmaxP : HeadBound v 0 P (value v 0 (Q.erase q)))
    (hmaxQ : HeadBound v 0 Q (value v 0 (Q.erase q))) :
    WidthWitness v (inflate v x y) x y Y P Q ∧
      ((P.card = 1 ∧ Q.card = 5) ∨ (P.card = 2 ∧ Q.card = 4) ∨
        (P.card = 3 ∧ Q.card = 3)) := by
  classical
  have hnativeA : v 0 x < value v 0 (Q.erase q) := by
    by_contra! hh
    have hPcap : HeadBound v 0 P (v 0 x) := fun g hg => (hmaxP g hg).trans hh
    have hQcap : HeadBound v 0 Q (v 0 x) := fun g hg => (hmaxQ g hg).trans hh
    exact hno (bare_A_floor_return h hPcap hQcap)
  have hwholeC : v 2 x < value v 2 Q := by
    by_contra! hh
    exact hno (bare_deficient_source_return h hq hnativeA hmaxP hh)
  have hdefP : value v 1 P < v 1 x := by
    by_contra! hh
    exact hno (bare_both_native_return h hxy hh hwholeC.le)
  have hnativeY : v 0 x < value v 0 Y :=
    hnativeA.trans_le (h.head_at_A 2 q hq)
  have hQthree : 3 ≤ Q.card := by
    by_contra! hh
    have hb := small_bundle_head_le_favorite v h.nonnegative 0 x
      (peaks31_majority h.favorite 0 (by decide)) Q (by omega) q hq
    exact (not_lt_of_ge hb) hnativeA
  have hsum := h.pure_card_sum
  have hPpos : 0 < P.card := by
    apply Finset.card_pos.mpr
    exact positive_efx_nonempty31 (inflate_positive hpos) h.complete h.efx 1
  have hselfC : ∃ g ∈ Q, v 2 x < value v 2 (Q.erase g) := by
    by_contra! hcapQ
    have hcapP : HeadBound v 2 P (v 2 x) := by
      intro p hp
      by_contra! hdebt
      have hPthree : 3 ≤ P.card := by
        by_contra! hh
        have hb := small_bundle_head_le_favorite v h.nonnegative 2 x
          (peaks31_majority h.favorite 2 (by decide)) P (by omega) p hp
        exact (not_lt_of_ge hb) hdebt
      have hcP : P.card = 3 := by omega
      have hcQ : Q.card = 3 := by omega
      have hpairQ : (Q.erase q).card = 2 := by
        rw [Finset.card_erase_of_mem hq,hcQ]
      have hpairP : (P.erase p).card = 2 := by
        rw [Finset.card_erase_of_mem hp,hcP]
      have hdis : Disjoint (Q.erase q) (P.erase p) := by
        apply Finset.disjoint_left.mpr
        intro g hgQ hgP
        exact Finset.disjoint_left.mp h.disjoint_PQ
          (Finset.mem_of_mem_erase hgP) (Finset.mem_of_mem_erase hgQ)
      have hxavoid : x ∉ Q.erase q ∪ P.erase p := by
        intro hx
        rcases Finset.mem_union.mp hx with hh | hh
        · exact h.x_not_Q (Finset.mem_of_mem_erase hh)
        · exact h.x_not_P (Finset.mem_of_mem_erase hh)
      have hyavoid : y ∉ Q.erase q ∪ P.erase p := by
        intro hy
        rcases Finset.mem_union.mp hy with hh | hh
        · exact h.y_not_Q (Finset.mem_of_mem_erase hh)
        · exact h.y_not_P (Finset.mem_of_mem_erase hh)
      obtain ⟨Z,g,hs⟩ := seed_of_two_paid_banks
        (p := (![x,x,x,y] : Agent → Good)) h.nonnegative
        (a := 0) (b := 2) (c := 1) (d := 3)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (Q.erase q) (P.erase p) hpairQ hpairP hdis
        hnativeA.le hdebt.le hxavoid hyavoid hxy
      exact hno (complete_four_paid_pairs h.nonnegative h.favorite hs)
    exact hno (bare_source_holder_floor_return h hq hnativeA hmaxP hcapP hcapQ)
  refine ⟨?_,?_⟩
  · exact {
      nonnegative := h.nonnegative
      favorite := h.favorite
      majority := fun i hi g => inflate_majority v x y i hi g
      other := fun g hg => inflate_off v x y 3 g hg
      raised := inflate_at v x y
      complete := h.complete
      efx := h.efx
      y_mem := h.y_mem
      y_card := h.y_card
      y_native := hnativeY.le
      p_deficient := hdefP
      nativeHeadA := ⟨q,hq,hnativeA⟩
      nativeHeadC := hselfC }
  · omega


end Pro31ThreeAgainstOne
