import EFXFourThird.PaddedNativeGuards

/-! Initial physical stocks and the first two exact ports of the pinned
shifted-Hall transfer, before the cutter's first pure-head refusal. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

/-- A literal deletion from a small packet is empty or one actual atom. -/
theorem literal_small_packet_head_from_atom_caps
    {v : Valuation} (_hn : Nonnegative v) (i : Agent) (S : Finset Good) (r : ℝ)
    (hSize : S.card ≤ 2) (hNonnegative : 0 ≤ r) (budget : ∀ t ∈ S, v i t ≤ r) :
    ∀ g ∈ S, value v i (S.erase g) ≤ r := by
  intro g hg
  have hs : (S.erase g).card ≤ 1 := by
    rw [Finset.card_erase_of_mem hg]
    omega
  have hc : (S.erase g).card = 0 ∨ (S.erase g).card = 1 := by omega
  rcases hc with h | h
  · rw [Finset.card_eq_zero.mp h]
    simpa [value] using hNonnegative
  · obtain ⟨t,ht⟩ := Finset.card_eq_one.mp h
    have mem : t ∈ S := Finset.mem_of_mem_erase (show t ∈ S.erase g by rw [ht]; simp)
    rw [ht]
    simpa [value] using budget t mem

structure ShiftedHallPaid (v : Valuation) (x y z p q : Good) : Prop where
  q_mem : q ∈ threeTails x y z
  p_mem : p ∈ (threeTails x y z).erase q
  c_floor : v 2 y ≤ value v 2 (((threeTails x y z).erase q).erase p)
  b_heads : ∀ t ∈ ((threeTails x y z).erase q).erase p,
    value v 1 ((((threeTails x y z).erase q).erase p).erase t) ≤ v 1 y + v 1 p
  d_heads : ∀ t ∈ ((threeTails x y z).erase q).erase p,
    value v 3 ((((threeTails x y z).erase q).erase p).erase t) ≤ v 3 z + v 3 q

theorem shifted_hall_physical_bank
    {v : Valuation} {x y z p q : Good} (ctx : OrientedThreeAnchors v x y z)
    (h : ShiftedHallPaid v x y z p q) :
    let T := ((threeTails x y z).erase q).erase p
    ScalarStock (insert y ((threeTails x y z).erase q)) ({y,p} : Finset Good) T ∧
      T.card = 4 ∧ Complete (![{x},{y,p},T,{z,q}] : Agent → Finset Good) := by
  dsimp
  let M := (threeTails x y z).erase q
  let T := M.erase p
  have Tcard : T.card = 4 := by
    change (((threeTails x y z).erase q).erase p).card = 4
    rw [Finset.card_erase_of_mem h.p_mem,Finset.card_erase_of_mem h.q_mem,
      threeTails_card x y z ctx.xy ctx.xz ctx.yz]
  have hyM : y ∉ M := fun hy => (threeTails_avoids (Finset.mem_of_mem_erase hy)).2.1 rfl
  have h0 : ScalarStock (insert y M) ({y} : Finset Good) M :=
    ⟨Finset.disjoint_singleton_left.mpr hyM,by simp⟩
  have stock : ScalarStock (insert y M) ({y,p} : Finset Good) T := by
    simpa only [Finset.pair_comm] using h0.transfer h.p_mem
  exact ⟨stock,Tcard,complete_padded_native_cut ctx.xy ctx.xz ctx.yz h.q_mem stock⟩

/-- The original shifted Hall arrangement works when A bare does not
refuse an actual T head. This proof needs no additional order at A. -/
theorem shifted_hall_complete_if_A_pays
    {v : Valuation} {x y z p q : Good} (ctx : OrientedThreeAnchors v x y z)
    (h : ShiftedHallPaid v x y z p q)
    (aHeads : ∀ t ∈ ((threeTails x y z).erase q).erase p,
      value v 0 ((((threeTails x y z).erase q).erase p).erase t) ≤ v 0 x) :
    HasCompleteEFX v := by
  let T := ((threeTails x y z).erase q).erase p
  let B : Finset Good := {y,p}
  let D : Finset Good := {z,q}
  let X : Agent → Finset Good := ![{x},B,T,D]
  obtain ⟨stock,_,hStock⟩ := shifted_hall_physical_bank ctx h
  have hyp : y ≠ p := (threeTails_avoids (Finset.mem_of_mem_erase h.p_mem)).2.1.symm
  have hzq : z ≠ q := (threeTails_avoids h.q_mem).2.2.symm
  have hd : D.card = 2 := by simp [D,Finset.card_insert_of_notMem,hzq]
  have hb : B.card = 2 := by simp [B,Finset.card_insert_of_notMem,hyp]
  have bTot : value v 1 B = v 1 y + v 1 p := value_physical_pair v 1 hyp
  have dTot : value v 3 D = v 3 z + v 3 q := value_physical_pair v 3 hzq
  have bFloor : v 1 y ≤ value v 1 B := by linarith [ctx.nonnegative 1 p]
  have dFloor : v 3 z ≤ value v 3 D := by linarith [ctx.nonnegative 3 q]
  have dAtom : ∀ t ∈ D, v 1 t ≤ v 1 y := by
    intro t ht
    rcases Finset.mem_insert.mp ht with he | he
    · rw [he]; exact ctx.anchor_order
    · rw [Finset.mem_singleton.mp he]; exact ctx.pure_ceiling q h.q_mem
  refine ⟨X,hStock,?_⟩
  intro i j g hg
  fin_cases j
  · have he : g = x := by simpa [X] using hg
    subst g
    simpa [X,value] using value_nonnegative v ctx.nonnegative i (X i)
  · change g ∈ B at hg
    fin_cases i
    · simpa [X,value] using small_bundle_head_le_favorite v ctx.nonnegative 0 x (ctx.favorites 0) B hb.le g hg
    · exact value_erase_le v ctx.nonnegative 1 B g hg
    · exact (small_bundle_head_le_favorite v ctx.nonnegative 2 y (ctx.favorites 2) B hb.le g hg).trans h.c_floor
    · exact (small_bundle_head_le_favorite v ctx.nonnegative 3 z (ctx.favorites 3) B hb.le g hg).trans dFloor
  · change g ∈ T at hg
    fin_cases i
    · simpa [X,value] using aHeads g hg
    · change value v 1 (T.erase g) ≤ value v 1 B
      rw [bTot]; exact h.b_heads g hg
    · exact value_erase_le v ctx.nonnegative 2 T g hg
    · change value v 3 (T.erase g) ≤ value v 3 D
      rw [dTot]; exact h.d_heads g hg
  · change g ∈ D at hg
    fin_cases i
    · simpa [X,value] using small_bundle_head_le_favorite v ctx.nonnegative 0 x (ctx.favorites 0) D hd.le g hg
    · exact literal_small_packet_head_from_atom_caps ctx.nonnegative 1 D _ hd.le
        (value_nonnegative v ctx.nonnegative 1 B) (fun t ht => (dAtom t ht).trans bFloor) g hg
    · exact (small_bundle_head_le_favorite v ctx.nonnegative 2 y (ctx.favorites 2) D hd.le g hg).trans h.c_floor
    · exact value_erase_le v ctx.nonnegative 3 D g hg

private theorem shifted_hall_swap_middle {A B C D : Finset Good}
    (h : Complete (![A,B,C,D] : Agent → Finset Good)) :
    Complete (![A,C,B,D] : Agent → Finset Good) := by
  intro g
  obtain ⟨i,hi,hu⟩ := h g
  let e := Equiv.swap (1 : Agent) 2
  have he (j : Agent) : (![A,C,B,D] : Agent → Finset Good) j =
      (![A,B,C,D] : Agent → Finset Good) (e j) := by
    fin_cases j <;> rfl
  refine ⟨e.symm i,?_ ,?_⟩
  · change g ∈ (![A,C,B,D] : Agent → Finset Good) (e.symm i)
    rw [he,Equiv.apply_symm_apply]; exact hi
  · intro j hj
    apply e.injective
    rw [Equiv.apply_symm_apply]
    change g ∈ (![A,C,B,D] : Agent → Finset Good) j at hj
    rw [he] at hj
    exact hu (e j) hj

/-- Spend an actual pure quartet head at A. Only the physical stock,
the C invoice and the surviving D invoice are used. -/
theorem shifted_hall_A_spend_from_stock
    {v : Valuation} {x y z p q r : Good} (ctx : OrientedThreeAnchors v x y z)
    (T : Finset Good) (tc : T.card = 4) (hPure : T ⊆ threeTails x y z)
    (hPureP : p ∈ threeTails x y z) (hPureQ : q ∈ threeTails x y z)
    (hOld : Complete (![{x},{y,p},T,{z,q}] : Agent → Finset Good))
    (dHeads : ∀ t ∈ T, value v 3 (T.erase t) ≤ v 3 z + v 3 q)
    (hr : r ∈ T) (ha : v 0 x < value v 0 (T.erase r))
    (hc : ∀ t ∈ T.erase r, value v 2 ((T.erase r).erase t) ≤ v 2 y + v 2 p) :
    HasCompleteEFX v := by
  let A := T.erase r
  let B : Finset Good := {x,r}
  let C : Finset Good := {y,p}
  let D : Finset Good := {z,q}
  let X : Agent → Finset Good := ![A,B,C,D]
  have hxT : x ∉ T := fun hh => (threeTails_avoids (hPure hh)).1 rfl
  have hxr := (threeTails_avoids (hPure hr)).1.symm
  have hyp := (threeTails_avoids hPureP).2.1.symm
  have hzq := (threeTails_avoids hPureQ).2.2.symm
  have hStock0 : ScalarStock (insert x T) ({x} : Finset Good) T :=
    ⟨Finset.disjoint_singleton_left.mpr hxT,by simp⟩
  have hStock1 : ScalarStock (insert x T) A B := by
    change ScalarStock (insert x T) (T.erase r) ({x,r} : Finset Good)
    rw [show ({x,r} : Finset Good) = {r,x} from Finset.pair_comm x r]
    exact (hStock0.transfer hr).symm
  have hStock : Complete X :=
    complete_recut_first_two (shifted_hall_swap_middle hOld) hStock0 hStock1
  have hAc : A.card = 3 := by rw [Finset.card_erase_of_mem hr,tc]
  have hBc : B.card = 2 := by simp [B,Finset.card_insert_of_notMem,hxr]
  have hCc : C.card = 2 := by simp [C,Finset.card_insert_of_notMem,hyp]
  have hDc : D.card = 2 := by simp [D,Finset.card_insert_of_notMem,hzq]
  have bFloor : v 1 x ≤ value v 1 B := by rw [value_physical_pair v 1 hxr]; linarith [ctx.nonnegative 1 r]
  have cTot : value v 2 C = v 2 y + v 2 p := value_physical_pair v 2 hyp
  have dTot : value v 3 D = v 3 z + v 3 q := value_physical_pair v 3 hzq
  have floor (i : Agent) : v i (threeAnchors x y z i) ≤ value v i (X i) := by
    fin_cases i
    · exact ha.le
    · exact bFloor
    · change v 2 y ≤ value v 2 C
      linarith [ctx.nonnegative 2 p]
    · change v 3 z ≤ value v 3 D
      linarith [ctx.nonnegative 3 q]
  refine ⟨X,hStock,?_⟩
  intro i j g hg
  fin_cases j
  · change g ∈ A at hg
    have ac : (A.erase g).card = 2 := by rw [Finset.card_erase_of_mem hg,hAc]
    have pure : A.erase g ⊆ threeTails x y z :=
      (Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans hPure)
    fin_cases i
    · exact value_erase_le v ctx.nonnegative 0 A g hg
    · exact (three_anchors_shared_pure_pair_caps ctx.nonnegative x y z ctx.xy ctx.xz ctx.yz
        ctx.no_seed 1 (Or.inr rfl) (A.erase g) pure ac).le.trans bFloor
    · change value v 2 (A.erase g) ≤ value v 2 C
      rw [cTot]; exact hc g hg
    · change value v 3 (A.erase g) ≤ value v 3 D
      rw [dTot]
      exact (value_erase_le v ctx.nonnegative 3 A g hg).trans (dHeads r hr)
  · exact (small_bundle_head_le_favorite v ctx.nonnegative i _ (ctx.favorites i) B hBc.le g hg).trans (floor i)
  · exact (small_bundle_head_le_favorite v ctx.nonnegative i _ (ctx.favorites i) C hCc.le g hg).trans (floor i)
  · exact (small_bundle_head_le_favorite v ctx.nonnegative i _ (ctx.favorites i) D hDc.le g hg).trans (floor i)

/-- The actual first shifted Hall crop. An expensive A head is spent at A
and its physical omission is retained by B together with x. -/
theorem shifted_hall_first_A_spend
    {v : Valuation} {x y z p q r : Good} (ctx : OrientedThreeAnchors v x y z)
    (h : ShiftedHallPaid v x y z p q)
    (hr : r ∈ ((threeTails x y z).erase q).erase p)
    (ha : v 0 x < value v 0 ((((threeTails x y z).erase q).erase p).erase r))
    (hc : ∀ t ∈ (((threeTails x y z).erase q).erase p).erase r,
      value v 2 (((((threeTails x y z).erase q).erase p).erase r).erase t) ≤ v 2 y + v 2 p) :
    HasCompleteEFX v := by
  obtain ⟨_,tc,hOld⟩ := shifted_hall_physical_bank ctx h
  apply shifted_hall_A_spend_from_stock ctx _ tc
    ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
    (Finset.mem_of_mem_erase h.p_mem) h.q_mem hOld h.d_heads hr ha hc

end EFXFourThird
