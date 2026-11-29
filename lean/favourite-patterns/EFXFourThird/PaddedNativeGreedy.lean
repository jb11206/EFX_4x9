import EFXFourThird.ThreeAnchorRouter

/-! The actual C-greedy physical split in the pinned padded-native exit.
A donation considers real whole prices and, at equality, shorter width. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

def GreedyLeft (v : Valuation) (i : Agent) (A B : Finset Good) : Prop :=
  value v i A < value v i B ∨ (value v i A = value v i B ∧ A.card ≤ B.card)

noncomputable def greedyPhysicalAppend
    (v : Valuation) (i : Agent) (t : Good) (P : Finset Good × Finset Good) :
    Finset Good × Finset Good := by
  classical
  exact if GreedyLeft v i P.1 P.2 then (insert t P.1,P.2) else (P.1,insert t P.2)

private theorem greedy_cheaper_left
    {v : Valuation} {i : Agent} {A B : Finset Good} (h : GreedyLeft v i A B) :
    value v i A ≤ value v i B := by
  rcases h with h | h
  · exact h.le
  · exact h.1.le

private theorem greedy_cheaper_right
    {v : Valuation} {i : Agent} {A B : Finset Good} (h : ¬ GreedyLeft v i A B) :
    value v i B ≤ value v i A := by
  by_contra! he
  exact h (Or.inl he)

theorem ScalarStock.donate_new_left
    {A B S : Finset Good} (h : ScalarStock S A B) {t : Good} (ht : t ∉ S) :
    ScalarStock (insert t S) (insert t A) B := by
  refine ⟨?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro a ha hb
    rcases Finset.mem_insert.mp ha with he | ha
    · exact ht (he ▸ h.right_subset hb)
    · exact Finset.disjoint_left.mp h.disjoint ha hb
  · rw [← h.union_eq]
    ext a
    simp

/-- Donating a physical cheapest good to the cheaper side preserves the
scalar deletion tests, including a zero-price donation or deletion. -/
theorem ScalarIsEFX.donate_cheapest_left
    {v : Valuation} (hn : Nonnegative v) {i : Agent} {A B : Finset Good} {t : Good}
    (hs : ScalarIsEFX v i A B) (ht : t ∉ A)
    (hcheap : value v i A ≤ value v i B)
    (htmin : ∀ a ∈ A, v i t ≤ v i a) :
    ScalarIsEFX v i (insert t A) B := by
  constructor
  · intro a ha
    by_cases he : a = t
    · subst a
      rw [Finset.erase_insert ht]
      exact hcheap
    · have hA : a ∈ A := (Finset.mem_insert.mp ha).resolve_left he
      rw [Finset.erase_insert_of_ne (Ne.symm he),value_insert]
      · linarith [value_erase v i a A hA,htmin a hA]
      · exact fun h => ht (Finset.mem_of_mem_erase h)
  · intro a ha
    exact (hs.2 a ha).trans (value_subset_monotone hn i (Finset.subset_insert _ _))

structure GreedyPhysicalInvariant (v : Valuation) (i : Agent) (f : Good)
    (S : Finset Good) (P : Finset Good × Finset Good) : Prop where
  stock : ScalarStock S P.1 P.2
  scalar : ScalarIsEFX v i P.1 P.2
  floorLeft : v i f ≤ value v i P.1
  floorRight : v i f ≤ value v i P.2

theorem GreedyPhysicalInvariant.append
    {v : Valuation} (hn : Nonnegative v) {i : Agent} {f t : Good}
    {S : Finset Good} {A B : Finset Good}
    (h : GreedyPhysicalInvariant v i f S (A,B)) (ht : t ∉ S)
    (hmin : ∀ a ∈ S, v i t ≤ v i a) :
    GreedyPhysicalInvariant v i f (insert t S) (greedyPhysicalAppend v i t (A,B)) := by
  classical
  unfold greedyPhysicalAppend
  split
  · rename_i hLeft
    exact ⟨h.stock.donate_new_left ht,
      h.scalar.donate_cheapest_left hn (fun hA => ht (h.stock.left_subset hA))
        (greedy_cheaper_left hLeft) (fun a ha => hmin a (h.stock.left_subset ha)),
      h.floorLeft.trans (value_subset_monotone hn i (Finset.subset_insert _ _)),h.floorRight⟩
  · rename_i hRight
    exact ⟨(h.stock.symm.donate_new_left ht).symm,
      (h.scalar.symm.donate_cheapest_left hn (fun hB => ht (h.stock.right_subset hB))
        (greedy_cheaper_right hRight) (fun b hb => hmin b (h.stock.right_subset hb))).symm,
      h.floorLeft,h.floorRight.trans (value_subset_monotone hn i (Finset.subset_insert _ _))⟩

/-- Each actual atom of a top pair is at least as costly as a physical
outside atom: otherwise replace just that atom and contradict maximality. -/
theorem top_pair_members_dominate_outside
    {v : Valuation} {i : Agent} {L P : Finset Good}
    (hPL : P ⊆ L) (hPc : P.card = 2)
    (hMax : ∀ K : Finset Good, K ⊆ L → K.card = 2 → value v i K ≤ value v i P)
    (t : Good) (ht : t ∈ L) (hnt : t ∉ P) (a : Good) (ha : a ∈ P) :
    v i t ≤ v i a := by
  have hErase : t ∉ P.erase a := fun h => hnt (Finset.mem_of_mem_erase h)
  have hSub : insert t (P.erase a) ⊆ L :=
    Finset.insert_subset_iff.mpr ⟨ht,(Finset.erase_subset _ _).trans hPL⟩
  have hc : (insert t (P.erase a)).card = 2 := by
    rw [Finset.card_insert_of_notMem hErase,Finset.card_erase_of_mem ha,hPc]
  have hPrice := hMax _ hSub hc
  rw [value_insert v i t (P.erase a) hErase] at hPrice
  linarith [value_erase v i a P ha]

/-- The output shape remembers all three ordered physical leftover tails.
The two balanced bullet orientations are the actual two possible cuts. -/
inductive PaddedGreedyShape (P : Finset Good) (y a b c : Good) :
    Finset Good → Finset Good → Prop
  | yWide : PaddedGreedyShape P y a b c P (insert c (insert b ({y,a} : Finset Good)))
  | balancedB : PaddedGreedyShape P y a b c (insert b P) (insert c ({y,a} : Finset Good))
  | balancedC : PaddedGreedyShape P y a b c (insert c P) (insert b ({y,a} : Finset Good))
  | pWide : PaddedGreedyShape P y a b c (insert c (insert b P)) ({y,a} : Finset Good)

set_option maxHeartbeats 1200000 in
/-- This is the pinned P | y cut, followed by the three physical
C-ranked donations. It does not use an arbitrary existence cut. -/
theorem padded_native_actual_greedy
    {v : Valuation} {x y z : Good} (ctx : OrientedThreeAnchors v x y z)
    (r : Good) (P : Finset Good) (h : PaddedNative v (threeTails x y z) y z r P) :
    ∃ (a b c : Good) (U V : Finset Good),
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ({a,b,c} : Finset Good) = (threeTails x y z).erase r \ P ∧
      v 2 b ≤ v 2 a ∧ v 2 c ≤ v 2 b ∧
      GreedyPhysicalInvariant v 2 y (insert y ((threeTails x y z).erase r)) (U,V) ∧
      PaddedGreedyShape P y a b c U V := by
  classical
  let L := threeTails x y z
  let N := L.erase r
  let R := N \ P
  have hN : N.card = 5 := by
    rw [Finset.card_erase_of_mem h.pad_mem,threeTails_card x y z ctx.xy ctx.xz ctx.yz]
  have hR : R.card = 3 := by rw [Finset.card_sdiff_of_subset h.pair_sub,hN,h.pair_size]
  obtain ⟨a,ha,hA⟩ := Finset.exists_max_image R (v 2) (Finset.card_pos.mp (by omega))
  let R1 := R.erase a
  have hR1 : R1.card = 2 := by rw [Finset.card_erase_of_mem ha,hR]
  obtain ⟨b,hb,hB⟩ := Finset.exists_max_image R1 (v 2) (Finset.card_pos.mp (by omega))
  let R2 := R1.erase b
  have hR2 : R2.card = 1 := by rw [Finset.card_erase_of_mem hb,hR1]
  obtain ⟨c,hc⟩ := Finset.card_eq_one.mp hR2
  have cR2 : c ∈ R2 := by simp [hc]
  have cR1 : c ∈ R1 := Finset.mem_of_mem_erase cR2
  have cR : c ∈ R := Finset.mem_of_mem_erase cR1
  have bR : b ∈ R := Finset.mem_of_mem_erase hb
  have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
  have hac : a ≠ c := (Finset.mem_erase.mp cR1).1.symm
  have hbc : b ≠ c := (Finset.mem_erase.mp cR2).1.symm
  have ab : v 2 b ≤ v 2 a := hA b bR
  have bc : v 2 c ≤ v 2 b := hB c cR1
  have hsplit : ({a,b,c} : Finset Good) = R := by
    rw [← hc]
    change insert a (insert b (R1.erase b)) = R
    rw [Finset.insert_erase hb,Finset.insert_erase ha]
  have hYP : y ∉ P := fun ht => (threeTails_avoids
    (Finset.mem_of_mem_erase (h.pair_sub ht))).2.1 rfl
  have rNative (t : Good) (ht : t ∈ R) : t ≠ y ∧ t ∉ P ∧ t ∈ N := by
    obtain ⟨hTN,hTP⟩ := Finset.mem_sdiff.mp ht
    exact ⟨(threeTails_avoids (Finset.mem_of_mem_erase hTN)).2.1,hTP,hTN⟩
  have hY : Favorite v 2 y := ctx.favorites 2
  have start : GreedyPhysicalInvariant v 2 y (insert y P) (P,{y}) := by
    refine ⟨⟨by simp [hYP],by ext t; simp⟩, ?_,h.c_paid,by simp [value]⟩
    constructor
    · intro t ht
      simpa [value] using small_bundle_head_le_favorite v ctx.nonnegative 2 y hY P h.pair_size.le t ht
    · intro t ht
      have mag : t = y := Finset.mem_singleton.mp ht
      subst t
      simpa [value] using value_nonnegative v ctx.nonnegative 2 P
  have anew : a ∉ insert y P := by
    have hA' := rNative a ha
    simp [hA'.1,hA'.2.1]
  have aMin : ∀ t ∈ insert y P, v 2 a ≤ v 2 t := by
    intro t ht
    rcases Finset.mem_insert.mp ht with hh | hh
    · rw [hh]; exact hY a
    · exact top_pair_members_dominate_outside h.pair_sub h.pair_size h.c_greatest_pair
        a (rNative a ha).2.2 (rNative a ha).2.1 t hh
  have afirst : ¬ GreedyLeft v 2 P ({y} : Finset Good) := by
    intro he
    rcases he with hlt | ⟨_,hc⟩
    · have hp := h.c_paid
      simp only [value,Finset.sum_singleton] at hlt
      exact (not_lt_of_ge hp) hlt
    · rw [h.pair_size,Finset.card_singleton] at hc
      omega
  have g1 : GreedyPhysicalInvariant v 2 y (insert a (insert y P)) (P,{y,a}) := by
    have hh := start.append ctx.nonnegative anew aMin
    have he : greedyPhysicalAppend v 2 a (P,{y}) = (P,{y,a}) := by
      simp [greedyPhysicalAppend,afirst,Finset.pair_comm]
    rw [he] at hh
    exact hh
  have bnew : b ∉ insert a (insert y P) := by
    have hB' := rNative b bR
    simp [hab.symm,hB'.1,hB'.2.1]
  have bMin : ∀ t ∈ insert a (insert y P), v 2 b ≤ v 2 t := by
    intro t ht
    simp only [Finset.mem_insert] at ht
    rcases ht with he | he | he
    · rw [he]; exact ab
    · rw [he]; exact hY b
    · exact top_pair_members_dominate_outside h.pair_sub h.pair_size h.c_greatest_pair
        b (rNative b bR).2.2 (rNative b bR).2.1 t he
  have cnew : c ∉ insert b (insert a (insert y P)) := by
    have hC := rNative c cR
    simp [hbc.symm,hac.symm,hC.1,hC.2.1]
  have cMin : ∀ t ∈ insert b (insert a (insert y P)), v 2 c ≤ v 2 t := by
    intro t ht
    simp only [Finset.mem_insert] at ht
    rcases ht with he | he | he | he
    · rw [he]; exact bc
    · rw [he]; exact bc.trans ab
    · rw [he]; exact hY c
    · exact top_pair_members_dominate_outside h.pair_sub h.pair_size h.c_greatest_pair
        c (rNative c cR).2.2 (rNative c cR).2.1 t he
  have hs : insert c (insert b (insert a (insert y P))) = insert y N := by
    ext t
    have hcR : t ∈ R ↔ t = a ∨ t = b ∨ t = c := by rw [← hsplit]; simp
    simp only [Finset.mem_insert]
    by_cases ht : t ∈ N
    · by_cases he : t ∈ P
      · simp [ht,he]
      · have hd := hcR.mp (Finset.mem_sdiff.mpr ⟨ht,he⟩)
        tauto
    · have hp' : t ∉ P := fun ht' => ht (h.pair_sub ht')
      have ha' : t ≠ a := fun he => ht (he.symm ▸ (rNative a ha).2.2)
      have hb' : t ≠ b := fun he => ht (he.symm ▸ (rNative b bR).2.2)
      have hc' : t ≠ c := fun he => ht (he.symm ▸ (rNative c cR).2.2)
      simp [ht,hp',ha',hb',hc']
  have chooseB := g1.append ctx.nonnegative bnew bMin
  by_cases bleft : GreedyLeft v 2 P ({y,a} : Finset Good)
  · rw [show greedyPhysicalAppend v 2 b (P,{y,a}) = (insert b P,{y,a}) by
      simp [greedyPhysicalAppend,bleft]] at chooseB
    have chooseC := chooseB.append ctx.nonnegative cnew cMin
    by_cases cleft : GreedyLeft v 2 (insert b P) ({y,a} : Finset Good)
    · rw [show greedyPhysicalAppend v 2 c (insert b P,{y,a}) = (insert c (insert b P),{y,a}) by
        simp [greedyPhysicalAppend,cleft],hs] at chooseC
      exact ⟨a,b,c,_,_,hab,hac,hbc,hsplit,ab,bc,chooseC,PaddedGreedyShape.pWide⟩
    · rw [show greedyPhysicalAppend v 2 c (insert b P,{y,a}) = (insert b P,insert c ({y,a} : Finset Good)) by
        simp [greedyPhysicalAppend,cleft],hs] at chooseC
      exact ⟨a,b,c,_,_,hab,hac,hbc,hsplit,ab,bc,chooseC,PaddedGreedyShape.balancedB⟩
  · rw [show greedyPhysicalAppend v 2 b (P,{y,a}) = (P,insert b ({y,a} : Finset Good)) by
      simp [greedyPhysicalAppend,bleft]] at chooseB
    have chooseC := chooseB.append ctx.nonnegative cnew cMin
    by_cases cleft : GreedyLeft v 2 P (insert b ({y,a} : Finset Good))
    · rw [show greedyPhysicalAppend v 2 c (P,insert b ({y,a} : Finset Good)) = (insert c P,insert b ({y,a} : Finset Good)) by
        simp [greedyPhysicalAppend,cleft],hs] at chooseC
      exact ⟨a,b,c,_,_,hab,hac,hbc,hsplit,ab,bc,chooseC,PaddedGreedyShape.balancedC⟩
    · rw [show greedyPhysicalAppend v 2 c (P,insert b ({y,a} : Finset Good)) = (P,insert c (insert b ({y,a} : Finset Good))) by
        simp [greedyPhysicalAppend,cleft],hs] at chooseC
      exact ⟨a,b,c,_,_,hab,hac,hbc,hsplit,ab,bc,chooseC,PaddedGreedyShape.yWide⟩

end EFXFourThird
