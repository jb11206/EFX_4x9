import Pro211HigherCap.UpperPaidTriplet

namespace Pro211HigherCap
open EFXFourThird EFXThirdMethod.Foundation

theorem upper_quad_A_stock (s : Good) (hs : s∈upperStock) :
    Complete (![upperStock.erase s, ({0,s}:Finset Good), {1}, {3,4}] :
      Agent → Finset Good) := by
  classical
  obtain ⟨s0,s1,s3,s4⟩ := upper_stock_avoids s hs
  let T := upperStock.erase s
  have sub : T⊆upperStock := Finset.erase_subset _ _
  have n0 : 0∉T := fun w => (upper_stock_avoids 0 (sub w)).1 rfl
  have n1 : 1∉T := fun w => (upper_stock_avoids 1 (sub w)).2.1 rfl
  have n3 : 3∉T := fun w => (upper_stock_avoids 3 (sub w)).2.2.1 rfl
  have n4 : 4∉T := fun w => (upper_stock_avoids 4 (sub w)).2.2.2 rfl
  have ns : s∉T := Finset.notMem_erase _ _
  have AB : Disjoint T ({0,s}:Finset Good) := by
    simp [Finset.disjoint_insert_right,n0,ns]
  have AC : Disjoint T ({1}:Finset Good) := by simp [n1]
  have AD : Disjoint T ({3,4}:Finset Good) := by
    simp [Finset.disjoint_insert_right,n3,n4]
  have BC : Disjoint ({0,s}:Finset Good) ({1}:Finset Good) := by simp [Ne.symm s1]
  have BD : Disjoint ({0,s}:Finset Good) ({3,4}:Finset Good) := by
    simp [Finset.disjoint_insert_right,Ne.symm s3,Ne.symm s4]
  have CD : Disjoint ({1}:Finset Good) ({3,4}:Finset Good) := by decide
  have tc : T.card=4 := by
    change (upperStock.erase s).card=4
    rw [Finset.card_erase_of_mem hs,show upperStock.card=5 by unfold upperStock; decide]
  apply complete_of_disjoint_card
  · intro i j ij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact (ij rfl).elim
      | exact AB | exact AB.symm
      | exact AC | exact AC.symm
      | exact AD | exact AD.symm
      | exact BC | exact BC.symm
      | exact BD | exact BD.symm
      | exact CD | exact CD.symm
  · rw [Fin.sum_univ_four]
    change T.card+({0,s}:Finset Good).card+({1}:Finset Good).card+({3,4}:Finset Good).card=9
    simp [tc,Ne.symm s0]

theorem upper_high_present_A {v : Valuation} (h : NativeNumeric v)
    (s : Good) (hs : s∈upperStock)
    (paid : v 0 0<value v 0 (upperStock.erase s))
    (bCap : NativeZThreeCap v 1)
    (cCap : ∀ U : Finset Good, U⊆upperStock → U.card=3 → value v 2 U≤v 2 1)
    (dCap : ∀ U : Finset Good, U⊆upperStock → U.card=3 → value v 3 U≤v 3 3+v 3 4) :
    HasCompleteEFX v := by
  classical
  let T := upperStock.erase s
  let X : Agent → Finset Good := ![T,{0,s},{1},{3,4}]
  have stock : Complete X := upper_quad_A_stock s hs
  have s0 := (upper_stock_avoids s hs).1
  have tc : T.card=4 := by
    change (upperStock.erase s).card=4
    rw [Finset.card_erase_of_mem hs,show upperStock.card=5 by unfold upperStock; decide]
  have Bprice : value v 1 ({0,s}:Finset Good)=v 1 0+v 1 s :=
    value_physical_pair v 1 (Ne.symm s0)
  have Dprice : value v 3 ({3,4}:Finset Good)=v 3 3+v 3 4 :=
    value_physical_pair v 3 (by decide)
  have floors (i : Agent) : v i (threeAnchors 0 1 2 i)≤value v i (X i) := by
    fin_cases i
    · exact paid.le
    · change v 1 0≤value v 1 ({0,s}:Finset Good)
      rw [Bprice]
      linarith [h.nonnegative 1 s]
    · change v 2 1≤value v 2 ({1}:Finset Good)
      simp [value]
    · change v 3 2≤value v 3 ({3,4}:Finset Good)
      rw [Dprice]
      exact h.d_paid.le
  have small (i j : Agent) (c : (X j).card≤2) (g : Good) (hg : g∈X j) :
      value v i ((X j).erase g)≤value v i (X i) :=
    (small_bundle_head_le_favorite v h.nonnegative i _ (h.favorites i) (X j) c g hg).trans (floors i)
  refine ⟨X,stock,?_⟩
  intro i j g hg
  fin_cases j
  · change g∈T at hg
    have sub : T.erase g⊆upperStock := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have card : (T.erase g).card=3 := by rw [Finset.card_erase_of_mem hg,tc]
    fin_cases i
    · exact value_erase_le v h.nonnegative 0 T g hg
    · exact (bCap (T.erase g) sub card).trans (floors 1)
    · exact (cCap (T.erase g) sub card).trans (floors 2)
    · change value v 3 (T.erase g)≤value v 3 ({3,4}:Finset Good)
      rw [Dprice]
      exact dCap (T.erase g) sub card
  · apply small i 1 _ g hg
    change ({0,s}:Finset Good).card≤2
    simp [Ne.symm s0]
  · exact small i 2 (by change ({1}:Finset Good).card≤2; decide) g hg
  · exact small i 3 (by change ({3,4}:Finset Good).card≤2; decide) g hg


theorem upper_quad_BC_stocks (s : Good) (hs : s∈upperStock) :
    Complete (![({0}:Finset Good), {1,s}, upperStock.erase s, {3,4}] :
      Agent → Finset Good) ∧
    Complete (![({0}:Finset Good), upperStock.erase s, {1,s}, {3,4}] :
      Agent → Finset Good) := by
  classical
  obtain ⟨s0,s1,s3,s4⟩ := upper_stock_avoids s hs
  let T := upperStock.erase s
  let E : Finset Good := {1,s}
  let P : Finset Good := {3,4}
  have sub : T⊆upperStock := Finset.erase_subset _ _
  have n0 : 0∉T := fun w => (upper_stock_avoids 0 (sub w)).1 rfl
  have n1 : 1∉T := fun w => (upper_stock_avoids 1 (sub w)).2.1 rfl
  have n3 : 3∉T := fun w => (upper_stock_avoids 3 (sub w)).2.2.1 rfl
  have n4 : 4∉T := fun w => (upper_stock_avoids 4 (sub w)).2.2.2 rfl
  have ns : s∉T := Finset.notMem_erase _ _
  have ae : Disjoint ({0}:Finset Good) E := by simp [E,Ne.symm s0]
  have at' : Disjoint ({0}:Finset Good) T := by simp [n0]
  have ap : Disjoint ({0}:Finset Good) P := by decide
  have et : Disjoint E T := by simp [E,Finset.disjoint_insert_left,n1,ns]
  have ep : Disjoint E P := by
    simp [E,P,Finset.disjoint_insert_right,Ne.symm s3,Ne.symm s4]
  have tp : Disjoint T P := by simp [P,Finset.disjoint_insert_right,n3,n4]
  have tc : T.card=4 := by
    change (upperStock.erase s).card=4
    rw [Finset.card_erase_of_mem hs,show upperStock.card=5 by unfold upperStock; decide]
  have ec : E.card=2 := by simp [E,Ne.symm s1]
  have pc : P.card=2 := by decide
  constructor <;> apply complete_of_disjoint_card
  · intro i j ij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact (ij rfl).elim
      | exact ae | exact ae.symm
      | exact at' | exact at'.symm
      | exact ap | exact ap.symm
      | exact et | exact et.symm
      | exact ep | exact ep.symm
      | exact tp | exact tp.symm
  · rw [Fin.sum_univ_four]
    change ({0}:Finset Good).card+E.card+T.card+P.card=9
    simp [ec,tc,pc]
  · intro i j ij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact (ij rfl).elim
      | exact ae | exact ae.symm
      | exact at' | exact at'.symm
      | exact ap | exact ap.symm
      | exact et | exact et.symm
      | exact ep | exact ep.symm
      | exact tp | exact tp.symm
  · rw [Fin.sum_univ_four]
    change ({0}:Finset Good).card+T.card+E.card+P.card=9
    simp [ec,tc,pc]

theorem upper_high_C_chooser {v : Valuation} (h : NativeNumeric v)
    (s : Good) (hs : s∈upperStock)
    (cFloor : v 2 1≤value v 2 (upperStock.erase s))
    (cGuard : ∀ g∈upperStock.erase s,
      value v 2 ((upperStock.erase s).erase g)≤value v 2 ({1,s}:Finset Good))
    (aCap : NativeZThreeCap v 0)
    (dCap : ∀ U : Finset Good, U⊆upperStock → U.card=3 → value v 3 U≤v 3 3+v 3 4) :
    HasCompleteEFX v := by
  classical
  let T := upperStock.erase s
  let E : Finset Good := {1,s}
  let P : Finset Good := {3,4}
  have s1 := (upper_stock_avoids s hs).2.1
  have ec : E.card≤2 := by simp [E,Ne.symm s1]
  have pt : P.card≤2 := by decide
  have tc : T.card=4 := by
    change (upperStock.erase s).card=4
    rw [Finset.card_erase_of_mem hs,show upperStock.card=5 by unfold upperStock; decide]
  have pow : value v 3 P=v 3 3+v 3 4 := value_physical_pair v 3 (by decide)
  have ep0 (i : Agent) : value v i E=v i 1+v i s := value_physical_pair v i (Ne.symm s1)
  have ecF : v 2 1≤value v 2 E := by rw [ep0]; linarith [h.nonnegative 2 s]
  have ebF : v 1 1≤value v 1 E := by rw [ep0]; linarith [h.nonnegative 1 s]
  have pZ : v 3 2≤value v 3 P := by rw [pow]; exact h.d_paid.le
  have aa (g : Good) (gg : g∈E) : value v 0 (E.erase g)≤v 0 0 :=
    small_bundle_head_le_favorite v h.nonnegative 0 0 (h.favorites 0) E ec g gg
  have cc (g : Good) (gg : g∈E) : value v 2 (E.erase g)≤v 2 1 :=
    small_bundle_head_le_favorite v h.nonnegative 2 1 (h.favorites 2) E ec g gg
  have de (g : Good) (gg : g∈E) : value v 3 (E.erase g)≤value v 3 P :=
    (small_bundle_head_le_favorite v h.nonnegative 3 2 (h.favorites 3) E ec g gg).trans pZ
  have aaT (g : Good) (gg : g∈T) : value v 0 (T.erase g)≤v 0 0 := by
    apply aCap (T.erase g) ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
    rw [Finset.card_erase_of_mem gg,tc]
  have ddT (g : Good) (gg : g∈T) : value v 3 (T.erase g)≤value v 3 P := by
    rw [pow]
    apply dCap (T.erase g) ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
    rw [Finset.card_erase_of_mem gg,tc]
  have bP (g : Good) (gg : g∈P) : value v 1 (P.erase g)≤v 1 1 := by
    have gm : g=3 ∨ g=4 := by simpa [P] using gg
    rcases gm with rfl|rfl
    · rw [show P.erase 3=({4}:Finset Good) by decide]
      simpa [value] using h.b_pure 4 (by decide)
    · rw [show P.erase 4=({3}:Finset Good) by decide]
      simpa [value] using h.b_pure 3 (by decide)
  have finish (L M : Finset Good)
      (hStock : Complete (![({0}:Finset Good),L,M,P] : Agent → Finset Good))
      (bFace : v 1 1≤value v 1 L) (cFace : v 2 1≤value v 2 M)
      (choose : value v 1 M≤value v 1 L)
      (cPrice : ∀ g∈L, value v 2 (L.erase g)≤value v 2 M)
      (aL : ∀ g∈L, value v 0 (L.erase g)≤v 0 0)
      (aM : ∀ g∈M, value v 0 (M.erase g)≤v 0 0)
      (dL : ∀ g∈L, value v 3 (L.erase g)≤value v 3 P)
      (dM : ∀ g∈M, value v 3 (M.erase g)≤value v 3 P) :
      HasCompleteEFX v := by
    let X : Agent → Finset Good := ![({0}:Finset Good),L,M,P]
    refine ⟨X,hStock,?_⟩
    intro i j g gg
    fin_cases j
    · change g∈({0}:Finset Good) at gg
      have g0 : g=0 := Finset.mem_singleton.mp gg
      subst g
      change value v i (({0}:Finset Good).erase 0)≤value v i (X i)
      simpa [value] using value_nonnegative v h.nonnegative i (X i)
    · change g∈L at gg
      fin_cases i
      · simpa [X,value] using aL g gg
      · exact value_erase_le v h.nonnegative 1 L g gg
      · exact cPrice g gg
      · exact dL g gg
    · change g∈M at gg
      fin_cases i
      · simpa [X,value] using aM g gg
      · exact (value_erase_le v h.nonnegative 1 M g gg).trans choose
      · exact value_erase_le v h.nonnegative 2 M g gg
      · exact dM g gg
    · change g∈P at gg
      fin_cases i
      · simpa [X,value] using
          small_bundle_head_le_favorite v h.nonnegative 0 0 (h.favorites 0) P pt g gg
      · exact (bP g gg).trans bFace
      · exact (small_bundle_head_le_favorite v h.nonnegative 2 1
          (h.favorites 2) P pt g gg).trans cFace
      · exact value_erase_le v h.nonnegative 3 P g gg
  have stocks := upper_quad_BC_stocks s hs
  by_cases c : value v 1 T≤value v 1 E
  · exact finish E T stocks.1 ebF cFloor c
      (fun g gg => (cc g gg).trans cFloor) aa aaT de ddT
  · have cs : value v 1 E≤value v 1 T := le_of_not_ge c
    exact finish T E stocks.2 (ebF.trans cs) ecF cs cGuard aaT aa ddT de

end Pro211HigherCap

#print axioms Pro211HigherCap.upper_quad_A_stock
#print axioms Pro211HigherCap.upper_high_present_A

#print axioms Pro211HigherCap.upper_quad_BC_stocks
#print axioms Pro211HigherCap.upper_high_C_chooser
