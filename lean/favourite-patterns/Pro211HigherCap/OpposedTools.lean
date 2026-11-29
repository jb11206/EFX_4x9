import Pro211HigherCap.Basic
import Pro211HigherCap.Hinge

/-!
# Literal crops and physical layouts for the C-capped recuts

All conclusions are complete physical allocations and all guards include
every deletion. No theorem parameter representing an unfinished endpoint
is used in this module. Source remains unchecked in Lean 4.36.0.
-/

namespace Pro211HigherCap
open EFXFourThird EFXThirdMethod.Foundation

theorem higher_cap_finish_one_wide
    {v : Valuation} {x y z : Good}
    (ctx : OrientedThreeAnchors v x y z)
    (X : Agent → Finset Good) (physical : Complete X) (wide : Agent)
    (small : ∀ j, j ≠ wide → (X j).card ≤ 2)
    (floors : ∀ i, v i (threeAnchors x y z i) ≤ value v i (X i))
    (guards : ∀ i, i ≠ wide → ∀ g ∈ X wide,
      value v i ((X wide).erase g) ≤ value v i (X i)) :
    HasCompleteEFX v := by
  refine ⟨X,physical,?_⟩
  intro i j g hg
  by_cases hj : j = wide
  · subst j
    by_cases hi : i = wide
    · subst i
      exact value_erase_le v ctx.nonnegative wide (X wide) g hg
    · exact guards i hi g hg
  · exact (small_bundle_head_le_favorite v ctx.nonnegative i
      (threeAnchors x y z i) (ctx.favorites i) (X j) (small j hj) g hg).trans (floors i)

/-- A physical paid A triple cropped from a pure quartet; its omitted good
pads B's x. D's actual receipt need only buy the native D-top pure pair. -/
theorem higher_cap_pure_three_A_crop
    {v : Valuation} {x y z p q : Good}
    (h : HigherCapNative v x y z p q)
    (Q C D : Finset Good)
    (physical : Complete (![{x},Q,C,D] : Agent → Finset Good))
    (qSub : Q ⊆ threeTails x y z) (qCard : Q.card = 4)
    (cSmall : C.card ≤ 2) (dSmall : D.card ≤ 2)
    (cFloor : v 2 y ≤ value v 2 C)
    (dPaid : value v 3 ({p,q} : Finset Good) ≤ value v 3 D)
    {w : Good} (hw : w ∈ Q)
    (debt : v 0 x < value v 0 (Q.erase w)) :
    HasCompleteEFX v := by
  classical
  let U := Q.erase w
  let B : Finset Good := {x,w}
  have xNoQ : x ∉ Q := fun hx => (threeTails_avoids (qSub hx)).1 rfl
  have xw : x ≠ w := (threeTails_avoids (qSub hw)).1.symm
  have oldStock : ScalarStock (insert x Q) ({x} : Finset Good) Q :=
    ⟨Finset.disjoint_singleton_left.mpr xNoQ,by simp⟩
  have newStock : ScalarStock (insert x Q) B U := by
    simpa only [Finset.pair_comm w x] using oldStock.transfer hw
  have stock0 : Complete (![B,U,C,D] : Agent → Finset Good) :=
    complete_recut_first_two physical oldStock newStock
  have stock : Complete (![U,B,C,D] : Agent → Finset Good) := by
    apply complete_permute_packets stock0 (Equiv.swap (0 : Agent) 1)
    intro i
    fin_cases i <;> rfl
  have uSub : U ⊆ threeTails x y z := (Finset.erase_subset _ _).trans qSub
  have uCard : U.card = 3 := by rw [Finset.card_erase_of_mem hw,qCard]
  have bSmall : B.card ≤ 2 := by
    simp [B,Finset.card_insert_of_notMem,xw]
  have bFloor : v 1 x ≤ value v 1 B := by
    rw [value_physical_pair v 1 xw]
    exact le_add_of_nonneg_right (h.ctx.nonnegative 1 w)
  have dFloor : v 3 z ≤ value v 3 D := h.paidD.le.trans dPaid
  apply higher_cap_finish_one_wide h.ctx (![U,B,C,D] : Agent → Finset Good) stock 0
  · intro j hj
    fin_cases j
    · exact (hj rfl).elim
    · exact bSmall
    · exact cSmall
    · exact dSmall
  · intro i
    fin_cases i
    · exact debt.le
    · exact bFloor
    · exact cFloor
    · exact dFloor
  · intro i hi t ht
    change t ∈ U at ht
    have headSub : U.erase t ⊆ threeTails x y z :=
      (Finset.erase_subset _ _).trans uSub
    have headCard : (U.erase t).card = 2 := by
      rw [Finset.card_erase_of_mem ht,uCard]
    fin_cases i
    · exact (hi rfl).elim
    · exact (h.shared_pure 1 (Or.inr rfl) (U.erase t) headSub headCard).le.trans bFloor
    · exact (h.capC (U.erase t) headSub headCard).trans cFloor
    · exact (h.topD.value_maximal headSub headCard).trans dPaid

/-- Three small packets and a pure D triple, with each owner's original
favorite floor. This includes a mixed A debt spent into a physical pair. -/
theorem higher_cap_three_pairs_pure_triple
    {v : Valuation} {x y z p q : Good}
    (h : HigherCapNative v x y z p q)
    (A B C N : Finset Good)
    (physical : Complete (![A,B,C,N] : Agent → Finset Good))
    (aSmall : A.card ≤ 2) (bSmall : B.card ≤ 2) (cSmall : C.card ≤ 2)
    (nSub : N ⊆ threeTails x y z) (nCard : N.card = 3)
    (aFloor : v 0 x ≤ value v 0 A) (bFloor : v 1 x ≤ value v 1 B)
    (cFloor : v 2 y ≤ value v 2 C) (dFloor : v 3 z ≤ value v 3 N) :
    HasCompleteEFX v := by
  apply higher_cap_finish_one_wide h.ctx (![A,B,C,N] : Agent → Finset Good) physical 3
  · intro j hj
    fin_cases j
    · exact aSmall
    · exact bSmall
    · exact cSmall
    · exact (hj rfl).elim
  · intro i
    fin_cases i
    · exact aFloor
    · exact bFloor
    · exact cFloor
    · exact dFloor
  · intro i hi t ht
    change t ∈ N at ht
    have headSub : N.erase t ⊆ threeTails x y z :=
      (Finset.erase_subset _ _).trans nSub
    have headCard : (N.erase t).card = 2 := by
      rw [Finset.card_erase_of_mem ht,nCard]
    fin_cases i
    · exact (h.shared_pure 0 (Or.inl rfl) (N.erase t) headSub headCard).le.trans aFloor
    · exact (h.shared_pure 1 (Or.inr rfl) (N.erase t) headSub headCard).le.trans bFloor
    · exact (h.capC (N.erase t) headSub headCard).trans cFloor
    · exact (hi rfl).elim

/-- A physical triple cannot fit inside a two-label set. Charge one actual
outside label to c and the remaining literal pair to b. -/
theorem pure_three_from_pair_budget
    {v : Valuation} {i : Agent} {L P H : Finset Good} {b c : ℝ}
    (pSize : P.card ≤ 2) (hSize : H.card = 3) (hPure : H ⊆ L)
    (pairBudget : ∀ T : Finset Good, T ⊆ L → T.card = 2 → value v i T ≤ b)
    (outsideBudget : ∀ t ∈ H, t ∉ P → v i t ≤ c) :
    value v i H ≤ b + c := by
  classical
  have notSub : ¬ H ⊆ P := by
    intro hs
    have hc := Finset.card_le_card hs
    omega
  obtain ⟨t,ht,htP⟩ := Finset.not_subset.mp notSub
  have head : value v i (H.erase t) ≤ b := by
    apply pairBudget (H.erase t) ((Finset.erase_subset _ _).trans hPure)
    rw [Finset.card_erase_of_mem ht,hSize]
  have atom := outsideBudget t ht htP
  have total := value_erase v i t H ht
  linarith

theorem four_stock_distinct
    {S : Finset Good} {a b c d : Good}
    (stock : ScalarStock S ({a,b} : Finset Good) ({c,d} : Finset Good))
    (ab : a ≠ b) (cd : c ≠ d) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have aNo : a ∉ ({c,d} : Finset Good) :=
    Finset.disjoint_left.mp stock.disjoint (by simp)
  have bNo : b ∉ ({c,d} : Finset Good) :=
    Finset.disjoint_left.mp stock.disjoint (by simp)
  exact ⟨ab,
    (fun he => aNo (by simp [he])),
    (fun he => aNo (by simp [he])),
    (fun he => bNo (by simp [he])),
    (fun he => bNo (by simp [he])),cd⟩

theorem four_stock_cross
    {S : Finset Good} {a b c d : Good}
    (stock : ScalarStock S ({a,b} : Finset Good) ({c,d} : Finset Good))
    (ab : a ≠ b) (cd : c ≠ d) :
    ScalarStock S ({a,c} : Finset Good) ({b,d} : Finset Good) := by
  obtain ⟨_,ac,ad,bc,bd,_⟩ := four_stock_distinct stock ab cd
  constructor
  · apply Finset.disjoint_left.mpr
    intro t ht hu
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht hu
    rcases ht with rfl | rfl
    · exact hu.elim ab ad
    · exact hu.elim bc.symm cd
  · rw [← stock.union_eq]
    ext t
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
    tauto

theorem four_stock_exchange
    {S : Finset Good} {a b c d : Good}
    (stock : ScalarStock S ({a,b} : Finset Good) ({c,d} : Finset Good))
    (ab : a ≠ b) (cd : c ≠ d) :
    ScalarStock S ({a,d} : Finset Good) ({c,b} : Finset Good) := by
  obtain ⟨_,ac,ad,bc,bd,_⟩ := four_stock_distinct stock ab cd
  constructor
  · apply Finset.disjoint_left.mpr
    intro t ht hu
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht hu
    rcases ht with rfl | rfl
    · exact hu.elim ac ab
    · exact hu.elim cd.symm bd.symm
  · rw [← stock.union_eq]
    ext t
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
    tauto

/-- The first two physical layouts of the raw-P tariff. -/
theorem opposed_tariff_layout
    {v : Valuation} {x y z p q a g e f : Good}
    (h : HigherCapNative v x y z p q)
    (outside : ScalarStock (higherOutside x y z p q)
      ({a,f} : Finset Good) ({g,e} : Finset Good))
    (af : a ≠ f) (ge : g ≠ e) :
    Complete (![{x},insert f ({p,q} : Finset Good),{y,a},
      insert z ({g,e} : Finset Good)] : Agent → Finset Good) := by
  classical
  let L := threeTails x y z
  let P : Finset Good := {p,q}
  let V : Finset Good := {g,e}
  let N := insert f P
  have aS : a ∈ higherOutside x y z p q := outside.left_subset (by simp)
  have fS : f ∈ higherOutside x y z p q := outside.left_subset (by simp)
  have aL : a ∈ L := (Finset.mem_sdiff.mp aS).1
  have fL : f ∈ L := (Finset.mem_sdiff.mp fS).1
  have aNoP : a ∉ P := (Finset.mem_sdiff.mp aS).2
  have fNoP : f ∉ P := (Finset.mem_sdiff.mp fS).2
  have vSub : V ⊆ L := fun t ht =>
    (Finset.mem_sdiff.mp (outside.right_subset ht)).1
  have aNoV : a ∉ V := Finset.disjoint_left.mp outside.disjoint (by simp)
  have fNoV : f ∉ V := Finset.disjoint_left.mp outside.disjoint (by simp)
  have nSub : N ⊆ L := by
    intro t ht
    rcases Finset.mem_insert.mp ht with he | hp
    · rw [he]
      exact fL
    · exact h.topD.pair_subset hp
  have nCard : N.card = 3 := by
    rw [Finset.card_insert_of_notMem fNoP,h.topD.pair_size]
  have vCard : V.card = 2 := by simp [V,Finset.card_insert_of_notMem,ge]
  have naDisjoint : Disjoint N ({a} : Finset Good) := by
    apply Finset.disjoint_left.mpr
    intro t ht ha
    have ta : t = a := Finset.mem_singleton.mp ha
    subst t
    rcases Finset.mem_insert.mp ht with ha | hp
    · exact af ha
    · exact aNoP hp
  have nvDisjoint : Disjoint N V := by
    apply Finset.disjoint_left.mpr
    intro t ht hv
    rcases Finset.mem_insert.mp ht with he | hp
    · exact fNoV (he ▸ hv)
    · exact (Finset.mem_sdiff.mp (outside.right_subset hv)).2 hp
  have avDisjoint : Disjoint ({a} : Finset Good) V :=
    Finset.disjoint_singleton_left.mpr aNoV
  apply complete_three_anchor_layout h.ctx.xy h.ctx.xz h.ctx.yz N
    ({a} : Finset Good) V nSub (Finset.singleton_subset_iff.mpr aL) vSub
    naDisjoint nvDisjoint avDisjoint
  rw [nCard,vCard]
  simp

/-- A pure quartet opposite the two actual detached pairs. -/
theorem opposed_quartet_layout
    {v : Valuation} {x y z p q a g e f : Good}
    (h : HigherCapNative v x y z p q)
    (outside : ScalarStock (higherOutside x y z p q)
      ({a,g} : Finset Good) ({e,f} : Finset Good))
    (ag : a ≠ g) (ef : e ≠ f) :
    Complete (![{x},insert e (insert f ({p,q} : Finset Good)),{y,a},{z,g}] :
      Agent → Finset Good) := by
  classical
  let L := threeTails x y z
  let P : Finset Good := {p,q}
  let Q := insert e (insert f P)
  have aS : a ∈ higherOutside x y z p q := outside.left_subset (by simp)
  have gS : g ∈ higherOutside x y z p q := outside.left_subset (by simp)
  have eS : e ∈ higherOutside x y z p q := outside.right_subset (by simp)
  have fS : f ∈ higherOutside x y z p q := outside.right_subset (by simp)
  have aL : a ∈ L := (Finset.mem_sdiff.mp aS).1
  have gL : g ∈ L := (Finset.mem_sdiff.mp gS).1
  have eL : e ∈ L := (Finset.mem_sdiff.mp eS).1
  have fL : f ∈ L := (Finset.mem_sdiff.mp fS).1
  have aNoP : a ∉ P := (Finset.mem_sdiff.mp aS).2
  have gNoP : g ∉ P := (Finset.mem_sdiff.mp gS).2
  have eNoP : e ∉ P := (Finset.mem_sdiff.mp eS).2
  have fNoP : f ∉ P := (Finset.mem_sdiff.mp fS).2
  have aNo : a ∉ ({e,f} : Finset Good) :=
    Finset.disjoint_left.mp outside.disjoint (by simp)
  have gNo : g ∉ ({e,f} : Finset Good) :=
    Finset.disjoint_left.mp outside.disjoint (by simp)
  have aNoQ : a ∉ Q := by simpa [Q,aNoP] using aNo
  have gNoQ : g ∉ Q := by simpa [Q,gNoP] using gNo
  have eNoFP : e ∉ insert f P := by simp [ef,eNoP]
  have qSub : Q ⊆ L := by
    intro t ht
    rcases Finset.mem_insert.mp ht with he | ht
    · rw [he]
      exact eL
    rcases Finset.mem_insert.mp ht with hf | hp
    · rw [hf]
      exact fL
    · exact h.topD.pair_subset hp
  have qCard : Q.card = 4 := by
    rw [Finset.card_insert_of_notMem eNoFP,
      Finset.card_insert_of_notMem fNoP,h.topD.pair_size]
  have qa : Disjoint Q ({a} : Finset Good) :=
    (Finset.disjoint_singleton_left.mpr aNoQ).symm
  have qg : Disjoint Q ({g} : Finset Good) :=
    (Finset.disjoint_singleton_left.mpr gNoQ).symm
  have agDisjoint : Disjoint ({a} : Finset Good) ({g} : Finset Good) := by
    simp [ag]
  apply complete_three_anchor_layout h.ctx.xy h.ctx.xz h.ctx.yz Q
    ({a} : Finset Good) ({g} : Finset Good) qSub
    (Finset.singleton_subset_iff.mpr aL) (Finset.singleton_subset_iff.mpr gL)
    qa qg agDisjoint
  rw [qCard]
  simp

/-- All invariant checks of B:P+f, C:y+a, D:z+g+e. Only the actual
B floor and B's three D-head budgets remain as price inputs. -/
theorem opposed_native_triple_y_pair_complete
    {v : Valuation} {x y z p q a g e f : Good}
    (h : HigherCapNative v x y z p q)
    (outside : ScalarStock (higherOutside x y z p q)
      ({a,f} : Finset Good) ({g,e} : Finset Good))
    (af : a ≠ f) (ge : g ≠ e)
    (aMaxC : ∀ t ∈ higherOutside x y z p q, v 2 t ≤ v 2 a)
    (fundedG : higherDelta v z p q ≤ v 3 g)
    (bFloor : v 1 y ≤ value v 1 (insert f ({p,q} : Finset Good)))
    (bHeads : ∀ t ∈ insert z ({g,e} : Finset Good),
      value v 1 ((insert z ({g,e} : Finset Good)).erase t) ≤
        value v 1 (insert f ({p,q} : Finset Good))) :
    HasCompleteEFX v := by
  classical
  let L := threeTails x y z
  let P : Finset Good := {p,q}
  let V : Finset Good := {g,e}
  let B := insert f P
  let C : Finset Good := {y,a}
  let D := insert z V
  have aS : a ∈ higherOutside x y z p q := outside.left_subset (by simp)
  have fS : f ∈ higherOutside x y z p q := outside.left_subset (by simp)
  have gS : g ∈ higherOutside x y z p q := outside.right_subset (by simp)
  have eS : e ∈ higherOutside x y z p q := outside.right_subset (by simp)
  have aL : a ∈ L := (Finset.mem_sdiff.mp aS).1
  have fL : f ∈ L := (Finset.mem_sdiff.mp fS).1
  have fNoP : f ∉ P := (Finset.mem_sdiff.mp fS).2
  have vSub : V ⊆ L := fun t ht =>
    (Finset.mem_sdiff.mp (outside.right_subset ht)).1
  have bSub : B ⊆ L := by
    intro t ht
    rcases Finset.mem_insert.mp ht with he | hp
    · rw [he]
      exact fL
    · exact h.topD.pair_subset hp
  have bCard : B.card = 3 := by
    rw [Finset.card_insert_of_notMem fNoP,h.topD.pair_size]
  have vCard : V.card = 2 := by simp [V,Finset.card_insert_of_notMem,ge]
  have zNoV : z ∉ V := fun ht => (threeTails_avoids (vSub ht)).2.2 rfl
  have ya : y ≠ a := (threeTails_avoids aL).2.1.symm
  have cCard : C.card = 2 := by simp [C,Finset.card_insert_of_notMem,ya]
  have cValue (i : Agent) : value v i C = v i y + v i a :=
    value_physical_pair v i ya
  have dValue (i : Agent) : value v i D = v i z + (v i g + v i e) := by
    rw [value_insert v i z V zNoV,value_physical_pair v i ge]
  have cFloor : v 2 y ≤ value v 2 C := by
    rw [cValue]
    linarith [h.ctx.nonnegative 2 a]
  have dP : value v 3 P ≤ value v 3 D := by
    have hg : value v 3 P - v 3 z ≤ v 3 g := fundedG
    rw [dValue]
    linarith [h.ctx.nonnegative 3 e]
  have dFloor : v 3 z ≤ value v 3 D := h.paidD.le.trans dP
  have aB : ∀ t ∈ B, value v 0 (B.erase t) ≤ v 0 x := by
    intro t ht
    apply (h.shared_pure 0 (Or.inl rfl) (B.erase t)
      ((Finset.erase_subset _ _).trans bSub) ?_).le
    rw [Finset.card_erase_of_mem ht,bCard]
  have aC : ∀ t ∈ C, value v 0 (C.erase t) ≤ v 0 x :=
    small_bundle_head_le_favorite v h.ctx.nonnegative 0 x (h.ctx.favorites 0) C cCard.le
  have aD : ∀ t ∈ D, value v 0 (D.erase t) ≤ v 0 x := by
    apply literal_insert_pair_heads 0 V z (v 0 x) vCard zNoV
      (h.shared_pure 0 (Or.inl rfl) V vSub vCard).le
    intro t ht
    exact (h.shared_outside_z 0 (Or.inl rfl) t (outside.right_subset ht)).le
  have bC : ∀ t ∈ C, value v 1 (C.erase t) ≤ value v 1 B := by
    apply literal_small_packet_head_from_atom_caps h.ctx.nonnegative 1 C
      (value v 1 B) cCard.le (value_nonnegative v h.ctx.nonnegative 1 B)
    intro t ht
    rcases Finset.mem_insert.mp ht with he | he
    · rw [he]
      exact bFloor
    · rw [Finset.mem_singleton.mp he]
      exact (h.ctx.pure_ceiling a aL).trans bFloor
  have cB : ∀ t ∈ B, value v 2 (B.erase t) ≤ value v 2 C := by
    intro t ht
    apply (h.capC (B.erase t) ((Finset.erase_subset _ _).trans bSub) ?_).trans cFloor
    rw [Finset.card_erase_of_mem ht,bCard]
  have cD : ∀ t ∈ D, value v 2 (D.erase t) ≤ value v 2 C := by
    apply literal_insert_pair_heads 2 V z (value v 2 C) vCard zNoV
      ((h.capC V vSub vCard).trans cFloor)
    intro t ht
    have hm := aMaxC t (outside.right_subset ht)
    have yz : v 2 z ≤ v 2 y := h.ctx.favorites 2 z
    rw [cValue]
    exact add_le_add yz hm
  have dB : ∀ t ∈ B, value v 3 (B.erase t) ≤ value v 3 D := by
    intro t ht
    apply (h.topD.value_maximal ((Finset.erase_subset _ _).trans bSub) ?_).trans dP
    rw [Finset.card_erase_of_mem ht,bCard]
  exact finish_three_packets h.ctx.nonnegative B C D
    (opposed_tariff_layout h outside af ge) aB aC aD bC bHeads cB cD dB
    (fun t ht => (small_bundle_head_le_favorite v h.ctx.nonnegative 3 z
      (h.ctx.favorites 3) C cCard.le t ht).trans dFloor)

end Pro211HigherCap
