import Pro211HigherCap.Basic
import Pro211HigherCap.Hinge

/-!
# Stable weak-D swap with two C-cheap physical labels

This is only the first conclusion of the pinned
three-anchors-weak-d-ordinary-cheap-pair.md, at
21ec19824fc1bc2f7b8c2d1597c4aaee30ecfc24.

All head guards quantify over every physical deletion. There is no B
purchase bound on the native pair and no pure-three cap at D.
Source status: unchecked in Lean 4.36.0 in the authoring environment.
-/

namespace Pro211HigherCap
open EFXFourThird EFXThirdMethod.Foundation

/-- Three pairs with their favorite floors and one pure triple are enough:
the two shared caps and C's cap pay every rival head of the pure triple. -/
private theorem stable_crop_complete
    {v : Valuation} {x y z : Good}
    (ctx : OrientedThreeAnchors v x y z)
    (capC : NativePurePairCap v 2 y (threeTails x y z))
    (A B K N : Finset Good)
    (physical : Complete (![A,B,K,N] : Agent → Finset Good))
    (aCard : A.card ≤ 2) (bCard : B.card ≤ 2) (kCard : K.card ≤ 2)
    (nSub : N ⊆ threeTails x y z) (nCard : N.card = 3)
    (aFloor : v 0 x ≤ value v 0 A)
    (bFloor : v 1 x ≤ value v 1 B)
    (cFloor : v 2 y ≤ value v 2 K)
    (dFloor : v 3 z ≤ value v 3 N) : HasCompleteEFX v := by
  have floors (i : Agent) : v i (threeAnchors x y z i) ≤
      value v i ((![A,B,K,N] : Agent → Finset Good) i) := by
    fin_cases i
    · exact aFloor
    · exact bFloor
    · exact cFloor
    · exact dFloor
  have nHeads (i : Agent) (hi : i = 0 ∨ i = 1)
      (g : Good) (hg : g ∈ N) : value v i (N.erase g) ≤ v i x := by
    apply (three_anchors_shared_pure_pair_caps ctx.nonnegative x y z
      ctx.xy ctx.xz ctx.yz ctx.no_seed i hi (N.erase g)
      ((Finset.erase_subset _ _).trans nSub) ?_).le
    rw [Finset.card_erase_of_mem hg,nCard]
  refine ⟨![A,B,K,N],physical,?_⟩
  intro i j g hg
  fin_cases j
  · exact (small_bundle_head_le_favorite v ctx.nonnegative i
      (threeAnchors x y z i) (ctx.favorites i) A aCard g hg).trans (floors i)
  · exact (small_bundle_head_le_favorite v ctx.nonnegative i
      (threeAnchors x y z i) (ctx.favorites i) B bCard g hg).trans (floors i)
  · exact (small_bundle_head_le_favorite v ctx.nonnegative i
      (threeAnchors x y z i) (ctx.favorites i) K kCard g hg).trans (floors i)
  · change g ∈ N at hg
    fin_cases i
    · exact (nHeads 0 (Or.inl rfl) g hg).trans aFloor
    · exact (nHeads 1 (Or.inr rfl) g hg).trans bFloor
    · apply (capC (N.erase g) ((Finset.erase_subset _ _).trans nSub) ?_).trans cFloor
      rw [Finset.card_erase_of_mem hg,nCard]
    · exact value_erase_le v ctx.nonnegative 3 N g hg

/-- The stable first conclusion, expressed entirely through actual packets.
K is z+a, M is y+u+w, and N is P+g. C buys M; D buys M from N and
from K, and K also pays the raw native P. An A mixed-head debt is
spent into three pairs and the same pure triple. Otherwise B's actual
N-head veto permits the stable B/C/D packet swap. -/
theorem stable_swap_literal_complete
    {v : Valuation} {x y z p q a g u w : Good}
    (h : HigherCapNative v x y z p q)
    (outside : ScalarStock (higherOutside x y z p q)
      ({a,g} : Finset Good) ({u,w} : Finset Good))
    (ag : a ≠ g) (uw : u ≠ w)
    (cFloor : v 2 y ≤ value v 2 ({z,a} : Finset Good))
    (cM : ∀ t ∈ insert y ({u,w} : Finset Good),
      value v 2 ((insert y ({u,w} : Finset Good)).erase t) ≤
        value v 2 ({z,a} : Finset Good))
    (dM : ∀ t ∈ insert y ({u,w} : Finset Good),
      value v 3 ((insert y ({u,w} : Finset Good)).erase t) ≤
        value v 3 (insert g ({p,q} : Finset Good)))
    (dP : value v 3 ({p,q} : Finset Good) ≤ value v 3 ({z,a} : Finset Good))
    (dKM : ∀ t ∈ insert y ({u,w} : Finset Good),
      value v 3 ((insert y ({u,w} : Finset Good)).erase t) ≤
        value v 3 ({z,a} : Finset Good)) :
    HasCompleteEFX v := by
  classical
  let L := threeTails x y z
  let P : Finset Good := {p,q}
  let S := higherOutside x y z p q
  let V : Finset Good := {a,g}
  let U : Finset Good := {u,w}
  let K : Finset Good := {z,a}
  let M := insert y U
  let N := insert g P
  have outside' : ScalarStock S V U := outside
  have aS : a ∈ S := outside'.left_subset (by simp [V])
  have gS : g ∈ S := outside'.left_subset (by simp [V])
  have aL : a ∈ L := (Finset.mem_sdiff.mp aS).1
  have gL : g ∈ L := (Finset.mem_sdiff.mp gS).1
  have aNoP : a ∉ P := (Finset.mem_sdiff.mp aS).2
  have gNoP : g ∉ P := (Finset.mem_sdiff.mp gS).2
  have uSub : U ⊆ L := fun t ht =>
    (Finset.mem_sdiff.mp (outside'.right_subset ht)).1
  have pSub : P ⊆ L := h.topD.pair_subset
  have pCard : P.card = 2 := h.topD.pair_size
  have uCard : U.card = 2 := by
    simp [U,Finset.card_insert_of_notMem,uw]
  have za : z ≠ a := (threeTails_avoids aL).2.2.symm
  have kCard : K.card = 2 := by
    simp [K,Finset.card_insert_of_notMem,za]
  have yNoU : y ∉ U := fun ht => (threeTails_avoids (uSub ht)).2.1 rfl
  have nCard : N.card = 3 := by
    rw [Finset.card_insert_of_notMem gNoP,pCard]
  have nSub : N ⊆ L := by
    intro t ht
    rcases Finset.mem_insert.mp ht with he | htP
    · rw [he]
      exact gL
    · exact pSub htP
  have aNoU : a ∉ U :=
    Finset.disjoint_left.mp outside'.disjoint (by simp [V])
  have gNoU : g ∉ U :=
    Finset.disjoint_left.mp outside'.disjoint (by simp [V])
  have nUDisjoint : Disjoint N U := by
    apply Finset.disjoint_left.mpr
    intro t ht hu
    rcases Finset.mem_insert.mp ht with he | htP
    · exact gNoU (he ▸ hu)
    · exact (Finset.mem_sdiff.mp (outside'.right_subset hu)).2 htP
  have nADisjoint : Disjoint N ({a} : Finset Good) := by
    apply Finset.disjoint_left.mpr
    intro t ht ha
    have he : t = a := Finset.mem_singleton.mp ha
    subst t
    rcases Finset.mem_insert.mp ht with hag | haP
    · exact ag hag
    · exact aNoP haP
  have uADisjoint : Disjoint U ({a} : Finset Good) :=
    (Finset.disjoint_singleton_left.mpr aNoU).symm
  have swapped : Complete (![{x},N,M,K] : Agent → Finset Good) := by
    apply complete_three_anchor_layout h.ctx.xy h.ctx.xz h.ctx.yz N U
      ({a} : Finset Good) nSub uSub (Finset.singleton_subset_iff.mpr aL)
      nUDisjoint nADisjoint uADisjoint
    rw [nCard,uCard]
    simp
  have physical : Complete (![{x},M,K,N] : Agent → Finset Good) := by
    apply complete_permute_packets swapped
      ((Equiv.swap (1 : Agent) 2).trans (Equiv.swap (1 : Agent) 3))
    intro i
    fin_cases i <;> rfl
  have pN (i : Agent) : value v i P ≤ value v i N := by
    rw [value_insert v i g P gNoP]
    linarith [h.ctx.nonnegative i g]
  have nDFloor : v 3 z ≤ value v 3 N := h.paidD.le.trans (pN 3)
  have mFloor (i : Agent) : v i y ≤ value v i M := by
    rw [value_insert v i y U yNoU]
    exact le_add_of_nonneg_right (value_nonnegative v h.ctx.nonnegative i U)
  have aK : ∀ t ∈ K, value v 0 (K.erase t) ≤ v 0 x :=
    small_bundle_head_le_favorite v h.ctx.nonnegative 0 x
      (h.ctx.favorites 0) K kCard.le
  have aN : ∀ t ∈ N, value v 0 (N.erase t) ≤ v 0 x := by
    intro t ht
    apply (h.shared_pure 0 (Or.inl rfl) (N.erase t)
      ((Finset.erase_subset _ _).trans nSub) ?_).le
    rw [Finset.card_erase_of_mem ht,nCard]
  have cN : ∀ t ∈ N, value v 2 (N.erase t) ≤ v 2 y := by
    intro t ht
    apply h.capC (N.erase t) ((Finset.erase_subset _ _).trans nSub)
    rw [Finset.card_erase_of_mem ht,nCard]
  have dN : ∀ t ∈ N, value v 3 (N.erase t) ≤ value v 3 P := by
    intro t ht
    apply h.topD.value_maximal ((Finset.erase_subset _ _).trans nSub)
    rw [Finset.card_erase_of_mem ht,nCard]
  have bK : ∀ t ∈ K, value v 1 (K.erase t) ≤ v 1 y := by
    intro t ht
    have hc : (K.erase t).card = 1 := by
      rw [Finset.card_erase_of_mem ht,kCard]
    obtain ⟨b,hb⟩ := Finset.card_eq_one.mp hc
    have hbK : b ∈ K :=
      Finset.mem_of_mem_erase (show b ∈ K.erase t by rw [hb]; simp)
    have price : v 1 b ≤ v 1 y := by
      rcases Finset.mem_insert.mp hbK with hbz | hba
      · rw [hbz]
        exact h.ctx.anchor_order
      · rw [Finset.mem_singleton.mp hba]
        exact h.ctx.pure_ceiling a aL
    rw [hb]
    simpa [value] using price
  by_cases aGuard : ∀ t ∈ U, v 0 y + v 0 t ≤ v 0 x
  · have aM : ∀ t ∈ M, value v 0 (M.erase t) ≤ v 0 x := by
      exact literal_insert_pair_heads 0 U y (v 0 x) uCard yNoU
        (h.shared_pure 0 (Or.inl rfl) U uSub uCard).le aGuard
    by_cases bGuard : ∀ t ∈ N, value v 1 (N.erase t) ≤ value v 1 M
    · exact finish_three_packets h.ctx.nonnegative M K N physical aM aK aN
        (fun t ht => (bK t ht).trans (mFloor 1)) bGuard cM
        (fun t ht => (cN t ht).trans cFloor) dM
        (fun t ht => (small_bundle_head_le_favorite v h.ctx.nonnegative
          3 z (h.ctx.favorites 3) K kCard.le t ht).trans nDFloor)
    · push Not at bGuard
      obtain ⟨t,ht,debt⟩ := bGuard
      have mLeN : value v 1 M ≤ value v 1 N :=
        (debt.trans_le (value_erase_le v h.ctx.nonnegative 1 N t ht)).le
      exact finish_three_packets h.ctx.nonnegative N M K swapped aN aM aK
        (fun s hs => (value_erase_le v h.ctx.nonnegative 1 M s hs).trans mLeN)
        (fun s hs => (bK s hs).trans ((mFloor 1).trans mLeN))
        (fun s hs => (cN s hs).trans (mFloor 2))
        (fun s hs => (small_bundle_head_le_favorite v h.ctx.nonnegative
          2 y (h.ctx.favorites 2) K kCard.le s hs).trans (mFloor 2))
        (fun s hs => (dN s hs).trans dP) dKM
  · push Not at aGuard
    obtain ⟨j,hj,debt⟩ := aGuard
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
    have jL : j ∈ L := uSub hj
    have kL : k ∈ L := uSub kU
    have yj : y ≠ j := (threeTails_avoids jL).2.1.symm
    have yk : y ≠ k := (threeTails_avoids kL).2.1.symm
    have jx : j ≠ x := (threeTails_avoids jL).1
    have xk : x ≠ k := (threeTails_avoids kL).1.symm
    have xNoM : x ∉ M := by
      intro hx
      rcases Finset.mem_insert.mp hx with hxy | hxU
      · exact h.ctx.xy hxy
      · exact (threeTails_avoids (uSub hxU)).1 rfl
    have oldStock : ScalarStock (insert x M) ({x} : Finset Good) M :=
      ⟨by simp [xNoM],by simp⟩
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
    have cropPhysical : Complete
        (![{y,j},{x,k},K,N] : Agent → Finset Good) :=
      complete_recut_first_two physical oldStock newStock
    apply stable_crop_complete h.ctx h.capC {y,j} {x,k} K N cropPhysical
      (by simp [Finset.card_insert_of_notMem,yj])
      (by simp [Finset.card_insert_of_notMem,xk])
      kCard.le nSub nCard
    · rw [value_physical_pair v 0 yj]
      exact debt.le
    · rw [value_physical_pair v 1 xk]
      exact le_add_of_nonneg_right (h.ctx.nonnegative 1 k)
    · exact cFloor
    · exact nDFloor

/-- Common-maximal funded-pair specialization used by the physical selector.
D is required to fund a and then g by the displayed weak inequalities;
C needs only two cheap labels u,w. No B purchase hypothesis is used. -/
theorem stable_common_two_cheap_complete
    {v : Valuation} {x y z p q a g u w : Good}
    (h : HigherCapNative v x y z p q)
    (outside : ScalarStock (higherOutside x y z p q)
      ({a,g} : Finset Good) ({u,w} : Finset Good))
    (ag : a ≠ g) (uw : u ≠ w)
    (small : higherGamma v y z < v 2 a)
    (aMaxD : ∀ t ∈ higherOutside x y z p q, v 3 t ≤ v 3 a)
    (fundedA : higherDelta v z p q ≤ v 3 a)
    (fundedG : v 3 a ≤ higherDelta v z p q + v 3 g)
    (cheapU : v 2 u ≤ v 2 a - higherGamma v y z)
    (cheapW : v 2 w ≤ v 2 a - higherGamma v y z) :
    HasCompleteEFX v := by
  classical
  let L := threeTails x y z
  let P : Finset Good := {p,q}
  let U : Finset Good := {u,w}
  let K : Finset Good := {z,a}
  let M := insert y U
  let N := insert g P
  have aS : a ∈ higherOutside x y z p q := outside.left_subset (by simp)
  have gS : g ∈ higherOutside x y z p q := outside.left_subset (by simp)
  have aL : a ∈ L := (Finset.mem_sdiff.mp aS).1
  have gNoP : g ∉ P := (Finset.mem_sdiff.mp gS).2
  have uSub : U ⊆ L := fun t ht =>
    (Finset.mem_sdiff.mp (outside.right_subset ht)).1
  have uCard : U.card = 2 := by
    simp [U,Finset.card_insert_of_notMem,uw]
  have yNoU : y ∉ U := fun ht => (threeTails_avoids (uSub ht)).2.1 rfl
  have za : z ≠ a := (threeTails_avoids aL).2.2.symm
  have kValue (i : Agent) : value v i K = v i z + v i a :=
    value_physical_pair v i za
  have nValue (i : Agent) : value v i N = v i g + value v i P :=
    value_insert v i g P gNoP
  have pN : value v 3 P ≤ value v 3 N := by
    rw [nValue]
    linarith [h.ctx.nonnegative 3 g]
  have cFloor : v 2 y ≤ value v 2 K := by
    have hs : v 2 y - v 2 z < v 2 a := small
    rw [kValue]
    linarith
  have dP : value v 3 P ≤ value v 3 K := by
    have hf : value v 3 P - v 3 z ≤ v 3 a := fundedA
    rw [kValue]
    linarith
  have cM : ∀ t ∈ M, value v 2 (M.erase t) ≤ value v 2 K := by
    apply literal_insert_pair_heads 2 U y (value v 2 K) uCard yNoU
      ((h.capC U uSub uCard).trans cFloor)
    intro t ht
    have cheap : v 2 t ≤ v 2 a - higherGamma v y z := by
      rcases Finset.mem_insert.mp ht with he | he
      · rw [he]
        exact cheapU
      · rw [Finset.mem_singleton.mp he]
        exact cheapW
    dsimp [higherGamma] at cheap
    rw [kValue]
    linarith
  have dM : ∀ t ∈ M, value v 3 (M.erase t) ≤ value v 3 N := by
    apply literal_insert_pair_heads 3 U y (value v 3 N) uCard yNoU
      ((h.topD.value_maximal uSub uCard).trans pN)
    intro t ht
    have hmax := aMaxD t (outside.right_subset ht)
    have hf : v 3 a ≤ value v 3 P - v 3 z + v 3 g := fundedG
    have hy : v 3 y ≤ v 3 z := h.ctx.favorites 3 y
    rw [nValue]
    linarith
  have dKM : ∀ t ∈ M, value v 3 (M.erase t) ≤ value v 3 K := by
    apply literal_insert_pair_heads 3 U y (value v 3 K) uCard yNoU
      ((h.topD.value_maximal uSub uCard).trans dP)
    intro t ht
    have hmax := aMaxD t (outside.right_subset ht)
    have hy : v 3 y ≤ v 3 z := h.ctx.favorites 3 y
    rw [kValue]
    linarith
  exact stable_swap_literal_complete h outside ag uw cFloor cM dM dP dKM

end Pro211HigherCap
