import EFXFourThird.PaddedNativeGuards

/-! Literal 3/3 and A-wide crop portions of the padded-native proof. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem padded_native_guarded_chooser_finish
    {v : Valuation} {x y z r : Good} (ctx : OrientedThreeAnchors v x y z)
    (hr : r ∈ threeTails x y z) (U V : Finset Good)
    (hStock : ScalarStock (insert y ((threeTails x y z).erase r)) U V)
    (hScalar : ScalarIsEFX v 2 U V)
    (hcU : v 2 y ≤ value v 2 U) (hcV : v 2 y ≤ value v 2 V)
    (hAU : ∀ t ∈ U, value v 0 (U.erase t) ≤ v 0 x)
    (hAV : ∀ t ∈ V, value v 0 (V.erase t) ≤ v 0 x)
    (hDU : ∀ t ∈ U, value v 3 (U.erase t) ≤ v 3 z + v 3 r)
    (hDV : ∀ t ∈ V, value v 3 (V.erase t) ≤ v 3 z + v 3 r) : HasCompleteEFX v := by
  let K : Finset Good := {z,r}
  have hzr : z ≠ r := (threeTails_avoids hr).2.2.symm
  have hKc : K.card = 2 := by simp [K,Finset.card_insert_of_notMem,hzr]
  have hDK : value v 3 K = v 3 z + v 3 r := value_physical_pair v 3 hzr
  have buyK (Q : Finset Good) (hq : v 1 y ≤ value v 1 Q) :
      ∀ t ∈ K, value v 1 (K.erase t) ≤ value v 1 Q := by
    intro t ht
    have hm : (K.erase t).card = 1 := by rw [Finset.card_erase_of_mem ht,hKc]
    obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hm
    have htK := Finset.mem_of_mem_erase (show a ∈ K.erase t by simp [ha])
    have hv : v 1 a ≤ v 1 y := by
      rcases Finset.mem_insert.mp htK with he | he
      · rw [he]; exact ctx.anchor_order
      · rw [Finset.mem_singleton.mp he]; exact ctx.pure_ceiling r hr
    rw [ha]
    simpa [value] using hv.trans hq
  have hExists : v 1 y ≤ value v 1 U ∨ v 1 y ≤ value v 1 V := by
    have hy : y ∈ U ∪ V := by rw [hStock.union_eq]; exact Finset.mem_insert_self _ _
    rcases Finset.mem_union.mp hy with h | h
    · exact Or.inl (atom_le_whole_of_member ctx.nonnegative 1 U h)
    · exact Or.inr (atom_le_whole_of_member ctx.nonnegative 1 V h)
  have finish (Q S : Finset Good)
      (hS : ScalarStock (insert y ((threeTails x y z).erase r)) Q S)
      (hs : ScalarIsEFX v 2 Q S) (hY : v 2 y ≤ value v 2 S)
      (aQ : ∀ t ∈ Q, value v 0 (Q.erase t) ≤ v 0 x)
      (aS : ∀ t ∈ S, value v 0 (S.erase t) ≤ v 0 x)
      (dQ : ∀ t ∈ Q, value v 3 (Q.erase t) ≤ v 3 z + v 3 r)
      (dS : ∀ t ∈ S, value v 3 (S.erase t) ≤ v 3 z + v 3 r)
      (hB : value v 1 S ≤ value v 1 Q) (hBy : v 1 y ≤ value v 1 Q) :
      HasCompleteEFX v := by
    let X : Agent → Finset Good := ![{x},Q,S,K]
    have hGeom : Complete X := complete_padded_native_cut ctx.xy ctx.xz ctx.yz hr hS
    refine ⟨X,hGeom,?_⟩
    intro i j t ht
    fin_cases j
    · have he : t = x := by simpa [X] using ht
      subst t
      simpa [X,value] using value_nonnegative v ctx.nonnegative i (X i)
    · fin_cases i
      · simpa [X,value] using aQ t ht
      · exact value_erase_le v ctx.nonnegative 1 Q t ht
      · exact hs.1 t ht
      · exact (dQ t ht).trans (le_of_eq hDK.symm)
    · fin_cases i
      · simpa [X,value] using aS t ht
      · exact (value_erase_le v ctx.nonnegative 1 S t ht).trans hB
      · exact value_erase_le v ctx.nonnegative 2 S t ht
      · exact (dS t ht).trans (le_of_eq hDK.symm)
    · fin_cases i
      · simpa [X,value] using small_bundle_head_le_favorite v ctx.nonnegative 0 x
          (ctx.favorites 0) K hKc.le t ht
      · exact buyK Q hBy t ht
      · exact (small_bundle_head_le_favorite v ctx.nonnegative 2 y (ctx.favorites 2) K hKc.le t ht).trans hY
      · exact value_erase_le v ctx.nonnegative 3 K t ht
  rcases le_total (value v 1 V) (value v 1 U) with h | h
  · have fy : v 1 y ≤ value v 1 U := by
      rcases hExists with he | he
      · exact he
      · exact he.trans h
    exact finish U V hStock hScalar hcV hAU hAV hDU hDV h fy
  · have fy : v 1 y ≤ value v 1 V := by
      rcases hExists with he | he
      · exact he.trans h
      · exact he
    exact finish V U hStock.symm hScalar.symm hcU hAV hAU hDV hDU h fy

/-- Exact initial 3/3 exit of the pinned padded-native proof. -/
theorem padded_native_actual_balanced_finish
    {v : Valuation} {x y z r : Good} (ctx : OrientedThreeAnchors v x y z)
    (hr : r ∈ threeTails x y z) (U V : Finset Good)
    (hCut : GreedyPhysicalInvariant v 2 y (insert y ((threeTails x y z).erase r)) (U,V))
    (hUc : U.card = 3) (hVc : V.card = 3)
    (hU : PaddedActiveTwoHeads v x z r U) (hV : PaddedActiveTwoHeads v x z r V) :
    HasCompleteEFX v := by
  apply padded_native_guarded_chooser_finish ctx hr U V hCut.stock hCut.scalar hCut.floorLeft hCut.floorRight
  · intro t ht
    exact hU.shared 0 (Or.inl rfl) _ (Finset.erase_subset _ _)
      (by rw [Finset.card_erase_of_mem ht,hUc])
  · intro t ht
    exact hV.shared 0 (Or.inl rfl) _ (Finset.erase_subset _ _)
      (by rw [Finset.card_erase_of_mem ht,hVc])
  · intro t ht
    exact hU.guardD _ (Finset.erase_subset _ _) (by rw [Finset.card_erase_of_mem ht,hUc])
  · intro t ht
    exact hV.guardD _ (Finset.erase_subset _ _) (by rw [Finset.card_erase_of_mem ht,hVc])

private theorem paid_wide_head_keep_x
    {A : Finset Good} {x t : Good} (hx : x ∉ A) (ht : t ∈ A) :
    ScalarStock (insert x A) (A.erase t) ({x,t} : Finset Good) := by
  have h : ScalarStock (insert x A) ({x} : Finset Good) A :=
    ⟨Finset.disjoint_singleton_left.mpr hx,by simp⟩
  simpa [Finset.pair_comm] using (h.transfer ht).symm

/-- An actual shared-A wide veto is spent before any D-wide veto
comparison is needed. The remaining C and D packets keep their labels. -/
theorem padded_native_A_wide_spend
    {v : Valuation} {x y z r : Good} (ctx : OrientedThreeAnchors v x y z)
    (hr : r ∈ threeTails x y z) (W S : Finset Good)
    (hCut : GreedyPhysicalInvariant v 2 y (insert y ((threeTails x y z).erase r)) (W,S))
    (hWc : W.card = 4) (hSc : S.card = 2)
    (hW : PaddedActiveTwoHeads v x z r W)
    {t : Good} (ht : t ∈ W) (hSpend : v 0 x < value v 0 (W.erase t)) :
    HasCompleteEFX v := by
  let A := W.erase t
  let B : Finset Good := {x,t}
  let K : Finset Good := {z,r}
  let X : Agent → Finset Good := ![A,B,S,K]
  have hxW : x ∉ W := by
    intro hx
    rcases Finset.mem_insert.mp (hCut.stock.left_subset hx) with he | he
    · exact ctx.xy he
    · exact (threeTails_avoids (Finset.mem_of_mem_erase he)).1 rfl
  have init := complete_padded_native_cut ctx.xy ctx.xz ctx.yz hr hCut.stock
  have hOld : ScalarStock (insert x W) ({x} : Finset Good) W :=
    ⟨Finset.disjoint_singleton_left.mpr hxW,by simp⟩
  have hStock : Complete X := complete_recut_first_two init hOld (paid_wide_head_keep_x hxW ht)
  have hxt : x ≠ t := fun he => hxW (he.symm ▸ ht)
  have hzr : z ≠ r := (threeTails_avoids hr).2.2.symm
  have hBc : B.card = 2 := by simp [B,Finset.card_insert_of_notMem,hxt]
  have hKc : K.card = 2 := by simp [K,Finset.card_insert_of_notMem,hzr]
  have hAc : A.card = 3 := by rw [Finset.card_erase_of_mem ht,hWc]
  have hKp : value v 3 K = v 3 z + v 3 r := value_physical_pair v 3 hzr
  have hBf : v 1 x ≤ value v 1 B := by
    rw [value_physical_pair v 1 hxt]
    exact le_add_of_nonneg_right (ctx.nonnegative 1 t)
  have hDf : v 3 z ≤ value v 3 K := by
    rw [hKp]; exact le_add_of_nonneg_right (ctx.nonnegative 3 r)
  have hFloor (i : Agent) : v i (threeAnchors x y z i) ≤ value v i (X i) := by
    fin_cases i
    · exact hSpend.le
    · exact hBf
    · exact hCut.floorRight
    · exact hDf
  refine ⟨X,hStock,?_⟩
  intro i j g hg
  fin_cases j
  · change g ∈ A at hg
    have hcard : (A.erase g).card = 2 := by rw [Finset.card_erase_of_mem hg,hAc]
    have hs : A.erase g ⊆ W := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    fin_cases i
    · exact value_erase_le v ctx.nonnegative 0 A g hg
    · exact (hW.shared 1 (Or.inr rfl) _ hs hcard).trans hBf
    · exact (value_erase_le v ctx.nonnegative 2 A g hg).trans (hCut.scalar.1 t ht)
    · exact (hW.guardD _ hs hcard).trans (le_of_eq hKp.symm)
  · exact (small_bundle_head_le_favorite v ctx.nonnegative i _ (ctx.favorites i) B hBc.le g hg).trans (hFloor i)
  · exact (small_bundle_head_le_favorite v ctx.nonnegative i _ (ctx.favorites i) S hSc.le g hg).trans (hFloor i)
  · exact (small_bundle_head_le_favorite v ctx.nonnegative i _ (ctx.favorites i) K hKc.le g hg).trans (hFloor i)

end EFXFourThird
