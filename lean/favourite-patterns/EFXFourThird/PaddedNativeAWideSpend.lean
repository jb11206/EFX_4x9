import EFXFourThird.PaddedNativeYTransfer

/-! The two literal A-paid native-head spends used in both padded-wide orientations. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

private theorem padded_spend_relabel
    {Q T : Agent → Finset Good} (hQ : Complete Q) (e : Equiv.Perm Agent)
    (he : ∀ i, T i = Q (e i)) : Complete T := by
  intro a
  obtain ⟨i,hi,hu⟩ := hQ a
  refine ⟨e.symm i,by change a ∈ T (e.symm i); rw [he,Equiv.apply_symm_apply]; exact hi,?_⟩
  intro j hj
  apply e.injective
  rw [Equiv.apply_symm_apply]
  change a ∈ T j at hj
  rw [he] at hj
  exact hu (e j) hj

private theorem padded_swap03 {I J K L : Finset Good}
    (h : Complete (![I,J,K,L] : Agent → Finset Good)) :
    Complete (![L,J,K,I] : Agent → Finset Good) := by
  apply padded_spend_relabel h (Equiv.swap (0 : Agent) 3)
  intro i
  fin_cases i <;> rfl

private theorem padded_swap13 {I J K L : Finset Good}
    (h : Complete (![I,J,K,L] : Agent → Finset Good)) :
    Complete (![I,L,K,J] : Agent → Finset Good) := by
  apply padded_spend_relabel h (Equiv.swap (1 : Agent) 3)
  intro i
  fin_cases i <;> rfl

theorem padded_native_mount_inventory
    {x y z r t : Good} {W S : Finset Good}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hr : r ∈ threeTails x y z)
    (hStock : ScalarStock (insert y ((threeTails x y z).erase r)) W S)
    (ht : t ∈ W) :
    Complete (![{x},W.erase t,S,insert t ({z,r} : Finset Good)] : Agent → Finset Good) := by
  let K : Finset Good := {z,r}
  have hKW : Disjoint K W := by
    simp only [K,Finset.disjoint_insert_left,Finset.disjoint_singleton_left]
    constructor
    · intro h
      rcases Finset.mem_insert.mp (hStock.left_subset h) with he | he
      · exact hyz.symm he
      · exact (threeTails_avoids (Finset.mem_of_mem_erase he)).2.2 rfl
    · intro h
      rcases Finset.mem_insert.mp (hStock.left_subset h) with he | he
      · exact (threeTails_avoids hr).2.1 he
      · exact (Finset.mem_erase.mp he).1 rfl
  have old : ScalarStock (K ∪ W) K W := ⟨hKW,rfl⟩
  have hc := complete_padded_native_cut hxy hxz hyz hr hStock
  exact padded_swap03 (complete_recut_first_two (padded_swap03 hc) old (old.transfer ht))

private theorem padded_native_x_not_active
    {x y z r : Good} {W S : Finset Good}
    (hxy : x ≠ y)
    (h : ScalarStock (insert y ((threeTails x y z).erase r)) W S) : x ∉ W := by
  intro hx
  rcases Finset.mem_insert.mp (h.left_subset hx) with he | he
  · exact hxy he
  · exact (threeTails_avoids (Finset.mem_of_mem_erase he)).1 rfl

private theorem padded_native_one_triple_finish
    {v : Valuation} {x y z r : Good} (ctx : OrientedThreeAnchors v x y z)
    {W S : Finset Good}
    (cut : GreedyPhysicalInvariant v 2 y (insert y ((threeTails x y z).erase r)) (W,S))
    (hWc : W.card = 4) (hSc : S.card = 2)
    (wide : PaddedActiveTwoHeads v x z r W)
    {A B : Finset Good} {t : Good} (ht : t ∈ W)
    (hStock : Complete (![A,B,S,W.erase t] : Agent → Finset Good))
    (hAc : A.card = 2) (hBc : B.card = 2)
    (af : v 0 x ≤ value v 0 A) (bf : v 1 x ≤ value v 1 B)
    (df : v 3 z ≤ value v 3 (W.erase t)) : HasCompleteEFX v := by
  let X : Agent → Finset Good := ![A,B,S,W.erase t]
  have floor (i : Agent) : v i (threeAnchors x y z i) ≤ value v i (X i) := by
    fin_cases i
    · exact af
    · exact bf
    · exact cut.floorRight
    · exact df
  have wc : (W.erase t).card = 3 := by rw [Finset.card_erase_of_mem ht,hWc]
  refine ⟨X,hStock,?_⟩
  intro i j g hg
  fin_cases j
  · exact (small_bundle_head_le_favorite v ctx.nonnegative i _ (ctx.favorites i) A hAc.le g hg).trans (floor i)
  · exact (small_bundle_head_le_favorite v ctx.nonnegative i _ (ctx.favorites i) B hBc.le g hg).trans (floor i)
  · exact (small_bundle_head_le_favorite v ctx.nonnegative i _ (ctx.favorites i) S hSc.le g hg).trans (floor i)
  · change g ∈ W.erase t at hg
    have hh : (W.erase t |>.erase g).card = 2 := by rw [Finset.card_erase_of_mem hg,wc]
    have hs : (W.erase t |>.erase g) ⊆ W := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    fin_cases i
    · exact (wide.shared 0 (Or.inl rfl) _ hs hh).trans af
    · exact (wide.shared 1 (Or.inr rfl) _ hs hh).trans bf
    · exact (value_erase_le v ctx.nonnegative 2 (W.erase t) g hg).trans (cut.scalar.1 t ht)
    · exact value_erase_le v ctx.nonnegative 3 (W.erase t) g hg

/-- If A charges the old native pair, spend it while D takes its actual
strictly paid W head and B gets x with the physical omission. -/
theorem padded_native_A_native_pair_spend
    {v : Valuation} {x y z r : Good} (ctx : OrientedThreeAnchors v x y z)
    (hr : r ∈ threeTails x y z) (W S : Finset Good)
    (refuse : PaddedWideRefusal v x y z r ((threeTails x y z).erase r) W S)
    (hWc : W.card = 4) (hSc : S.card = 2)
    (wide : PaddedActiveTwoHeads v x z r W)
    (hA : v 0 x < v 0 z + v 0 r) : HasCompleteEFX v := by
  obtain ⟨u,hu,hd⟩ := refuse.d_refusal
  have xr := padded_native_x_not_active ctx.xy refuse.cut.stock
  have hxu : x ≠ u := fun he => xr (he.symm ▸ hu)
  have hzr : z ≠ r := (threeTails_avoids hr).2.2.symm
  have so : ScalarStock (insert x W) ({x} : Finset Good) W :=
    ⟨Finset.disjoint_singleton_left.mpr xr,by simp⟩
  have recut := complete_recut_first_two
    (complete_padded_native_cut ctx.xy ctx.xz ctx.yz hr refuse.cut.stock) so (so.transfer hu)
  have placed : Complete (![{z,r},{x,u},S,W.erase u] : Agent → Finset Good) := by
    have move := padded_swap13 (padded_swap03 recut)
    simpa [Finset.pair_comm] using move
  refine padded_native_one_triple_finish ctx refuse.cut hWc hSc wide hu placed ?_ ?_ ?_ ?_ ?_
  · simp [Finset.card_insert_of_notMem,hzr]
  · simp [Finset.card_insert_of_notMem,hxu]
  · rw [value_physical_pair v 0 hzr]; exact hA.le
  · rw [value_physical_pair v 1 hxu]; exact le_add_of_nonneg_right (ctx.nonnegative 1 u)
  · linarith [ctx.nonnegative 3 r]

/-- If A charges the newly mounted z+t instead, spend exactly that
physical pair, refund r to x, and keep D's z-floor through t_D ≤ r_D. -/
theorem padded_native_A_new_native_pair_spend
    {v : Valuation} {x y z r t : Good} (ctx : OrientedThreeAnchors v x y z)
    (hr : r ∈ threeTails x y z) (W S : Finset Good)
    (refuse : PaddedWideRefusal v x y z r ((threeTails x y z).erase r) W S)
    (hWc : W.card = 4) (hSc : S.card = 2)
    (wide : PaddedActiveTwoHeads v x z r W)
    (ht : t ∈ W) (hPure : t ∈ (threeTails x y z).erase r)
    (hdt : v 3 t ≤ v 3 r) (hA : v 0 x < v 0 z + v 0 t) : HasCompleteEFX v := by
  obtain ⟨htx,hty,htz⟩ := threeTails_avoids (Finset.mem_of_mem_erase hPure)
  have htr := (Finset.mem_erase.mp hPure).1
  have hrx := (threeTails_avoids hr).1
  have hzr := (threeTails_avoids hr).2.2.symm
  let K : Finset Good := {z,r}
  let T := insert t K
  have h0 : ScalarStock (insert x T) ({x} : Finset Good) T :=
    ⟨Finset.disjoint_singleton_left.mpr (by simp [T,K,ctx.xz,htx.symm,hrx.symm]),by simp⟩
  have h1 : ScalarStock (insert x T) ({z,t} : Finset Good) ({x,r} : Finset Good) := by
    constructor
    · simp [ctx.xz,htx.symm,hzr.symm,htr.symm]
    · ext a; simp [T,K]; tauto
  have placed : Complete (![{z,t},{x,r},S,W.erase t] : Agent → Finset Good) :=
    complete_recut_first_two (padded_swap13 (padded_native_mount_inventory ctx.xy ctx.xz ctx.yz hr refuse.cut.stock ht)) h0 h1
  obtain ⟨u,hu,hd⟩ := refuse.d_refusal
  have hD := value_erase_le v ctx.nonnegative 3 W u hu
  have eq := value_erase v 3 t W ht
  refine padded_native_one_triple_finish ctx refuse.cut hWc hSc wide ht placed ?_ ?_ ?_ ?_ ?_
  · simp [Finset.card_insert_of_notMem,htz.symm]
  · simp [Finset.card_insert_of_notMem,hrx.symm]
  · rw [value_physical_pair v 0 htz.symm]; exact hA.le
  · rw [value_physical_pair v 1 hrx.symm]; exact le_add_of_nonneg_right (ctx.nonnegative 1 r)
  · linarith

end EFXFourThird
