import EFXFourThird.PaddedNativePWideOpposite

/-! The second mounted native-D trial of the P-wide proof: B keeps its
actual old short pair and C receives the peeled pure triple. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

private theorem padded_mount_swap_middle {I J K L : Finset Good}
    (h : Complete (![I,J,K,L] : Agent → Finset Good)) :
    Complete (![I,K,J,L] : Agent → Finset Good) := by
  intro g
  obtain ⟨i,hi,hu⟩ := h g
  let e := Equiv.swap (1 : Agent) 2
  have he (j : Agent) : (![I,K,J,L] : Agent → Finset Good) j =
      (![I,J,K,L] : Agent → Finset Good) (e j) := by
    fin_cases j <;> rfl
  refine ⟨e.symm i,?_ ,?_⟩
  · change g ∈ (![I,K,J,L] : Agent → Finset Good) (e.symm i)
    rw [he,Equiv.apply_symm_apply]; exact hi
  · intro j hj
    apply e.injective
    rw [Equiv.apply_symm_apply]
    change g ∈ (![I,K,J,L] : Agent → Finset Good) j at hj
    rw [he] at hj
    exact hu (e j) hj

theorem padded_native_reverse_mount_finish
    {v : Valuation} {x y z r t : Good} (ctx : OrientedThreeAnchors v x y z)
    (hr : r ∈ threeTails x y z) {W S : Finset Good}
    (cut : GreedyPhysicalInvariant v 2 y (insert y ((threeTails x y z).erase r)) (W,S))
    (hWc : W.card = 4) (hSc : S.card = 2)
    (wide : PaddedActiveTwoHeads v x z r W)
    (ht : t ∈ W) (hPure : t ∈ (threeTails x y z).erase r)
    (afK : v 0 z + v 0 r ≤ v 0 x) (afzt : v 0 z + v 0 t ≤ v 0 x)
    (bfK : v 1 z + v 1 r ≤ value v 1 S)
    (cfK : v 2 z + v 2 r ≤ value v 2 (W.erase t))
    (bfyt : v 1 y + v 1 t ≤ value v 1 S)
    (cfyt : v 2 y + v 2 t ≤ value v 2 (W.erase t))
    (bC : ∀ g ∈ W.erase t, value v 1 ((W.erase t).erase g) ≤ value v 1 S) :
    HasCompleteEFX v := by
  let C := W.erase t
  let K : Finset Good := {z,r}
  let D := insert t K
  let X : Agent → Finset Good := ![{x},S,C,D]
  have htz := (threeTails_avoids (Finset.mem_of_mem_erase hPure)).2.2
  have htr := (Finset.mem_erase.mp hPure).1
  have htK : t ∉ K := by simp [K,htz,htr]
  have hzr : z ≠ r := (threeTails_avoids hr).2.2.symm
  have hKc : K.card = 2 := by simp [K,Finset.card_insert_of_notMem,hzr]
  have hCc : C.card = 3 := by rw [Finset.card_erase_of_mem ht,hWc]
  have dK : v 3 z + v 3 r ≤ value v 3 D := by
    rw [← value_physical_pair v 3 hzr]
    exact value_subset_monotone ctx.nonnegative 3 (Finset.subset_insert _ _)
  have dFloor : v 3 z ≤ value v 3 D := (le_add_of_nonneg_right (ctx.nonnegative 3 r)).trans dK
  have cf : v 2 y ≤ value v 2 C := by linarith [ctx.nonnegative 2 t]
  have dAtoms : ∀ a ∈ K, v 1 a ≤ v 1 y := by
    intro a ha
    rcases Finset.mem_insert.mp ha with he | he
    · rw [he]; exact ctx.anchor_order
    · rw [Finset.mem_singleton.mp he]; exact ctx.pure_ceiling r hr
  have hApaidpure : v 0 t + v 0 r ≤ v 0 x := by
    have hrT : ({t,r} : Finset Good) ⊆ threeTails x y z :=
      Finset.insert_subset_iff.mpr ⟨Finset.mem_of_mem_erase hPure,Finset.singleton_subset_iff.mpr hr⟩
    have hc : ({t,r} : Finset Good).card = 2 := by simp [Finset.card_insert_of_notMem,htr]
    have hh := (three_anchors_shared_pure_pair_caps ctx.nonnegative x y z ctx.xy ctx.xz ctx.yz
      ctx.no_seed 0 (Or.inl rfl) {t,r} hrT hc).le
    rwa [value_physical_pair v 0 htr] at hh
  refine ⟨X,padded_mount_swap_middle
    (padded_native_mount_inventory ctx.xy ctx.xz ctx.yz hr cut.stock ht),?_⟩
  intro i j g hg
  fin_cases j
  · have he : g = x := by simpa [X] using hg
    subst g
    simpa [X,value] using value_nonnegative v ctx.nonnegative i (X i)
  · change g ∈ S at hg
    fin_cases i
    · simpa [X,value] using small_bundle_head_le_favorite v ctx.nonnegative 0 x (ctx.favorites 0) S hSc.le g hg
    · exact value_erase_le v ctx.nonnegative 1 S g hg
    · exact (small_bundle_head_le_favorite v ctx.nonnegative 2 y (ctx.favorites 2) S hSc.le g hg).trans cf
    · exact (small_bundle_head_le_favorite v ctx.nonnegative 3 z (ctx.favorites 3) S hSc.le g hg).trans dFloor
  · change g ∈ C at hg
    have hc : (C.erase g).card = 2 := by rw [Finset.card_erase_of_mem hg,hCc]
    have hs : C.erase g ⊆ W := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    fin_cases i
    · simpa [X,value] using wide.shared 0 (Or.inl rfl) _ hs hc
    · exact bC g hg
    · exact value_erase_le v ctx.nonnegative 2 C g hg
    · exact (wide.guardD _ hs hc).trans dK
  · change g ∈ D at hg
    fin_cases i
    · change value v 0 (D.erase g) ≤ value v 0 ({x} : Finset Good)
      rw [show value v 0 ({x} : Finset Good) = v 0 x by simp [value]]
      refine literal_insert_pair_heads 0 K t _ hKc htK ?_ ?_ g hg
      · rw [value_physical_pair v 0 hzr]; exact afK
      · intro a ha
        rcases Finset.mem_insert.mp ha with he | he
        · rw [he]; linarith
        · rw [Finset.mem_singleton.mp he]; exact hApaidpure
    · change value v 1 (D.erase g) ≤ value v 1 S
      refine literal_insert_pair_heads 1 K t _ hKc htK ?_ ?_ g hg
      · rw [value_physical_pair v 1 hzr]; exact bfK
      · intro a ha
        linarith [dAtoms a ha]
    · change value v 2 (D.erase g) ≤ value v 2 C
      refine literal_insert_pair_heads 2 K t _ hKc htK ?_ ?_ g hg
      · rw [value_physical_pair v 2 hzr]; exact cfK
      · intro a ha
        have fav : Favorite v 2 y := ctx.favorites 2
        linarith [fav a]
    · exact value_erase_le v ctx.nonnegative 3 D g hg

end EFXFourThird
