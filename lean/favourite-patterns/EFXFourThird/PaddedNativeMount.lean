import EFXFourThird.PaddedNativeAWideSpend

/-! Literal check of the padded-native trial with old wide side cropped. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem padded_native_active_atom_le_y_one
    {v : Valuation} {x y z r t : Good} (ctx : OrientedThreeAnchors v x y z)
    (ht : t ∈ insert y ((threeTails x y z).erase r)) : v 1 t ≤ v 1 y := by
  rcases Finset.mem_insert.mp ht with h | h
  · rw [h]
  · exact ctx.pure_ceiling t (Finset.mem_of_mem_erase h)

theorem padded_native_mount_finish
    {v : Valuation} {x y z r t : Good} (ctx : OrientedThreeAnchors v x y z)
    (hr : r ∈ threeTails x y z) {W S : Finset Good}
    (cut : GreedyPhysicalInvariant v 2 y (insert y ((threeTails x y z).erase r)) (W,S))
    (hWc : W.card = 4) (hSc : S.card = 2)
    (wide : PaddedActiveTwoHeads v x z r W)
    (ht : t ∈ W) (hPure : t ∈ (threeTails x y z).erase r)
    (afK : v 0 z + v 0 r ≤ v 0 x) (afzt : v 0 z + v 0 t ≤ v 0 x)
    (bfK : v 1 z + v 1 r ≤ value v 1 (W.erase t))
    (cfK : v 2 z + v 2 r ≤ value v 2 S)
    (bfyt : v 1 y + v 1 t ≤ value v 1 (W.erase t))
    (cfyt : v 2 y + v 2 t ≤ value v 2 S) : HasCompleteEFX v := by
  let B := W.erase t
  let K : Finset Good := {z,r}
  let D := insert t K
  let X : Agent → Finset Good := ![{x},B,S,D]
  have hxT : t ∈ insert y ((threeTails x y z).erase r) := cut.stock.left_subset ht
  have htK : t ∉ K := by
    rcases Finset.mem_insert.mp hxT with h | h
    · rw [h]; simp [K,ctx.yz,(threeTails_avoids hr).2.1.symm]
    · obtain ⟨htr,hL⟩ := Finset.mem_erase.mp h
      simp [K,(threeTails_avoids hL).2.2,htr]
  have hzr : z ≠ r := (threeTails_avoids hr).2.2.symm
  have hKc : K.card = 2 := by simp [K,Finset.card_insert_of_notMem,hzr]
  have hBc : B.card = 3 := by rw [Finset.card_erase_of_mem ht,hWc]
  have dK : v 3 z + v 3 r ≤ value v 3 D := by
    rw [← value_physical_pair v 3 hzr]
    exact value_subset_monotone ctx.nonnegative 3 (Finset.subset_insert _ _)
  have dFloor : v 3 z ≤ value v 3 D := (le_add_of_nonneg_right (ctx.nonnegative 3 r)).trans dK
  have bf : v 1 y ≤ value v 1 B := by linarith [ctx.nonnegative 1 t]
  have bfS (a : Good) (ha : a ∈ S) : v 1 a ≤ value v 1 B :=
    (padded_native_active_atom_le_y_one ctx (cut.stock.right_subset ha)).trans bf
  refine ⟨X,padded_native_mount_inventory ctx.xy ctx.xz ctx.yz hr cut.stock ht,?_⟩
  intro i j g hg
  fin_cases j
  · have he : g = x := by simpa [X] using hg
    subst g
    simpa [X,value] using value_nonnegative v ctx.nonnegative i (X i)
  · change g ∈ B at hg
    have hc : (B.erase g).card = 2 := by rw [Finset.card_erase_of_mem hg,hBc]
    have hs : B.erase g ⊆ W := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    fin_cases i
    · simpa [X,value] using wide.shared 0 (Or.inl rfl) _ hs hc
    · exact value_erase_le v ctx.nonnegative 1 B g hg
    · exact (value_erase_le v ctx.nonnegative 2 B g hg).trans (cut.scalar.1 t ht)
    · exact (wide.guardD _ hs hc).trans dK
  · change g ∈ S at hg
    fin_cases i
    · simpa [X,value] using small_bundle_head_le_favorite v ctx.nonnegative 0 x (ctx.favorites 0) S hSc.le g hg
    · have hcard : (S.erase g).card = 1 := by rw [Finset.card_erase_of_mem hg,hSc]
      obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hcard
      have hs : a ∈ S := Finset.mem_of_mem_erase (show a ∈ S.erase g by simp [ha])
      change value v 1 (S.erase g) ≤ value v 1 B
      simpa [ha,value] using bfS a hs
    · exact value_erase_le v ctx.nonnegative 2 S g hg
    · exact (small_bundle_head_le_favorite v ctx.nonnegative 3 z (ctx.favorites 3) S hSc.le g hg).trans dFloor
  · change g ∈ D at hg
    fin_cases i
    · change value v 0 (D.erase g) ≤ value v 0 ({x} : Finset Good)
      rw [show value v 0 ({x} : Finset Good) = v 0 x by simp [value]]
      refine literal_insert_pair_heads 0 K t _ hKc htK ?_ ?_ g hg
      · rw [value_physical_pair v 0 hzr]; exact afK
      · intro a ha
        rcases Finset.mem_insert.mp ha with he | he
        · rw [he]; linarith
        · rw [Finset.mem_singleton.mp he]
          have hrT : ({t,r} : Finset Good) ⊆ threeTails x y z :=
            Finset.insert_subset_iff.mpr ⟨Finset.mem_of_mem_erase hPure,Finset.singleton_subset_iff.mpr hr⟩
          have htr := (Finset.mem_erase.mp hPure).1
          have hc : ({t,r} : Finset Good).card = 2 := by simp [Finset.card_insert_of_notMem,htr]
          have hc0 := (three_anchors_shared_pure_pair_caps ctx.nonnegative x y z ctx.xy ctx.xz ctx.yz
            ctx.no_seed 0 (Or.inl rfl) {t,r} hrT hc).le
          rw [value_physical_pair v 0 htr] at hc0
          exact hc0
    · change value v 1 (D.erase g) ≤ value v 1 B
      refine literal_insert_pair_heads 1 K t _ hKc htK ?_ ?_ g hg
      · rw [value_physical_pair v 1 hzr]; exact bfK
      · intro a ha
        have hya : v 1 a ≤ v 1 y := by
          rcases Finset.mem_insert.mp ha with he | he
          · rw [he]; exact ctx.anchor_order
          · rw [Finset.mem_singleton.mp he]; exact ctx.pure_ceiling r hr
        linarith
    · change value v 2 (D.erase g) ≤ value v 2 S
      refine literal_insert_pair_heads 2 K t _ hKc htK ?_ ?_ g hg
      · rw [value_physical_pair v 2 hzr]; exact cfK
      · intro a ha
        have fav : Favorite v 2 y := ctx.favorites 2
        linarith [fav a]
    · exact value_erase_le v ctx.nonnegative 3 D g hg

end EFXFourThird
