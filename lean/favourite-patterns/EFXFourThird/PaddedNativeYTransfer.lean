import EFXFourThird.PaddedNativeYInvoice

/-! The two exact y-wide transfers where D takes the entire old wide side. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem head_omitting_cheapest_is_greatest
    (v : Valuation) (i : Agent) (W : Finset Good) (t : Good) (ht : t ∈ W)
    (hmin : ∀ s ∈ W, v i t ≤ v i s) :
    ∀ s ∈ W, value v i (W.erase s) ≤ value v i (W.erase t) := by
  intro s hs
  linarith [value_erase v i s W hs,value_erase v i t W ht,hmin s hs]

private theorem padded_relabel_inventory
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

/-- The common literal guard for both whole-wide moves: D owns W, the
other detached row and B split the actual short S and K packets. -/
theorem padded_native_wide_D_take
    {v : Valuation} {x y z r : Good} (ctx : OrientedThreeAnchors v x y z)
    (hr : r ∈ threeTails x y z) (W S : Finset Good) (hSc : S.card = 2)
    (refuse : PaddedWideRefusal v x y z r ((threeTails x y z).erase r) W S)
    (B C : Finset Good)
    (roles : (B = S ∧ C = ({z,r} : Finset Good)) ∨ (B = ({z,r} : Finset Good) ∧ C = S))
    (bW : ∀ t ∈ W, value v 1 (W.erase t) ≤ value v 1 B)
    (cW : ∀ t ∈ W, value v 2 (W.erase t) ≤ value v 2 C)
    (bFloor : v 1 y ≤ value v 1 B) (cFloor : v 2 y ≤ value v 2 C) :
    HasCompleteEFX v := by
  let K : Finset Good := {z,r}
  let Y : Agent → Finset Good := ![{x},W,S,K]
  let X : Agent → Finset Good := ![{x},B,C,W]
  have hzr : z ≠ r := (threeTails_avoids hr).2.2.symm
  have hK : K.card = 2 := by simp [K,Finset.card_insert_of_notMem,hzr]
  have hY : Complete Y := complete_padded_native_cut ctx.xy ctx.xz ctx.yz hr refuse.cut.stock
  have hStock : Complete X := by
    rcases roles with h | h
    · let e : Equiv.Perm Agent := (Equiv.swap (1 : Agent) 2).trans (Equiv.swap (1 : Agent) 3)
      refine padded_relabel_inventory hY e ?_
      intro i
      fin_cases i
      · change ({x} : Finset Good) = Y (e 0)
        rw [show e 0 = 0 by decide]; rfl
      · change B = Y (e 1)
        rw [show e 1 = 2 by decide,h.1]; rfl
      · change C = Y (e 2)
        rw [show e 2 = 3 by decide,h.2]; rfl
      · change W = Y (e 3)
        rw [show e 3 = 1 by decide]; rfl
    · let e := Equiv.swap (1 : Agent) 3
      refine padded_relabel_inventory hY e ?_
      intro i
      fin_cases i
      · change ({x} : Finset Good) = Y (e 0)
        rw [show e 0 = 0 by decide]; rfl
      · change B = Y (e 1)
        rw [show e 1 = 3 by decide,h.1]; rfl
      · change C = Y (e 2)
        rw [show e 2 = 2 by decide,h.2]; rfl
      · change W = Y (e 3)
        rw [show e 3 = 1 by decide]; rfl
  obtain ⟨t,ht,hv⟩ := refuse.d_refusal
  have dFloor : v 3 z ≤ value v 3 W := by
    linarith [ctx.nonnegative 3 r, value_erase_le v ctx.nonnegative 3 W t ht]
  have pairW (T : Finset Good) (hT : T = B ∨ T = C) :
      T.card = 2 ∧ ∀ a ∈ T, v 1 a ≤ v 1 y := by
    have which : T = S ∨ T = K := by
      rcases roles with he | he <;> rcases hT with hT | hT
      · exact Or.inl (hT.trans he.1)
      · exact Or.inr (hT.trans he.2)
      · exact Or.inr (hT.trans he.1)
      · exact Or.inl (hT.trans he.2)
    rcases which with he | he
    · rw [he]
      refine ⟨hSc,?_⟩
      intro a ha
      rcases Finset.mem_insert.mp (refuse.cut.stock.right_subset ha) with he | he
      · rw [he]
      · exact ctx.pure_ceiling a (Finset.mem_of_mem_erase he)
    · rw [he]
      refine ⟨hK,?_⟩
      intro a ha
      rcases Finset.mem_insert.mp ha with hh | hh
      · rw [hh]; exact ctx.anchor_order
      · rw [Finset.mem_singleton.mp hh]; exact ctx.pure_ceiling r hr
  have paired (T : Finset Good) (hT : T = B ∨ T = C) :
      ∀ i g, g ∈ T → value v i (T.erase g) ≤ value v i (X i) := by
    obtain ⟨hTc,ha⟩ := pairW T hT
    intro i g hg
    fin_cases i
    · simpa [X,value] using small_bundle_head_le_favorite v ctx.nonnegative 0 x
        (ctx.favorites 0) T hTc.le g hg
    · have hc : (T.erase g).card = 1 := by rw [Finset.card_erase_of_mem hg,hTc]
      obtain ⟨a,hno⟩ := Finset.card_eq_one.mp hc
      have hA : a ∈ T := Finset.mem_of_mem_erase (show a ∈ T.erase g by simp [hno])
      rw [hno]
      simpa [X,value] using (ha a hA).trans bFloor
    · exact (small_bundle_head_le_favorite v ctx.nonnegative 2 y
        (ctx.favorites 2) T hTc.le g hg).trans cFloor
    · exact (small_bundle_head_le_favorite v ctx.nonnegative 3 z
        (ctx.favorites 3) T hTc.le g hg).trans dFloor
  refine ⟨X,hStock,?_⟩
  intro i j g hg
  fin_cases j
  · have he : g = x := by simpa [X] using hg
    subst g
    simpa [X,value] using value_nonnegative v ctx.nonnegative i (X i)
  · exact paired B (Or.inl rfl) i g hg
  · exact paired C (Or.inr rfl) i g hg
  · fin_cases i
    · simpa [X,value] using refuse.a_cap g hg
    · exact bW g hg
    · exact cW g hg
    · exact value_erase_le v ctx.nonnegative 3 W g hg

/-- The original y-wide specialization, where the short side is C's P. -/
theorem padded_native_y_wide_D_take
    {v : Valuation} {x y z r : Good} (ctx : OrientedThreeAnchors v x y z)
    (P : Finset Good) (h : PaddedNative v (threeTails x y z) y z r P)
    (W : Finset Good) (refuse : PaddedWideRefusal v x y z r ((threeTails x y z).erase r) W P)
    (B C : Finset Good)
    (roles : (B = P ∧ C = ({z,r} : Finset Good)) ∨ (B = ({z,r} : Finset Good) ∧ C = P))
    (bW : ∀ t ∈ W, value v 1 (W.erase t) ≤ value v 1 B)
    (cW : ∀ t ∈ W, value v 2 (W.erase t) ≤ value v 2 C)
    (bFloor : v 1 y ≤ value v 1 B) (cFloor : v 2 y ≤ value v 2 C) :
    HasCompleteEFX v :=
  padded_native_wide_D_take ctx h.pad_mem W P h.pair_size refuse B C roles bW cW bFloor cFloor

end EFXFourThird
