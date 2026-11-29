import EFXFourThird.PaddedNativeReverseMount

/-! The full raw-P tariff and two common actual-budget helpers of the P-wide proof. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem padded_native_raw_B_head_price
    {v : Valuation} {y f e : Good} {P : Finset Good}
    (hn : Nonnegative v) (hP : P.card = 2) (hf : f ∉ P) (he : e ∉ P) (hef : e ≠ f)
    (order : v 1 e ≤ v 1 f) (ceiling : ∀ p ∈ P, v 1 p ≤ v 1 y)
    (tariff : v 1 y + v 1 e + v 1 f < value v 1 P)
    (W : Finset Good) (hw : W = insert e (insert f P)) :
    v 1 y + v 1 e ≤ value v 1 (insert f P) ∧
    ∀ g ∈ W, value v 1 (W.erase g) ≤ value v 1 (insert f P) := by
  have hF := value_insert v 1 f P hf
  have hE := value_insert v 1 e P he
  refine ⟨by linarith [hn 1 f],?_⟩
  intro g hg
  rcases padded_native_p_wide_actual_head_shapes (v := v) 1 hP hf he hef W hw g hg with hh | hh | ⟨p,hp,hh⟩
  · rw [hh]
  · rw [hh]; linarith
  · rw [hh]; linarith [ceiling p hp,hn 1 f]

theorem padded_native_p_wide_raw_complete
    {v : Valuation} {x y z r a f e : Good} (ctx : OrientedThreeAnchors v x y z)
    (P : Finset Good) (h : PaddedNative v (threeTails x y z) y z r P)
    (aPure : a ∈ (threeTails x y z).erase r)
    (ePure : e ∈ (threeTails x y z).erase r)
    (hf : f ∉ P) (he : e ∉ P) (hef : e ≠ f)
    (order : v 1 e ≤ v 1 f) (cOrder : v 2 e ≤ v 2 a)
    (tariff : v 1 y + v 1 e + v 1 f < value v 1 P)
    (W : Finset Good) (hw : W = insert e (insert f P))
    (Y : Finset Good) (hy : Y = ({y,a} : Finset Good))
    (refuse : PaddedWideRefusal v x y z r ((threeTails x y z).erase r) W Y)
    (cK : v 2 z + v 2 r ≤ value v 2 Y) : HasCompleteEFX v := by
  let K : Finset Good := {z,r}
  have hye := (threeTails_avoids (Finset.mem_of_mem_erase ePure)).2.1.symm
  have hya := (threeTails_avoids (Finset.mem_of_mem_erase aPure)).2.1.symm
  have hr := h.pad_mem
  have hzr := (threeTails_avoids hr).2.2.symm
  have hYsize : Y.card = 2 := by rw [hy]; simp [Finset.card_insert_of_notMem,hya]
  have hWsize : W.card = 4 := by
    rw [hw,Finset.card_insert_of_notMem (by simp [hef,he]),Finset.card_insert_of_notMem hf,h.pair_size]
  have eW : e ∈ W := by rw [hw]; simp
  have crop : W.erase e = insert f P := by
    rw [hw,Finset.erase_insert (by simp [hef,he])]
  have ceiling : ∀ p ∈ P, v 1 p ≤ v 1 y :=
    fun p hp => ctx.pure_ceiling p (Finset.mem_of_mem_erase (h.pair_sub hp))
  obtain ⟨fee,Bhead⟩ := padded_native_raw_B_head_price ctx.nonnegative h.pair_size hf he hef
    order ceiling tariff W hw
  have bFloor : v 1 y ≤ value v 1 (W.erase e) := by rw [crop]; linarith [ctx.nonnegative 1 e]
  have wide : PaddedActiveTwoHeads v x z r W := by
    apply padded_native_active_two_heads ctx P h W refuse.cut.stock.left_subset
    intro ym
    have no : y ∉ Y := Finset.disjoint_left.mp refuse.cut.stock.disjoint ym
    exact False.elim (no (by simp [hy]))
  have ed : v 3 e ≤ v 3 r := by
    obtain ⟨en,eL⟩ := Finset.mem_erase.mp ePure
    exact h.d_atom_head e (Finset.mem_sdiff.mpr ⟨eL,fun h => (Finset.mem_insert.mp h).elim en he⟩)
  by_cases ha : v 0 x < v 0 z + v 0 r
  · exact padded_native_A_native_pair_spend ctx hr W Y refuse hWsize hYsize wide ha
  push Not at ha
  by_cases ht : v 0 x < v 0 z + v 0 e
  · exact padded_native_A_new_native_pair_spend ctx hr W Y refuse hWsize hYsize wide eW ePure ed ht
  push Not at ht
  by_cases bk : value v 1 (W.erase e) < value v 1 K
  · exact padded_native_wide_D_take ctx hr W Y hYsize refuse K Y (Or.inr ⟨rfl,rfl⟩)
      (fun g hg => (Bhead g hg).trans (by simpa [crop] using bk.le)) refuse.cut.scalar.1
      (bFloor.trans bk.le) refuse.cut.floorRight
  push Not at bk
  have bk' : v 1 z + v 1 r ≤ value v 1 (W.erase e) := by
    rwa [value_physical_pair v 1 hzr] at bk
  have cf : v 2 y + v 2 e ≤ value v 2 Y := by
    rw [hy,value_physical_pair v 2 hya]
    linarith
  exact padded_native_mount_finish ctx hr refuse.cut hWsize hYsize wide eW ePure
    ha ht bk' cK (by rwa [crop]) cf

end EFXFourThird
