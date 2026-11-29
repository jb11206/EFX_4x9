import EFXFourThird.CommonNativeScalar

/-! The exact B/C whole-choice decision in the small C-surplus envelope
of the pinned common-native large-surplus proof. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

def LiteralHeadCap (v : Valuation) (i : Agent) (T : Finset Good) (price : ℝ) : Prop :=
  ∀ g ∈ T, value v i (T.erase g) ≤ price

theorem Complete.permute_agents {X : Agent → Finset Good}
    (hX : Complete X) (e : Equiv.Perm Agent) : Complete (fun i => X (e i)) := by
  intro a
  obtain ⟨i,hi,hu⟩ := hX a
  refine ⟨e.symm i,by simpa using hi,?_⟩
  intro j hj
  apply e.injective
  simpa using hu (e j) hj

private theorem exchange_active_goods
    (A U Y V : Finset Good) (h : Complete (![A,U,Y,V] : Agent → Finset Good)) :
    Complete (![A,V,Y,U] : Agent → Finset Good) := by
  have he : (fun i => (![A,U,Y,V] : Agent → Finset Good) (Equiv.swap (1 : Agent) 3 i)) =
      (![A,V,Y,U] : Agent → Finset Good) := by
    funext i
    fin_cases i
    · change (![A,U,Y,V] : Agent → Finset Good) (Equiv.swap (1 : Agent) 3 0) = A
      rw [show Equiv.swap (1 : Agent) 3 0 = 0 by decide]; rfl
    · change (![A,U,Y,V] : Agent → Finset Good) (Equiv.swap (1 : Agent) 3 1) = V
      rw [show Equiv.swap (1 : Agent) 3 1 = 3 by decide]; rfl
    · change (![A,U,Y,V] : Agent → Finset Good) (Equiv.swap (1 : Agent) 3 2) = Y
      rw [show Equiv.swap (1 : Agent) 3 2 = 2 by decide]; rfl
    · change (![A,U,Y,V] : Agent → Finset Good) (Equiv.swap (1 : Agent) 3 3) = U
      rw [show Equiv.swap (1 : Agent) 3 3 = 1 by decide]; rfl
  rw [← he]
  exact Complete.permute_agents h _

private theorem exchange_cut_chooser
    (A U Y V : Finset Good) (h : Complete (![A,U,Y,V] : Agent → Finset Good)) :
    Complete (![A,Y,U,V] : Agent → Finset Good) := by
  have he : (fun i => (![A,U,Y,V] : Agent → Finset Good) (Equiv.swap (1 : Agent) 2 i)) =
      (![A,Y,U,V] : Agent → Finset Good) := by
    funext i
    fin_cases i
    · change (![A,U,Y,V] : Agent → Finset Good) (Equiv.swap (1 : Agent) 2 0) = A
      rw [show Equiv.swap (1 : Agent) 2 0 = 0 by decide]; rfl
    · change (![A,U,Y,V] : Agent → Finset Good) (Equiv.swap (1 : Agent) 2 1) = Y
      rw [show Equiv.swap (1 : Agent) 2 1 = 2 by decide]; rfl
    · change (![A,U,Y,V] : Agent → Finset Good) (Equiv.swap (1 : Agent) 2 2) = U
      rw [show Equiv.swap (1 : Agent) 2 2 = 1 by decide]; rfl
    · change (![A,U,Y,V] : Agent → Finset Good) (Equiv.swap (1 : Agent) 2 3) = V
      rw [show Equiv.swap (1 : Agent) 2 3 = 3 by decide]; rfl
  rw [← he]
  exact Complete.permute_agents h _

/-- Given both literal A and padded C guards, B chooses an affordable D
scalar side; if neither side pays y at B, B takes y+a and C chooses a side
reaching y. All price tests reference actual physical packets. -/
theorem common_native_small_c_chooser
    {v : Valuation} {x y z : Good} (ctx : OrientedThreeAnchors v x y z)
    (a : Good) (ha : a ∈ threeTails x y z)
    (U V : Finset Good)
    (hstock : Complete (![({x} : Finset Good),U,{y,a},V] : Agent → Finset Good))
    (hscalar : ScalarIsEFX v 3 U V)
    (hDfloorU : v 3 z ≤ value v 3 U) (hDfloorV : v 3 z ≤ value v 3 V)
    (hAfU : LiteralHeadCap v 0 U (v 0 x)) (hAfV : LiteralHeadCap v 0 V (v 0 x))
    (hCfU : LiteralHeadCap v 2 U (v 2 y + v 2 a))
    (hCfV : LiteralHeadCap v 2 V (v 2 y + v 2 a))
    (hCexists : v 2 y ≤ value v 2 U ∨ v 2 y ≤ value v 2 V) :
    HasCompleteEFX v := by
  let A : Finset Good := {x}
  let Y : Finset Good := {y,a}
  have ya : y ≠ a := (threeTails_avoids ha).2.1.symm
  have hYcard : Y.card = 2 := by simp [Y,Finset.card_insert_of_notMem,ya]
  have hYprice (i : Agent) : value v i Y = v i y + v i a := value_physical_pair v i ya
  have favA : Favorite v 0 x := ctx.favorites 0
  have favC : Favorite v 2 y := ctx.favorites 2
  have favD : Favorite v 3 z := ctx.favorites 3
  have buyY (i : Agent) (price : ℝ) (hy : v i y ≤ price) (ha : v i a ≤ price) :
      LiteralHeadCap v i Y price := by
    intro t ht
    have hc : (Y.erase t).card ≤ 1 := by rw [Finset.card_erase_of_mem ht,hYcard]
    have hm : (Y.erase t).card = 1 := by rw [Finset.card_erase_of_mem ht,hYcard]
    obtain ⟨k,hk⟩ := Finset.card_eq_one.mp hm
    have hkY : k ∈ Y := Finset.mem_of_mem_erase (show k ∈ Y.erase t by simp [hk])
    rcases Finset.mem_insert.mp hkY with h | h
    · simpa [hk,h,value] using hy
    · have he := Finset.mem_singleton.mp h
      simpa [hk,he,value] using ha
  have floorB (i : Agent) : v i y ≤ value v i Y := by
    rw [hYprice]
    exact le_add_of_nonneg_right (ctx.nonnegative i a)
  have checkA (W : Agent → Finset Good) (hW : W 0 = A) :
      ∀ i, LiteralHeadCap v i A (value v i (W i)) := by
    intro i a ha
    have hi := Finset.mem_singleton.mp ha
    subst a
    simpa [A,value] using value_nonnegative v ctx.nonnegative i (W i)
  have Bchooses (S T : Finset Good) (hGeom : Complete (![A,S,Y,T] : Agent → Finset Good))
      (hSC : ScalarIsEFX v 3 S T) (hDf : v 3 z ≤ value v 3 T)
      (hA1 : LiteralHeadCap v 0 S (v 0 x)) (hA2 : LiteralHeadCap v 0 T (v 0 x))
      (hC1 : LiteralHeadCap v 2 S (v 2 y + v 2 a)) (hC2 : LiteralHeadCap v 2 T (v 2 y + v 2 a))
      (hPick : value v 1 T ≤ value v 1 S) (hFloor : v 1 y ≤ value v 1 S) :
      HasCompleteEFX v := by
    let X : Agent → Finset Good := ![A,S,Y,T]
    refine ⟨X,hGeom,?_⟩
    intro i j t ht
    fin_cases j
    · exact checkA X rfl i t ht
    · fin_cases i
      · simpa [X,A,value] using hA1 t ht
      · exact value_erase_le v ctx.nonnegative 1 S t ht
      · change value v 2 (S.erase t) ≤ value v 2 Y
        rw [hYprice]; exact hC1 t ht
      · exact hSC.1 t ht
    · fin_cases i
      · simpa [X,A,value] using buyY 0 (v 0 x) (favA y) (favA a) t ht
      · exact buyY 1 (value v 1 S) hFloor ((ctx.pure_ceiling a ha).trans hFloor) t ht
      · exact value_erase_le v ctx.nonnegative 2 Y t ht
      · exact buyY 3 (value v 3 T) ((favD y).trans hDf) ((favD a).trans hDf) t ht
    · fin_cases i
      · simpa [X,A,value] using hA2 t ht
      · exact (value_erase_le v ctx.nonnegative 1 T t ht).trans hPick
      · change value v 2 (T.erase t) ≤ value v 2 Y
        rw [hYprice]; exact hC2 t ht
      · exact value_erase_le v ctx.nonnegative 3 T t ht
  have Cchooses (S T : Finset Good) (hGeom : Complete (![A,Y,S,T] : Agent → Finset Good))
      (hSC : ScalarIsEFX v 3 S T) (hDf : v 3 z ≤ value v 3 T)
      (hA1 : LiteralHeadCap v 0 S (v 0 x)) (hA2 : LiteralHeadCap v 0 T (v 0 x))
      (hPick : value v 2 T ≤ value v 2 S) (hFloor : v 2 y ≤ value v 2 S)
      (hBS : value v 1 S ≤ v 1 y) (hBT : value v 1 T ≤ v 1 y) : HasCompleteEFX v := by
    let X : Agent → Finset Good := ![A,Y,S,T]
    refine ⟨X,hGeom,?_⟩
    intro i j t ht
    fin_cases j
    · exact checkA X rfl i t ht
    · fin_cases i
      · simpa [X,A,value] using buyY 0 (v 0 x) (favA y) (favA a) t ht
      · exact value_erase_le v ctx.nonnegative 1 Y t ht
      · exact buyY 2 (value v 2 S) hFloor ((favC a).trans hFloor) t ht
      · exact buyY 3 (value v 3 T) ((favD y).trans hDf) ((favD a).trans hDf) t ht
    · fin_cases i
      · simpa [X,A,value] using hA1 t ht
      · exact (value_erase_le v ctx.nonnegative 1 S t ht).trans (hBS.trans (floorB 1))
      · exact value_erase_le v ctx.nonnegative 2 S t ht
      · exact hSC.1 t ht
    · fin_cases i
      · simpa [X,A,value] using hA2 t ht
      · exact (value_erase_le v ctx.nonnegative 1 T t ht).trans (hBT.trans (floorB 1))
      · exact (value_erase_le v ctx.nonnegative 2 T t ht).trans hPick
      · exact value_erase_le v ctx.nonnegative 3 T t ht
  by_cases hB : v 1 y ≤ value v 1 U ∨ v 1 y ≤ value v 1 V
  · rcases le_total (value v 1 V) (value v 1 U) with hu | hv
    · have hg : v 1 y ≤ value v 1 U := by
        rcases hB with h | h
        · exact h
        · exact h.trans hu
      exact Bchooses U V hstock hscalar hDfloorV hAfU hAfV hCfU hCfV hu hg
    · have hg : v 1 y ≤ value v 1 V := by
        rcases hB with h | h
        · exact h.trans hv
        · exact h
      exact Bchooses V U (exchange_active_goods A U Y V hstock) hscalar.symm hDfloorU
        hAfV hAfU hCfV hCfU hv hg
  have noBU : value v 1 U ≤ v 1 y := le_of_not_ge (fun h => hB (Or.inl h))
  have noBV : value v 1 V ≤ v 1 y := le_of_not_ge (fun h => hB (Or.inr h))
  rcases le_total (value v 2 V) (value v 2 U) with hu | hv
  · have hg : v 2 y ≤ value v 2 U := by
      rcases hCexists with h | h
      · exact h
      · exact h.trans hu
    exact Cchooses U V (exchange_cut_chooser A U Y V hstock) hscalar hDfloorV
      hAfU hAfV hu hg noBU noBV
  · have hg : v 2 y ≤ value v 2 V := by
      rcases hCexists with h | h
      · exact h.trans hv
      · exact h
    exact Cchooses V U (exchange_cut_chooser A V Y U (exchange_active_goods A U Y V hstock))
      hscalar.symm hDfloorU hAfV hAfU hv hg noBV noBU

end EFXFourThird
