import Pro22TwoClans.HardRootMarked

/-!
# Direct T-to-bare-J hard-root closure in the actual two-clan graph

The native identities are derived from the old exposed active-core
budgets.  The D-native case yields two disjoint actual paid pure pairs;
the F-native case invokes the literal eight-good strict-improvement
terminal, with all three physical heads paid by that same graph.

                                         
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

theorem no_hard_D_root_C_bare_direct
    (v : Valuation) (hn : Nonnegative v) (native : Agent → Good)
    (a b : Good) (hab : a ≠ b)
    (hchoice : ∀ i, native i = a ∨ native i = b)
    (hcardA : ((Finset.univ : Finset Agent).filter (fun i => native i = a)).card = 2)
    (hcardB : ((Finset.univ : Finset Agent).filter (fun i => native i = b)).card = 2)
    (hstrict : ∀ i g, g ≠ native i → v i g < v i (native i))
    (hinter : ∀ U ∈ paidSupport v native (pureGoods a b),
      ∀ V ∈ paidSupport v native (pureGoods a b), ∃ g, g ∈ U ∧ g ∈ V)
    (C D F G x y t p q : Good)
    (hcore : ∀ i, native i ∈ ({C,D,F,G} : Finset Good))
    (z : Agent → ℝ) (hz : ∀ i, 0 ≤ z i)
    (priority : Equiv.Perm Agent) (X : Agent → Finset Good)
    (h : DoubleSingleConfig (coreShift v {C,D,F,G} z) priority C D F G x y t p q X)
    (hD : value (coreShift v {C,D,F,G} z) 0 (X 0) <
      coreShift v {C,D,F,G} z 0 D + coreShift v {C,D,F,G} z 0 q)
    (hC : value (coreShift v {C,D,F,G} z) 3 (X 3) <
      coreShift v {C,D,F,G} z 3 C + coreShift v {C,D,F,G} z 3 q)
    (hT : StrictWholeEnvy (coreShift v {C,D,F,G} z) X 1 3) : False := by
  classical
  let B : Finset Good := {C,D,F,G}
  let w := coreShift v B z
  have hqB : q ∉ B := h.inventory.low 4
  have hpB : p ∉ B := h.inventory.low 3
  have hbudget := opposite_old_active_budgets v hn z C D F G x y t p X h.shape
    h.maximum.state.cores h.maximum.efx (h.inventory.low 0) (h.inventory.low 2) hpB
  have hTraw : value v 1 (X 1) < v 1 G := by
    change value w 1 (X 1) < value w 1 (X 3) at hT
    rw [coreShift_value v B z 1 (X 1) (h.maximum.state.cores 1),
      coreShift_value v B z 1 (X 3) (h.maximum.state.cores 3)] at hT
    have hh : value v 1 (X 1) < value v 1 (X 3) := by linarith
    simpa [h.shape,value] using hh
  obtain ⟨k,hk,hkG,hS,hI,hTnative,hJ,hFp⟩ := marked_direct_native_geometry v native a b
    hchoice hcardA hcardB hstrict C D F G x y t p X h.shape hcore hbudget hTraw
  have hL := pureGoods_eq_of_two_actual_natives a b k G
    (by simpa [hS] using hchoice 0) (by simpa [hJ] using hchoice 3) hkG
  have hinter' : ∀ U ∈ paidSupport v native (pureGoods k G),
      ∀ V ∈ paidSupport v native (pureGoods k G), ∃ g, g ∈ U ∧ g ∈ V := by
    simpa [hL] using hinter
  have hCpaid : v 0 C + v 0 q ≤ value v 0 (X 0) := by
    have hh := h.C_paid_on_S_cone 0 Relation.ReflTransGen.refl
    rw [coreShift_value v B z 0 (X 0) (h.maximum.state.cores 0)] at hh
    simp [coreShift,B,hqB] at hh
    linarith
  have hDraw : value v 0 (X 0) < v 0 D + v 0 q := by
    rw [coreShift_value v B z 0 (X 0) (h.maximum.state.cores 0)] at hD
    simp [coreShift,B,hqB] at hD
    linarith
  have hCDprice : v 0 C < v 0 D := by linarith
  have hCq : C ≠ q := h.inventory.base_ne_low 0 4
  have hJquote : v 3 G < value v 3 ({C,q} : Finset Good) := by
    rw [coreShift_value v B z 3 (X 3) (h.maximum.state.cores 3)] at hC
    simp [coreShift,B,hqB,h.shape,value] at hC
    rw [value_physical_pair v 3 hCq]
    linarith
  have hCk : C ≠ k := by
    intro he
    have hne : D ≠ native 0 := by simpa [hS,← he] using h.inventory.core_ne 1 0 (by decide)
    have hh := hstrict 0 D hne
    rw [hS,← he] at hh
    linarith
  have purePair (c l : Good) (hck : c ≠ k) (hcG : c ≠ G) (hl : l ∉ B) :
      ({c,l} : Finset Good) ⊆ pureGoods k G := by
    intro g hg
    simp only [Finset.mem_insert,Finset.mem_singleton] at hg
    rcases hg with he|he
    · subst g
      exact mem_pureGoods.mpr ⟨hck,hcG⟩
    · subst g
      exact outside_cores_mem_pure B k G l
        (by rcases hk with rfl | rfl | rfl <;> simp [B]) (by simp [B]) hl
  have hWpure : ({C,q} : Finset Good) ⊆ pureGoods k G :=
    purePair C q hCk (h.inventory.core_ne 0 3 (by decide)) hqB
  have hW : ({C,q} : Finset Good) ∈ paidSupport v native (pureGoods k G) :=
    mem_paidSupport.mpr ⟨3,hWpure,by simp [hCq],by simpa [hJ] using hJquote.le⟩
  rcases hk with hk | hk | hk
  · exact hCk hk.symm
  · have hFpPure : ({F,p} : Finset Good) ⊆ pureGoods D G := by
      rw [← hk]
      apply purePair F p _ (h.inventory.core_ne 2 3 (by decide)) hpB
      rw [hk]
      exact h.inventory.core_ne 2 1 (by decide)
    have hPaidFp : ({F,p} : Finset Good) ∈ paidSupport v native (pureGoods D G) :=
      mem_paidSupport.mpr ⟨2,hFpPure,by simp [(show F≠p from h.inventory.base_ne_low 2 3)],
        by simpa [hI] using hFp⟩
    have hd : Disjoint ({C,q} : Finset Good) ({F,p} : Finset Good) := by
      apply Finset.disjoint_left.mpr
      intro g gg hh
      simp only [Finset.mem_insert,Finset.mem_singleton] at gg hh
      rcases gg with eC|eq
      · subst g
        exact hh.elim (h.inventory.core_ne 0 2 (by decide)) (h.inventory.base_ne_low 0 3)
      · subst g
        exact hh.elim (h.inventory.base_ne_low 2 4).symm (h.inventory.low_ne 3 4 (by decide)).symm
    have hp' : ({F,p}:Finset Good)∈paidSupport v native (pureGoods k G) := by
      rwa [hk]
    obtain ⟨g,hg,hg'⟩ := hinter' {C,q} hW {F,p} hp'
    exact Finset.disjoint_left.mp hd hg hg'
  · let Y : Agent → Finset Good := ![{D,x,y},{G},{F,p},{C,q}]
    have hAlow : ∀ g ∈ ({x,y} : Finset Good), g ∉ B := by
      intro g hg
      simp only [Finset.mem_insert,Finset.mem_singleton] at hg
      rcases hg with rfl | rfl
      · exact h.inventory.low 0
      · exact h.inventory.low 1
    have hY : PartialCoreState B Y := dominant_hard_root_terminal_stock C D F G t p q {x,y}
      X Y h.shape rfl h.maximum.state hAlow hpB h.free
    have hNative : native = (![F,G,F,G] : Agent → Good) := by
      funext i
      fin_cases i
      · exact hS.trans hk
      · exact hTnative
      · exact hI.trans hk
      · exact hJ
    have hFavorites : ∀ i, Favorite v i ((![F,G,F,G] : Agent → Good) i) := by
      intro i g
      rw [← hNative]
      by_cases hg : g = native i
      · simp [hg]
      · exact (hstrict i g hg).le
    have hInter : ∀ U ∈ paidSupport v (![F,G,F,G] : Agent → Good) (pureGoods F G),
        ∀ V ∈ paidSupport v (![F,G,F,G] : Agent → Good) (pureGoods F G),
        ∃ g, g ∈ U ∧ g ∈ V := by simpa only [hNative,hk] using hinter'
    have hQpure : insert D ({x,y} : Finset Good) ⊆ pureGoods F G := by
      intro g hg
      rcases Finset.mem_insert.mp hg with he | he
      · subst g
        exact mem_pureGoods.mpr ⟨h.inventory.core_ne 1 2 (by decide),h.inventory.core_ne 1 3 (by decide)⟩
      · exact outside_cores_mem_pure B F G g (by simp [B]) (by simp [B]) (hAlow g he)
    exact no_dominant_hard_root_native_F v hn B z hz C D F G t p q {x,y}
      (by simp [(show x≠y from h.inventory.low_ne 0 1 (by decide))])
      (by simp [(show C≠x from h.inventory.base_ne_low 0 0),(show C≠y from h.inventory.base_ne_low 0 1)])
      (by simp [(show D≠x from h.inventory.base_ne_low 1 0),(show D≠y from h.inventory.base_ne_low 1 1)]) hCq X Y h.shape rfl hY
      (fun i => value w i (X i)) h.bounded hFavorites hInter (by simpa only [hk] using hWpure) hQpure
      (hbudget 0 F (by simp)) hCpaid hDraw hTraw hJquote

end Pro22TwoClans
