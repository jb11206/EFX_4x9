import EFXFourThird.PaddedNativePWideMixed

/-! The remaining P-wide dispatch, then the complete padded-native exit. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

set_option maxHeartbeats 1800000 in
theorem padded_native_p_wide_complete
    {v : Valuation} {x y z r a b c : Good} (ctx : OrientedThreeAnchors v x y z)
    (P : Finset Good) (h : PaddedNative v (threeTails x y z) y z r P)
    (ord : PaddedOrderedTails v ((threeTails x y z).erase r) P a b c)
    (refuse : PaddedWideRefusal v x y z r ((threeTails x y z).erase r)
      (insert c (insert b P)) ({y,a} : Finset Good)) : HasCompleteEFX v := by
  let W := insert c (insert b P)
  let Y : Finset Good := {y,a}
  let M := insert c (insert b ({y} : Finset Good))
  let N := (threeTails x y z).erase r
  let K : Finset Good := {z,r}
  have ho (t : Good) (ht : t ∈ ({a,b,c} : Finset Good)) : t ∈ N ∧ t ∉ P := by
    rw [ord.physical] at ht
    exact Finset.mem_sdiff.mp ht
  obtain ⟨aN,aP⟩ := ho a (by simp)
  obtain ⟨bN,bP⟩ := ho b (by simp)
  obtain ⟨cN,cP⟩ := ho c (by simp)
  have hya := (threeTails_avoids (Finset.mem_of_mem_erase aN)).2.1.symm
  have hyb := (threeTails_avoids (Finset.mem_of_mem_erase bN)).2.1.symm
  have hyc := (threeTails_avoids (Finset.mem_of_mem_erase cN)).2.1.symm
  have hYsize : Y.card = 2 := by simp [Y,Finset.card_insert_of_notMem,hya]
  have hzr : z ≠ r := (threeTails_avoids h.pad_mem).2.2.symm
  have yB : value v 1 Y = v 1 y + v 1 a := value_physical_pair v 1 hya
  have mB : value v 1 M = v 1 y + v 1 b + v 1 c := by
    rw [value_insert v 1 c _ (by simp [ord.bc.symm,hyc.symm]),
      value_insert v 1 b _ (by simp [hyb.symm])]
    simp only [value,Finset.sum_singleton]
    ring
  by_cases first : ∀ g ∈ insert a P, value v 1 ((insert a P).erase g) ≤ value v 1 M
  · exact padded_native_p_wide_first_balanced ctx P h ord M (insert a P) rfl rfl first
  have tariff := padded_native_p_wide_first_B_tariff h.pair_size aP first
  have price : v 1 y + v 1 b + v 1 c < value v 1 P ∨ v 1 b + v 1 c < v 1 a := by
    rcases tariff with raw | ⟨p,hp,fee⟩
    · exact Or.inl (by rwa [mB] at raw)
    · right
      linarith [ctx.pure_ceiling p (Finset.mem_of_mem_erase (h.pair_sub hp))]
  have choice (f e : Good) (ef : e ≠ f) (fa : f ≠ a) (ae : a ≠ e)
      (choose : ({f,a,e} : Finset Good) = ({a,b,c} : Finset Good))
      (hw : W = insert e (insert f P))
      (ordB : v 1 e ≤ v 1 f) (ordC : v 2 e ≤ v 2 a)
      (eqSum : v 1 b + v 1 c = v 1 e + v 1 f) : HasCompleteEFX v := by
    have hf : f ∈ ({a,b,c} : Finset Good) := by rw [← choose]; simp
    have he : e ∈ ({a,b,c} : Finset Good) := by rw [← choose]; simp
    obtain ⟨fN,fP⟩ := ho f hf
    obtain ⟨eN,eP⟩ := ho e he
    have ceiling : ∀ p ∈ P, v 1 p ≤ v 1 y :=
      fun p hp => ctx.pure_ceiling p (Finset.mem_of_mem_erase (h.pair_sub hp))
    by_cases bWide : ∀ g ∈ W, value v 1 (W.erase g) ≤ value v 1 Y
    · by_cases cWide : ∀ g ∈ W, value v 2 (W.erase g) ≤ value v 2 K
      · have kFloor : v 2 y ≤ value v 2 K := by
          have heW : e ∈ W := by rw [hw]; simp
          have heNot : e ∉ insert f P := by simp [ef,eP]
          have hCrop : W.erase e = insert f P := by rw [hw,Finset.erase_insert heNot]
          have cPrice := cWide e heW
          rw [hCrop] at cPrice
          exact h.c_paid.trans ((value_subset_monotone ctx.nonnegative 2
            (Finset.subset_insert _ _)).trans cPrice)
        exact padded_native_wide_D_take ctx h.pad_mem W Y hYsize refuse Y K
          (Or.inl ⟨rfl,rfl⟩) bWide cWide (by linarith [ctx.nonnegative 1 a]) kFloor
      push Not at cWide
      have badC : ∃ g ∈ W, v 2 z + v 2 r < value v 2 (W.erase g) := by
        rw [show K = ({z,r} : Finset Good) by rfl,value_physical_pair v 2 hzr] at cWide
        exact cWide
      by_cases raw : v 1 y + v 1 b + v 1 c < value v 1 P
      · obtain ⟨g,hg,hp⟩ := badC
        have cK := hp.le.trans (refuse.cut.scalar.1 g hg)
        exact padded_native_p_wide_raw_complete ctx P h aN eN fP eP ef
          ordB ordC (by linarith) W hw Y rfl refuse cK
      have noRaw : value v 1 P ≤ v 1 y + v 1 b + v 1 c := le_of_not_gt raw
      have mixed : v 1 b + v 1 c < v 1 a := price.resolve_left raw
      exact padded_native_p_wide_mixed_mount_complete ctx P h ord W Y rfl rfl refuse
        noRaw mixed bWide badC
    push Not at bWide
    rw [yB] at bWide
    have priced : v 1 y + v 1 e + v 1 f < value v 1 P ∨ v 1 e + v 1 f < v 1 a := by
      rcases price with raw | mixed
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    obtain ⟨bA,bE,_⟩ := padded_native_p_wide_B_low_short_price ctx.nonnegative
      h.pair_size fP eP ef ordB ceiling priced W hw bWide
    exact padded_native_p_wide_opposite_balanced ctx P h fa ef.symm ae
      (choose.trans ord.physical) W hw refuse.cut bA.le bE
  rcases le_total (v 1 c) (v 1 b) with hB | hB
  · refine choice b c ord.bc.symm ord.ab.symm ord.ac ?_ rfl hB (ord.price_bc.trans ord.price_ab) ?_
    · ext g; simp; tauto
    · linarith
  · refine choice c b ord.bc ord.ac.symm ord.ab ?_ ?_ hB ord.price_ab rfl
    · ext g; simp; tauto
    · ext g; simp [W]; tauto

/-- The pinned exact padded-native theorem, including weak ties and
physical zero deletions, under the general (G) pad conditions. -/
theorem padded_native_complete
    {v : Valuation} {x y z r : Good} (ctx : OrientedThreeAnchors v x y z)
    (P : Finset Good) (h : PaddedNative v (threeTails x y z) y z r P) :
    HasCompleteEFX v := by
  apply padded_native_reduce_to_two_wide_refusals ctx P h
  · intro a b c ord refuse
    have hy (t : Good) (ht : t ∈ ({a,b,c} : Finset Good)) : t ≠ y := by
      rw [ord.physical] at ht
      exact (threeTails_avoids (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp ht).1)).2.1
    have ay := hy a (by simp)
    have byy := hy b (by simp)
    have cy := hy c (by simp)
    have wc : (insert c (insert b ({y,a} : Finset Good))).card = 4 := by
      simp [Finset.card_insert_of_notMem,ord.bc.symm,ord.ac.symm,ord.ab.symm,ay.symm,byy,cy]
    exact padded_native_y_wide_complete ctx P h _ wc (by simp) refuse
  · intro a b c ord refuse
    exact padded_native_p_wide_complete ctx P h ord refuse

end EFXFourThird
