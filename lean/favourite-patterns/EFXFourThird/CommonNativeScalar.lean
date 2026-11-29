import EFXFourThird.CommonNativeCaps

/-! Two literal D-native scalar shapes for the pinned common-native
large-surplus proof. These are preserved cuts, not a completion theorem. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

/-- The D-cheapest physical pad gives the balanced z+(R-k) | P+k cut
when the native surplus covers each atom but not the greatest pair. -/
theorem common_native_balanced_scalar
    {v : Valuation} (hn : Nonnegative v) (i : Agent) (z : Good)
    (hz : Favorite v i z) (P R : Finset Good) (hP : P.card = 2) (hR : R.card = 3)
    (hPR : Disjoint P R) (hzP : z ∉ P) (hzR : z ∉ R)
    (hpaid : v i z ≤ value v i P)
    (hmargin : ∀ a ∈ R, v i z + v i a ≤ value v i P)
    (hupper : ∃ K : Finset Good, K ⊆ R ∧ K.card = 2 ∧
      value v i P ≤ v i z + value v i K) :
    ∃ k ∈ R, ScalarStock (insert z (P ∪ R)) (insert z (R.erase k)) (insert k P) ∧
      (insert z (R.erase k)).card = 3 ∧ (insert k P).card = 3 ∧
      v i z ≤ value v i (insert z (R.erase k)) ∧ v i z ≤ value v i (insert k P) ∧
      ScalarIsEFX v i (insert z (R.erase k)) (insert k P) := by
  classical
  obtain ⟨k,hk,hmin⟩ := Finset.exists_min_image R (v i) (Finset.card_pos.mp (by omega))
  let U := R.erase k
  let X := insert z U
  let Y := insert k P
  have hU : U.card = 2 := by rw [Finset.card_erase_of_mem hk,hR]
  have hzU : z ∉ U := fun h => hzR (Finset.mem_of_mem_erase h)
  have hkP : k ∉ P := Finset.disjoint_left.mp hPR.symm hk
  have hX : X.card = 3 := by rw [Finset.card_insert_of_notMem hzU,hU]
  have hY : Y.card = 3 := by rw [Finset.card_insert_of_notMem hkP,hP]
  have xsub : X ⊆ insert z (P ∪ R) := Finset.insert_subset_iff.mpr
    ⟨Finset.mem_insert_self _ _,fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_of_mem_erase h))⟩
  have ysub : Y ⊆ insert z (P ∪ R) := Finset.insert_subset_iff.mpr
    ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _ hk),
     fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_left _ h)⟩
  have hdis : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    rcases Finset.mem_insert.mp ha with he | hu
    · subst a
      rcases Finset.mem_insert.mp hb with h | h
      · exact hzR (h.symm ▸ hk)
      · exact hzP h
    · rcases Finset.mem_insert.mp hb with h | h
      · exact (Finset.mem_erase.mp hu).1 h
      · exact Finset.disjoint_left.mp hPR h (Finset.mem_of_mem_erase hu)
  have hs : (insert z (P ∪ R)).card = 6 := by
    rw [Finset.card_insert_of_notMem (by simp [hzP,hzR]),
      Finset.card_union_of_disjoint hPR,hP,hR]
  have hStock := ScalarStock.of_card xsub ysub hdis (by rw [hX,hY,hs])
  have xprice : value v i X = v i z + value v i U := value_insert v i z U hzU
  have yprice : value v i Y = v i k + value v i P := value_insert v i k P hkP
  obtain ⟨K,hK,hKc,hKprice⟩ := hupper
  have hBuy : value v i P ≤ value v i X := by
    rw [xprice]
    have hb := erase_min_majorizes_two hn i R hR k hk hmin K hK hKc.le
    change value v i K ≤ value v i U at hb
    linarith
  have hkU : v i k ≤ value v i U := by
    obtain ⟨b,hb⟩ := Finset.card_pos.mp (by rw [hU]; decide)
    exact (hmin b (Finset.mem_of_mem_erase hb)).trans (atom_le_whole_of_member hn i U hb)
  have nativeU : value v i U ≤ value v i P := by
    apply (two_atom_budgets i U hU (v i z) (value v i P - v i z)
      (fun a _ => hz a) (fun a ha => by linarith [hmargin a (Finset.mem_of_mem_erase ha)])).trans
    linarith
  have pToY : value v i P ≤ value v i Y := by
    rw [yprice]
    exact le_add_of_nonneg_left (hn i k)
  refine ⟨k,hk,hStock,hX,hY,?_,hpaid.trans pToY,?_,?_⟩
  · rw [xprice]; exact le_add_of_nonneg_right (value_nonnegative v hn i U)
  · apply literal_insert_pair_heads i U z (value v i Y) hU hzU (nativeU.trans pToY)
    intro a ha
    exact (hmargin a (Finset.mem_of_mem_erase ha)).trans pToY
  · apply literal_insert_pair_heads i P k (value v i X) hP hkP hBuy
    intro a _
    rw [xprice]
    linarith [hz a]

/-- When D's native pair already pays z plus every actual residual pair,
the wide P | z+R shape is literal scalar, also for the deletion of z. -/
theorem common_native_wide_scalar
    {v : Valuation} (hn : Nonnegative v) (i : Agent) (z : Good)
    (hz : Favorite v i z) (P R : Finset Good) (hP : P.card = 2)
    (hzR : z ∉ R) (hR : R.card = 3)
    (hpaid : v i z ≤ value v i P)
    (hmargin : ∀ K : Finset Good, K ⊆ R → K.card = 2 →
      v i z + value v i K ≤ value v i P) :
    v i z ≤ value v i P ∧ v i z ≤ value v i (insert z R) ∧
      ScalarIsEFX v i P (insert z R) := by
  have hVal := value_insert v i z R hzR
  have hZ : v i z ≤ value v i (insert z R) := by
    rw [hVal]
    exact le_add_of_nonneg_right (value_nonnegative v hn i R)
  refine ⟨hpaid,hZ,?_,?_⟩
  · intro a ha
    exact (small_bundle_head_le_favorite v hn i z hz P hP.le a ha).trans hZ
  · intro a ha
    by_cases he : a = z
    · subst a
      rw [Finset.erase_insert hzR]
      obtain ⟨r,hr⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
      have hR2 : (R.erase r).card = 2 := by rw [Finset.card_erase_of_mem hr,hR]
      linarith [value_erase v i r R hr, hmargin (R.erase r) (Finset.erase_subset _ _) hR2,hz r]
    · have hmem := (Finset.mem_insert.mp ha).resolve_left he
      have hR2 : (R.erase a).card = 2 := by rw [Finset.card_erase_of_mem hmem,hR]
      rw [Finset.erase_insert_of_ne (Ne.symm he),value_insert]
      · exact hmargin _ (Finset.erase_subset _ _) hR2
      · exact fun h => hzR (Finset.mem_of_mem_erase h)

end EFXFourThird
