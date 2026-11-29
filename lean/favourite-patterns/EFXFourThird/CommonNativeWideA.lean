import EFXFourThird.CommonNativeBalanced

/-! The A-head spend and the no-veto wide scalar exits of the small-C
common-native envelope. Literal heads are priced before any physical move. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem complete_of_floors_and_one_wide
    {v : Valuation} (hn : Nonnegative v) (p : Agent → Good)
    (hp : ∀ i, Favorite v i (p i)) (X : Agent → Finset Good)
    (hStock : Complete X) (hFloor : ∀ i, v i (p i) ≤ value v i (X i)) (s : Agent)
    (hSmall : ∀ j, j ≠ s → (X j).card ≤ 2)
    (hHead : ∀ i, i ≠ s → LiteralHeadCap v i (X s) (value v i (X i))) :
    HasCompleteEFX v := by
  refine ⟨X,hStock,?_⟩
  intro i j g hg
  by_cases hj : j = s
  · subst j
    by_cases hi : i = s
    · subst i
      exact value_erase_le v hn s (X s) g hg
    · exact hHead i hi g hg
  · exact (small_bundle_head_le_favorite v hn i (p i) (hp i) _ (hSmall j hj) g hg).trans (hFloor i)

private theorem stock_spend_head (x t : Good) (Z : Finset Good)
    (ht : t ∈ Z) (hx : x ∉ Z) :
    ScalarStock (insert x Z) (Z.erase t) ({x,t} : Finset Good) := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro g hg hgt
    rcases Finset.mem_insert.mp hgt with hh | hh
    · exact hx (hh ▸ Finset.mem_of_mem_erase hg)
    · exact (Finset.mem_erase.mp hg).1 (Finset.mem_singleton.mp hh)
  · ext g
    by_cases he : g = t
    · simp [he,ht]
    · simp [he]

/-- If A really owes a head of the wide side Z=z+R, A takes that physical
head and B gets x with the deleted atom; the C pad and D pair stay put. -/
theorem common_native_small_c_A_spend
    {v : Valuation} {x y z : Good} (ctx : OrientedThreeAnchors v x y z)
    {L P : Finset Good} (hBudget : CommonNativeCaps v x y z L P)
    (a : Good) (ha : a ∈ threeTails x y z)
    (R : Finset Good) (hR : R ⊆ L \ P) (hRc : R.card = 3)
    (hxZ : x ∉ insert z R) (hzR : z ∉ R)
    (hPc : P.card = 2) (hPf : v 3 z ≤ value v 3 P)
    (hStock : Complete (![({x} : Finset Good),insert z R,{y,a},P] : Agent → Finset Good))
    (Cpaid : (∀ T : Finset Good, T ⊆ L → T.card = 2 → value v 2 T ≤ v 2 y + v 2 a) ∧
      (∀ b ∈ L \ P, v 2 z + v 2 b ≤ v 2 y + v 2 a))
    (t : Good) (ht : t ∈ insert z R)
    (hSpend : v 0 x < value v 0 ((insert z R).erase t)) :
    HasCompleteEFX v := by
  classical
  let Z := insert z R
  let U := Z.erase t
  let B : Finset Good := {x,t}
  let C : Finset Good := {y,a}
  let X : Agent → Finset Good := ![U,B,C,P]
  have xt : x ≠ t := fun he => hxZ (he.symm ▸ ht)
  have ya : y ≠ a := (threeTails_avoids ha).2.1.symm
  have stock0 : ScalarStock (insert x Z) ({x} : Finset Good) Z := ⟨Finset.disjoint_singleton_left.mpr hxZ,by simp⟩
  have hGeom : Complete X :=
    complete_recut_first_two hStock stock0 (stock_spend_head x t Z ht hxZ)
  have hBc : B.card = 2 := by simp [B,Finset.card_insert_of_notMem,xt]
  have hCc : C.card = 2 := by simp [C,Finset.card_insert_of_notMem,ya]
  have hUc : U.card = 3 := by
    rw [Finset.card_erase_of_mem ht,Finset.card_insert_of_notMem hzR,hRc]
  have floorB : v 1 x ≤ value v 1 B := by
    rw [value_physical_pair v 1 xt]
    exact le_add_of_nonneg_right (ctx.nonnegative 1 t)
  have cprice : value v 2 C = v 2 y + v 2 a := value_physical_pair v 2 ya
  have curve (i : Agent) (hi : i ≠ 0) (K : Finset Good) (hK : K ⊆ Z) (hKc : K.card = 2) :
      value v i K ≤ value v i (X i) := by
    have casesPure : (K ⊆ R) ∨ ∃ s ∈ R, K = {z,s} := by
      by_cases hkn : z ∈ K
      · right
        have hc : (K.erase z).card = 1 := by rw [Finset.card_erase_of_mem hkn,hKc]
        obtain ⟨s,hs⟩ := Finset.card_eq_one.mp hc
        have hsm : s ∈ K.erase z := by simp [hs]
        have ⟨hnz,hsk⟩ := Finset.mem_erase.mp hsm
        refine ⟨s,(Finset.mem_insert.mp (hK hsk)).resolve_left hnz,?_⟩
        rw [← hs,Finset.insert_erase hkn]
      · left
        intro s hs
        exact (Finset.mem_insert.mp (hK hs)).resolve_left (fun he => hkn (he ▸ hs))
    rcases casesPure with hPure | ⟨s,hs,hEq⟩
    · have hL : K ⊆ L := fun _ hg => (Finset.mem_sdiff.mp (hR (hPure hg))).1
      fin_cases i
      · exact False.elim (hi rfl)
      · exact (hBudget.shared_pure 1 (Or.inr rfl) K hL hKc).trans floorB
      · change value v 2 K ≤ value v 2 C
        rw [cprice]; exact Cpaid.1 K hL hKc
      · exact hBudget.d_pure_pair K hL hKc
    · have hdiff : z ≠ s := fun he => hzR (he.symm ▸ hs)
      rw [hEq,value_physical_pair v i hdiff]
      fin_cases i
      · exact False.elim (hi rfl)
      · exact (hBudget.shared_z_tail 1 (Or.inr rfl) s (hR hs)).le.trans floorB
      · change v 2 z + v 2 s ≤ value v 2 C
        rw [cprice]; exact Cpaid.2 s (hR hs)
      · exact (hBudget.d_z_tail s (hR hs)).le
  refine complete_of_floors_and_one_wide ctx.nonnegative (threeAnchors x y z) ctx.favorites X hGeom ?_ 0 ?_ ?_
  · intro i
    fin_cases i
    · exact hSpend.le
    · exact floorB
    · change v 2 y ≤ value v 2 C
      rw [cprice]; exact le_add_of_nonneg_right (ctx.nonnegative 2 a)
    · exact hPf
  · intro j hj
    fin_cases j
    · exact False.elim (hj rfl)
    · exact hBc.le
    · exact hCc.le
    · exact hPc.le
  · intro i hi k hk
    change k ∈ U at hk
    exact curve i hi (U.erase k) ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
      (by rw [Finset.card_erase_of_mem hk,hUc])

end EFXFourThird
