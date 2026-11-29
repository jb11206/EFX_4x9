import EFXFourThird.CommonNativeWideA

/-! The padded C veto spends an actual Z head, and the new scalar C cut
with fixed bare x and native P closes the wide small-C envelope. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

private theorem complete_swap_02 (A B C D : Finset Good)
    (h : Complete (![A,B,C,D] : Agent → Finset Good)) :
    Complete (![C,B,A,D] : Agent → Finset Good) := by
  have he : (fun i => (![A,B,C,D] : Agent → Finset Good) (Equiv.swap (0 : Agent) 2 i)) =
      (![C,B,A,D] : Agent → Finset Good) := by
    funext i
    fin_cases i
    · change (![A,B,C,D] : Agent → Finset Good) (Equiv.swap (0 : Agent) 2 0) = C
      rw [show Equiv.swap (0 : Agent) 2 0 = 2 by decide]; rfl
    · change (![A,B,C,D] : Agent → Finset Good) (Equiv.swap (0 : Agent) 2 1) = B
      rw [show Equiv.swap (0 : Agent) 2 1 = 1 by decide]; rfl
    · change (![A,B,C,D] : Agent → Finset Good) (Equiv.swap (0 : Agent) 2 2) = A
      rw [show Equiv.swap (0 : Agent) 2 2 = 0 by decide]; rfl
    · change (![A,B,C,D] : Agent → Finset Good) (Equiv.swap (0 : Agent) 2 3) = D
      rw [show Equiv.swap (0 : Agent) 2 3 = 3 by decide]; rfl
  rw [← he]
  exact Complete.permute_agents h _

theorem complete_recut_middle_two
    {A B C D S U V : Finset Good}
    (hOld : Complete (![A,B,C,D] : Agent → Finset Good))
    (hOldCut : ScalarStock S B C) (hNewCut : ScalarStock S U V) :
    Complete (![A,U,V,D] : Agent → Finset Good) := by
  exact complete_swap_02 V U A D
    (complete_recut_first_two (complete_swap_02 A B C D hOld) hOldCut.symm hNewCut.symm)

private theorem stock_middle_take_head (Z Y : Finset Good) {t : Good}
    (hZY : Disjoint Z Y) (ht : t ∈ Z) :
    ScalarStock (Z ∪ Y) (Z.erase t) (insert t Y) := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro g hg hn
    rcases Finset.mem_insert.mp hn with he | he
    · exact (Finset.mem_erase.mp hg).1 he
    · exact Finset.disjoint_left.mp hZY (Finset.mem_of_mem_erase hg) he
  · ext g
    by_cases he : g = t
    · simp [he,ht]
    · simp [he]

private theorem member_different_packet
    {X : Agent → Finset Good} (h : Complete X) (i j : Agent) (hne : i ≠ j)
    {t : Good} (ht : t ∈ X i) : t ∉ X j := by
  intro hi
  exact hne ((h t).unique ht hi)

/-- Literal scalar C cuts the wide rejected packet and the physical
reserved pair. B then chooses, with x and the native pair kept fixed. -/
theorem common_native_small_c_C_spend
    {v : Valuation} {x y z : Good} (ctx : OrientedThreeAnchors v x y z)
    {P : Finset Good} (hBudget : CommonNativeCaps v x y z (threeTails x y z) P)
    (hPL : P ⊆ threeTails x y z)
    (a : Good) (ha : a ∈ threeTails x y z \ P)
    (haBest : ∀ s ∈ threeTails x y z \ P, v 2 s ≤ v 2 a)
    (R : Finset Good) (hR : R ⊆ threeTails x y z \ P) (hRc : R.card = 3)
    (haR : a ∉ R) (hPc : P.card = 2) (_hPf : v 3 z ≤ value v 3 P)
    (hStock : Complete (![({x} : Finset Good), insert z R,{y,a},P] : Agent → Finset Good))
    (Cpaid : (∀ T : Finset Good, T ⊆ threeTails x y z → T.card = 2 →
      value v 2 T ≤ v 2 y + v 2 a) ∧
      (∀ b ∈ threeTails x y z \ P, v 2 z + v 2 b ≤ v 2 y + v 2 a))
    (t : Good) (ht : t ∈ insert z R)
    (hSpend : v 2 y + v 2 a < value v 2 ((insert z R).erase t)) :
    HasCompleteEFX v := by
  classical
  let L := threeTails x y z
  let Z := insert z R
  let Y : Finset Good := {y,a}
  have hRL : R ⊆ L := fun s hs => (Finset.mem_sdiff.mp (hR hs)).1
  have hzR : z ∉ R := fun h => (threeTails_avoids (hRL h)).2.2 rfl
  have hya : y ≠ a := (threeTails_avoids (Finset.mem_sdiff.mp ha).1).2.1.symm
  have hTy : t ≠ z := by
    intro he
    subst t
    rw [Finset.erase_insert hzR] at hSpend
    obtain ⟨b,hb⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
    have hRb : (R.erase b).card = 2 := by rw [Finset.card_erase_of_mem hb,hRc]
    have hOrd : R.erase b ≠ P := by
      intro he
      have hN := (Finset.mem_sdiff.mp (hR hb)).2
      obtain ⟨g,hg⟩ := Finset.card_pos.mp (by rw [hRb]; decide)
      have h := (Finset.mem_sdiff.mp (hR (Finset.mem_of_mem_erase hg))).2
      exact h (he ▸ hg)
    have hp := hBudget.c_ordinary_pair (R.erase b) ((Finset.erase_subset _ _).trans hRL) hRb hOrd
    linarith [value_erase v 2 b R hb,haBest b (hR hb)]
  have htR : t ∈ R := (Finset.mem_insert.mp ht).resolve_left hTy
  have hty : y ≠ t := (threeTails_avoids (hRL htR)).2.1.symm
  have hat : a ≠ t := fun he => haR (he.symm ▸ htR)
  let Q := R.erase t
  let T := insert z Q
  let K : Finset Good := {a,t}
  let W := insert y K
  have tsa : T = Z.erase t := (Finset.erase_insert_of_ne hTy.symm).symm
  have hSpend' : v 2 y + v 2 a < value v 2 T := tsa.symm ▸ hSpend
  have wsa : W = insert t Y := by
    ext g
    simp [W,K,Y,or_comm,or_left_comm]
  have disZ : Disjoint Z Y := by
    apply Finset.disjoint_left.mpr
    intro s hs hh
    exact member_different_packet hStock 1 2 (by decide) hs hh
  have oldCut : ScalarStock (Z ∪ Y) Z Y := ⟨disZ,rfl⟩
  have newCut : ScalarStock (Z ∪ Y) T W := by
    rw [tsa,wsa]
    exact stock_middle_take_head Z Y disZ ht
  have hQ : Q.card = 2 := by rw [Finset.card_erase_of_mem htR,hRc]
  have hK : K.card = 2 := by simp [K,Finset.card_insert_of_notMem,hat]
  have hzQ : z ∉ Q := fun h => hzR (Finset.mem_of_mem_erase h)
  have hyK : y ∉ K := by simp [K,hya,hty]
  have hQL : Q ⊆ L := (Finset.erase_subset _ _).trans hRL
  have hKL : K ⊆ L := Finset.insert_subset_iff.mpr
    ⟨(Finset.mem_sdiff.mp ha).1,Finset.singleton_subset_iff.mpr (hRL htR)⟩
  have hQS (g : Good) (hg : g ∈ Q) : g ∈ L \ P := hR (Finset.mem_of_mem_erase hg)
  have hKS (g : Good) (hg : g ∈ K) : g ∈ L \ P := by
    rcases Finset.mem_insert.mp hg with he | he
    · exact he.symm ▸ ha
    · exact (Finset.mem_singleton.mp he).symm ▸ hR htR
  have yW (i : Agent) : v i y ≤ value v i W :=
    atom_le_whole_of_member ctx.nonnegative i W (Finset.mem_insert_self y K)
  have CYW : v 2 y + v 2 a ≤ value v 2 W := by
    have hsub : ({y,a} : Finset Good) ⊆ W := by
      rw [wsa]
      exact Finset.subset_insert _ _
    rw [← value_physical_pair v 2 hya]
    exact value_subset_monotone ctx.nonnegative 2 hsub
  have hCscalar : ScalarIsEFX v 2 T W := by
    constructor
    · apply literal_insert_pair_heads 2 Q z _ hQ hzQ
      · exact (Cpaid.1 Q hQL hQ).trans CYW
      · exact fun g hg => (Cpaid.2 g (hQS g hg)).trans CYW
    · apply literal_insert_pair_heads 2 K y _ hK hyK
      · exact (Cpaid.1 K hKL hK).trans hSpend'.le
      · intro g hg
        linarith [haBest g (hKS g hg)]
  have AT : LiteralHeadCap v 0 T (v 0 x) :=
    literal_insert_pair_heads 0 Q z _ hQ hzQ (hBudget.shared_pure 0 (Or.inl rfl) Q hQL hQ)
      (fun g hg => (hBudget.shared_z_tail 0 (Or.inl rfl) g (hQS g hg)).le)
  have AW : LiteralHeadCap v 0 W (v 0 x) :=
    literal_insert_pair_heads 0 K y _ hK hyK (hBudget.shared_pure 0 (Or.inl rfl) K hKL hK)
      (fun g hg => (hBudget.shared_y_tail 0 (Or.inl rfl) g (hKS g hg)).le)
  have DT : LiteralHeadCap v 3 T (value v 3 P) :=
    literal_insert_pair_heads 3 Q z _ hQ hzQ (hBudget.d_pure_pair Q hQL hQ)
      (fun g hg => (hBudget.d_z_tail g (hQS g hg)).le)
  have DW : LiteralHeadCap v 3 W (value v 3 P) :=
    literal_insert_pair_heads 3 K y _ hK hyK (hBudget.d_pure_pair K hKL hK)
      (fun g hg => (hBudget.d_y_tail g (hKS g hg)).le)
  have bCapP : LiteralHeadCap v 1 P (v 1 y) := by
    intro g hg
    have hm : (P.erase g).card = 1 := by rw [Finset.card_erase_of_mem hg,hPc]
    obtain ⟨b,hb⟩ := Finset.card_eq_one.mp hm
    have hbm : b ∈ P := Finset.mem_of_mem_erase (show b ∈ P.erase g by simp [hb])
    rw [hb]
    simpa [value] using ctx.pure_ceiling b (hPL hbm)
  have finish (U V : Finset Good) (hCut : ScalarStock (Z ∪ Y) U V)
      (hCS : ScalarIsEFX v 2 U V) (hPick : value v 1 V ≤ value v 1 U)
      (hUA : LiteralHeadCap v 0 U (v 0 x)) (hVA : LiteralHeadCap v 0 V (v 0 x))
      (hUD : LiteralHeadCap v 3 U (value v 3 P)) (hVD : LiteralHeadCap v 3 V (value v 3 P))
      (hBF : v 1 y ≤ value v 1 U) (hCF : v 2 y ≤ value v 2 V) : HasCompleteEFX v := by
    let X : Agent → Finset Good := ![{x},U,V,P]
    refine ⟨X,complete_recut_middle_two hStock oldCut hCut,?_⟩
    intro i j g hg
    fin_cases j
    · have he : g = x := by simpa [X] using hg
      subst g
      simpa [X,value] using value_nonnegative v ctx.nonnegative i (X i)
    · fin_cases i
      · simpa [X,value] using hUA g hg
      · exact value_erase_le v ctx.nonnegative 1 U g hg
      · exact hCS.1 g hg
      · exact hUD g hg
    · fin_cases i
      · simpa [X,value] using hVA g hg
      · exact (value_erase_le v ctx.nonnegative 1 V g hg).trans hPick
      · exact value_erase_le v ctx.nonnegative 2 V g hg
      · exact hVD g hg
    · fin_cases i
      · have fA : Favorite v 0 x := ctx.favorites 0
        simpa [X,value] using small_bundle_head_le_favorite v ctx.nonnegative 0 x fA P hPc.le g hg
      · exact (bCapP g hg).trans hBF
      · exact (small_bundle_head_le_favorite v ctx.nonnegative 2 y (ctx.favorites 2) P hPc.le g hg).trans hCF
      · exact value_erase_le v ctx.nonnegative 3 P g hg
  rcases le_total (value v 1 T) (value v 1 W) with hb | hb
  · exact finish W T newCut.symm hCscalar.symm hb AW AT DW DT (yW 1)
      ((le_add_of_nonneg_right (ctx.nonnegative 2 a)).trans hSpend'.le)
  · exact finish T W newCut hCscalar hb AT AW DT DW ((yW 1).trans hb) (yW 2)

end EFXFourThird
