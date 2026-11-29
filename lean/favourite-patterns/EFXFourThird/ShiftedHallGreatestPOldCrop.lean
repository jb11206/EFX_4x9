import EFXFourThird.ShiftedHallGreatestPChoice

/-! The old A crop in the high q+r sector of the final p ladder,
and its exact three physical J crops. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem shifted_hall_J_physical_crops
    {v : Valuation} {x y z p q r s : Good}
    (bad : ShiftedHallRefusal v x y z p q r s) :
    q ≠ r ∧ q ≠ s ∧ r ≠ s ∧
    (shiftedHallJ q r s).erase q = ({r,s} : Finset Good) ∧
    (shiftedHallJ q r s).erase r = ({q,s} : Finset Good) ∧
    (shiftedHallJ q r s).erase s = ({q,r} : Finset Good) := by
  have rq : r ≠ q := (Finset.mem_erase.mp (Finset.mem_of_mem_erase bad.r_mem)).1
  have sq : s ≠ q := (Finset.mem_erase.mp (Finset.mem_of_mem_erase
    (Finset.mem_of_mem_erase bad.s_mem))).1
  have sr : s ≠ r := (Finset.mem_erase.mp bad.s_mem).1
  refine ⟨rq.symm,sq.symm,sr.symm,?_,?_,?_⟩
  · unfold shiftedHallJ
    rw [Finset.erase_insert (by simp [rq.symm,sq.symm])]
  · unfold shiftedHallJ
    rw [Finset.erase_insert_of_ne rq.symm,Finset.erase_insert (by simp [sr.symm])]
  · unfold shiftedHallJ
    rw [Finset.erase_insert_of_ne sq.symm,Finset.erase_insert_of_ne sr.symm]
    simp

theorem shifted_hall_p_y_pair_head_full
    {v : Valuation} (_hn : Nonnegative v) (i : Agent) {y j k : Good}
    (yj : y ≠ j) (yk : y ≠ k) (jk : j ≠ k) :
    value v i (insert y ({j,k} : Finset Good)) = v i y + v i j + v i k := by
  rw [value_insert _ _ _ _ (by simp [yj,yk]),value_physical_pair v i jk]
  ring

theorem shifted_hall_p_pure_receipt_at_actual_max
    {v : Valuation} (i : Agent) {P : Finset Good} {t : Good}
    (hp : t ∉ P) (ord : ∀ p ∈ P, v i t ≤ v i p) :
    ∀ g ∈ insert t P, value v i ((insert t P).erase g) ≤ value v i P := by
  have ht : t ∈ insert t P := Finset.mem_insert_self _ _
  have ord' : ∀ g ∈ insert t P, v i t ≤ v i g := by
    intro g hg
    rcases Finset.mem_insert.mp hg with he | he
    · rw [he]
    · exact ord g he
  simpa only [Finset.erase_insert hp] using
    shifted_hall_cheapest_head_value v i (insert t P) t ht ord'

set_option maxHeartbeats 2500000 in
theorem shifted_hall_greatest_p_old_A_crop_complete
    {v : Valuation} {x y z p q r s : Good} (ctx : OrientedThreeAnchors v x y z)
    (h : ShiftedHallPaid v x y z p q) (bad : ShiftedHallRefusal v x y z p q r s)
    (pGreat : ∀ d ∈ shiftedHallJ q r s, v 3 d ≤ v 3 p)
    (budget : value v 2 (shiftedHallPair x y z p q r s) ≤ v 2 y + v 2 q + v 2 r) :
    HasCompleteEFX v := by
  let L := threeTails x y z
  let P := shiftedHallPair x y z p q r s
  let U := shiftedHallTriple x y z p q r
  let F := insert s P
  let K : Finset Good := {q,r}
  let G := insert y ((shiftedHallJ q r s).erase s)
  let D : Finset Good := {z,p}
  let X : Agent → Finset Good := ![F,{x},G,D]
  have pL := Finset.mem_of_mem_erase h.p_mem
  have ht : s ∈ shiftedHallJ q r s := by simp [shiftedHallJ]
  obtain ⟨qr,qs,rs,_,_,hCrop⟩ := shifted_hall_J_physical_crops bad
  obtain ⟨stock,aF,aG,dF,dG⟩ := shifted_hall_greatest_p_triple_guards ctx h bad ht pGreat
  obtain ⟨pc,pl,noMark,_,_⟩ := shifted_hall_paid_P_guard ctx h bad
  have eqF : F = U := Finset.insert_erase bad.s_mem
  have eqG : G = insert y K := by change insert y ((shiftedHallJ q r s).erase s) = _; rw [hCrop]
  have sP : s ∉ P := Finset.notMem_erase _ _
  have fL : F ⊆ L := by
    rw [eqF]
    exact (Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
  have fc : F.card = 3 := by rw [Finset.card_insert_of_notMem sP,pc]
  have kc : K.card = 2 := by simp [K,Finset.card_insert_of_notMem,qr]
  have rt : r ∈ shiftedHallTails x y z p q := bad.r_mem
  have rL : r ∈ L := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase rt)
  have yQ := (threeTails_avoids h.q_mem).2.1.symm
  have yR := (threeTails_avoids rL).2.1.symm
  have hyK : y ∉ K := by simp [K,yQ,yR]
  have rP : r ∉ P := fun hh => (Finset.mem_erase.mp (Finset.mem_of_mem_erase hh)).1 rfl
  have qP : q ∉ P := fun hh =>
    (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hh)))).1 rfl
  have xF : x ∉ F := fun hh => (threeTails_avoids (fL hh)).1 rfl
  have stock0 : ScalarStock (insert x F) ({x} : Finset Good) F :=
    ⟨Finset.disjoint_singleton_left.mpr xF,by simp⟩
  have finalStock : Complete X := complete_recut_first_two
    (complete_padded_native_cut ctx.xy ctx.xz ctx.yz pL stock) stock0 stock0.symm
  have af : v 0 x ≤ value v 0 F := by rw [eqF]; exact bad.a_expensive.le
  have cTot : value v 2 G = v 2 y + v 2 q + v 2 r := by
    rw [eqG]; exact shifted_hall_p_y_pair_head_full ctx.nonnegative 2 yQ yR qr
  have cf : v 2 y ≤ value v 2 G := by linarith [ctx.nonnegative 2 q,ctx.nonnegative 2 r]
  have zp := (threeTails_avoids pL).2.2.symm
  have dc : D.card = 2 := by simp [D,Finset.card_insert_of_notMem,zp]
  have dTot : value v 3 D = v 3 z + v 3 p := value_physical_pair v 3 zp
  have df : v 3 z ≤ value v 3 D := by linarith [ctx.nonnegative 3 p]
  have floor (i : Agent) : v i (threeAnchors x y z i) ≤ value v i (X i) := by
    fin_cases i
    · exact af
    · simp [X,value]
    · exact cf
    · exact df
  refine ⟨X,finalStock,?_⟩
  intro i j t ht
  fin_cases j
  · change t ∈ F at ht
    fin_cases i
    · exact value_erase_le v ctx.nonnegative 0 F t ht
    · have hc : (F.erase t).card = 2 := by rw [Finset.card_erase_of_mem ht,fc]
      have b := (three_anchors_shared_pure_pair_caps ctx.nonnegative x y z ctx.xy ctx.xz ctx.yz ctx.no_seed
        1 (Or.inr rfl) (F.erase t) ((Finset.erase_subset _ _).trans fL) hc).le
      simpa [X,value] using b
    · have hs : ∀ d ∈ P, v 2 s ≤ v 2 d :=
        fun d hd => bad.s_min d (Finset.mem_of_mem_erase hd)
      have cPaid : value v 2 P ≤ value v 2 G := by rw [cTot]; exact budget
      exact (shifted_hall_p_pure_receipt_at_actual_max 2 sP hs t ht).trans cPaid
    · change value v 3 (F.erase t) ≤ value v 3 D
      rw [dTot]; exact dF t ht
  · have e : t = x := by simpa [X] using ht
    subst t
    simpa [X,value] using value_nonnegative v ctx.nonnegative i (X i)
  · change t ∈ G at ht
    fin_cases i
    · exact (aG t ht).trans af
    · have pure : value v 1 K ≤ v 1 x :=
        (three_anchors_shared_pure_pair_caps ctx.nonnegative x y z ctx.xy ctx.xz ctx.yz ctx.no_seed
          1 (Or.inr rfl) K (Finset.insert_subset_iff.mpr ⟨h.q_mem,Finset.singleton_subset_iff.mpr rL⟩) kc).le
      have mixed : ∀ d ∈ K, v 1 y + v 1 d ≤ v 1 x := by
        intro d hd
        rcases Finset.mem_insert.mp hd with hq | hr
        · rw [hq]; exact (noMark 1 (Or.inr rfl) q h.q_mem qP).le
        · rw [Finset.mem_singleton.mp hr]; exact (noMark 1 (Or.inr rfl) r rL rP).le
      change value v 1 (G.erase t) ≤ value v 1 ({x} : Finset Good)
      rw [show value v 1 ({x} : Finset Good) = v 1 x by simp [value]]
      have ht' : t ∈ insert y K := eqG ▸ ht
      rw [eqG]
      exact literal_insert_pair_heads 1 K y _ kc hyK pure mixed t ht'
    · exact value_erase_le v ctx.nonnegative 2 G t ht
    · change value v 3 (G.erase t) ≤ value v 3 D
      rw [dTot]; exact dG t ht
  · exact (small_bundle_head_le_favorite v ctx.nonnegative i _ (ctx.favorites i) D dc.le t ht).trans (floor i)

end EFXFourThird
