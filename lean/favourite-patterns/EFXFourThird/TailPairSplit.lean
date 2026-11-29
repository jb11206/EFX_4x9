import EFXFourThird.OneMarket

/-! Exact four-tail 2/2 split or common strict-dominance criterion from the
no-market configuration of the pinned shared-pure-atom proof. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem ScalarStock.of_card
    {R A B : Finset Good} (ha : A ⊆ R) (hb : B ⊆ R) (hd : Disjoint A B)
    (hc : A.card + B.card = R.card) : ScalarStock R A B := by
  refine ⟨hd, Finset.eq_of_subset_of_card_le (Finset.union_subset ha hb) ?_⟩
  rw [Finset.card_union_of_disjoint hd,hc]

theorem atom_le_whole_of_member {v : Valuation} (hn : Nonnegative v) (i : Agent)
    (T : Finset Good) {t : Good} (ht : t ∈ T) : v i t ≤ value v i T := by
  simpa [value] using value_subset_monotone hn i (Finset.singleton_subset_iff.mpr ht)

structure TailPairSplit (v : Valuation) (R U V : Finset Good) : Prop where
  stock : ScalarStock R U V
  card_left : U.card = 2
  card_right : V.card = 2
  cap_left : ∀ t ∈ V, v 2 t ≤ value v 2 U
  cap_right : ∀ t ∈ U, v 3 t ≤ value v 3 V

def TailPeak (v : Valuation) (R : Finset Good) (i : Agent) (p : Good) : Prop :=
  p ∈ R ∧ ∀ t ∈ R, v i t ≤ v i p

/-- Literal two-pair division of four tails or the unique common maximal
label strictly greater than every pair of complementary tails at both rows. -/
theorem tails_pair_split_or_common_strict
    {v : Valuation} (hn : Nonnegative v) (R : Finset Good) (hR : R.card = 4) :
    (∃ U V : Finset Good, TailPairSplit v R U V) ∨
      ∃ d : Good, TailPeak v R 2 d ∧ TailPeak v R 3 d ∧
        (∀ H : Finset Good, H ⊆ R.erase d → H.card = 2 → value v 2 H < v 2 d) ∧
        (∀ H : Finset Good, H ⊆ R.erase d → H.card = 2 → value v 3 H < v 3 d) := by
  classical
  by_cases hdis : ∃ c d : Good, TailPeak v R 2 c ∧ TailPeak v R 3 d ∧ c ≠ d
  · left
    obtain ⟨c,d,hc,hd,hcd⟩ := hdis
    let P : Finset Good := {c,d}
    have hP : P ⊆ R := Finset.insert_subset_iff.mpr ⟨hc.1,Finset.singleton_subset_iff.mpr hd.1⟩
    have hPc : P.card = 2 := by simp [P,Finset.card_insert_of_notMem,hcd]
    let M := R \ P
    have hmC : M.card = 2 := by rw [Finset.card_sdiff_of_subset hP,hR,hPc]
    obtain ⟨a,b,hab,hM⟩ := Finset.card_eq_two.mp hmC
    have haM : a ∈ M := by simp [hM]
    have hbM : b ∈ M := by simp [hM]
    have haR := (Finset.mem_sdiff.mp haM).1
    have hbR := (Finset.mem_sdiff.mp hbM).1
    have ha : a ≠ c ∧ a ≠ d := by simpa [P] using (Finset.mem_sdiff.mp haM).2
    have hb : b ≠ c ∧ b ≠ d := by simpa [P] using (Finset.mem_sdiff.mp hbM).2
    let U : Finset Good := {c,a}
    let V : Finset Good := {d,b}
    have hu : U ⊆ R := Finset.insert_subset_iff.mpr ⟨hc.1,Finset.singleton_subset_iff.mpr haR⟩
    have hv : V ⊆ R := Finset.insert_subset_iff.mpr ⟨hd.1,Finset.singleton_subset_iff.mpr hbR⟩
    have huc : U.card = 2 := by simp [U,Finset.card_insert_of_notMem,ha.1.symm]
    have hvc : V.card = 2 := by simp [V,Finset.card_insert_of_notMem,hb.2.symm]
    have hdUV : Disjoint U V := by simp [U,V,hcd.symm,ha.2.symm,hb.1,hab.symm]
    refine ⟨U,V,ScalarStock.of_card hu hv hdUV (by rw [huc,hvc,hR]),huc,hvc,?_,?_⟩
    · intro t ht
      exact (hc.2 t (hv ht)).trans (atom_le_whole_of_member hn 2 U (by simp [U]))
    · intro t ht
      exact (hd.2 t (hu ht)).trans (atom_le_whole_of_member hn 3 V (by simp [V]))
  have Rne : R.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨c,hc,hcmax⟩ := Finset.exists_max_image R (v 2) Rne
  obtain ⟨d,hd,hdmax⟩ := Finset.exists_max_image R (v 3) Rne
  have hcEq : c = d := by
    by_contra h
    exact hdis ⟨c,d,⟨hc,hcmax⟩,⟨hd,hdmax⟩,h⟩
  subst c
  let S := R.erase d
  have hSc : S.card = 3 := by rw [Finset.card_erase_of_mem hd,hR]
  have splitAt (i : Agent) (hi : i = 2 ∨ i = 3)
      (T : Finset Good) (hT : T ⊆ S) (hTc : T.card = 2)
      (hprice : v i d ≤ value v i T) :
      ∃ U V : Finset Good, TailPairSplit v R U V := by
    obtain ⟨t,ht,htMin⟩ := Finset.exists_min_image S (v i) (Finset.card_pos.mp (by omega))
    let A : Finset Good := {d,t}
    let B := S.erase t
    have htNe : t ≠ d := (Finset.mem_erase.mp ht).1
    have ha : A ⊆ R :=
      Finset.insert_subset_iff.mpr ⟨hd,Finset.singleton_subset_iff.mpr (Finset.mem_of_mem_erase ht)⟩
    have hb : B ⊆ R := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have haC : A.card = 2 := by simp [A,Finset.card_insert_of_notMem,htNe.symm]
    have hbC : B.card = 2 := by rw [Finset.card_erase_of_mem ht,hSc]
    have hdAB : Disjoint A B := by
      apply Finset.disjoint_left.mpr
      intro a ha hb
      rcases Finset.mem_insert.mp ha with hh | hh
      · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hb)).1 hh
      · exact (Finset.mem_erase.mp hb).1 (Finset.mem_singleton.mp hh)
    have hs := ScalarStock.of_card ha hb hdAB (by rw [haC,hbC,hR])
    have hBprice := hprice.trans (erase_min_majorizes_two hn i S hSc t ht htMin T hT hTc.le)
    have hAprice : v i d ≤ value v i A := atom_le_whole_of_member hn i A (by simp [A])
    have hiMax (a : Good) (ha : a ∈ R) : v i a ≤ v i d := by
      rcases hi with hh | hh
      · rw [hh]; exact hcmax a ha
      · rw [hh]; exact hdmax a ha
    have capA (a : Good) (ham : a ∈ B) : v i a ≤ value v i A :=
      (hiMax a (hb ham)).trans hAprice
    have capB (a : Good) (ham : a ∈ A) : v i a ≤ value v i B :=
      (hiMax a (ha ham)).trans hBprice
    rcases hi with hh | hh
    · subst i
      rcases le_total (value v 3 A) (value v 3 B) with h | h
      · exact ⟨A,B,hs,haC,hbC,capA,fun a ha => (atom_le_whole_of_member hn 3 A ha).trans h⟩
      · exact ⟨B,A,hs.symm,hbC,haC,capB,fun a ha => (atom_le_whole_of_member hn 3 B ha).trans h⟩
    · subst i
      rcases le_total (value v 2 A) (value v 2 B) with h | h
      · exact ⟨B,A,hs.symm,hbC,haC,fun a ha => (atom_le_whole_of_member hn 2 A ha).trans h,capA⟩
      · exact ⟨A,B,hs,haC,hbC,fun a ha => (atom_le_whole_of_member hn 2 B ha).trans h,capB⟩
  by_cases hcS : ∀ H : Finset Good, H ⊆ S → H.card = 2 → value v 2 H < v 2 d
  · by_cases hdS : ∀ H : Finset Good, H ⊆ S → H.card = 2 → value v 3 H < v 3 d
    · exact Or.inr ⟨d,⟨hd,hcmax⟩,⟨hd,hdmax⟩,hcS,hdS⟩
    · push Not at hdS
      obtain ⟨H,hH,hC,hpaid⟩ := hdS
      exact Or.inl (splitAt 3 (Or.inr rfl) H hH hC hpaid)
  · push Not at hcS
    obtain ⟨H,hH,hC,hpaid⟩ := hcS
    exact Or.inl (splitAt 2 (Or.inl rfl) H hH hC hpaid)

end EFXFourThird
