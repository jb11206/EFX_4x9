import Pro22TwoClans.SoleInternalLowTriple

/-!
The fixed-E scalar cut of the pinned sole-internally-matched route.
The two companion atoms precede tied exteriors, so every physical pad
placed on E is one of the original three exterior labels.
                                     
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

namespace SoleInternal

structure FixedCut (v : Valuation) (x y : Good) (E F P Q : Finset Good) : Prop where
  stock : ScalarStock (pureGoods x y) P Q
  scalar : ScalarEFX v 0 P Q
  floorP : v 0 x ≤ value v 0 P
  floorQ : v 0 x ≤ value v 0 Q
  shape : (P = E ∧ Q = residual x y E) ∨
    (∃ t, t ∈ outside x y E F ∧ P = insert t E ∧ Q = (residual x y E).erase t) ∨
    (∃ d e, d ∈ outside x y E F ∧ e ∈ outside x y E F ∧ d ≠ e ∧
      P = insert e (insert d E) ∧ Q = ((residual x y E).erase d).erase e)

theorem fixed_E_scalar_cut
    {v : Valuation} {x y : Good} {E F : Finset Good} (h : Context v x y E F) :
    ∃ P Q : Finset Good, FixedCut v x y E F P Q := by
  classical
  let O := outside x y E F
  let R := residual x y E
  obtain ⟨c,hc,hcmax⟩ := Finset.exists_max_image O (v 0)
    (Finset.card_pos.mp (by rw [h.outside_card]; decide))
  have hrem : (O.erase c).card = 2 := by rw [Finset.card_erase_of_mem hc,h.outside_card]
  obtain ⟨d₀,e₀,hde₀,hrest⟩ := Finset.card_eq_two.mp hrem
  have hd₀m : d₀ ∈ O.erase c := by rw [hrest]; simp
  have he₀m : e₀ ∈ O.erase c := by rw [hrest]; simp
  have hcd₀ := (Finset.mem_erase.mp hd₀m).1.symm
  have hce₀ := (Finset.mem_erase.mp he₀m).1.symm
  have hO₀ : O = {c,d₀,e₀} := by
    calc O = insert c (O.erase c) := (Finset.insert_erase hc).symm
         _ = {c,d₀,e₀} := by rw [hrest]
  have choose : ∃ d e, d ∈ O ∧ e ∈ O ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e ∧
      O = {c,d,e} ∧ v 0 e ≤ v 0 d := by
    by_cases horder : v 0 e₀ ≤ v 0 d₀
    · exact ⟨d₀,e₀,Finset.mem_of_mem_erase hd₀m,Finset.mem_of_mem_erase he₀m,
        hcd₀,hce₀,hde₀,hO₀,horder⟩
    · refine ⟨e₀,d₀,Finset.mem_of_mem_erase he₀m,Finset.mem_of_mem_erase hd₀m,
        hce₀,hcd₀,hde₀.symm,?_,(lt_of_not_ge horder).le⟩
      rw [hO₀]
      ext g
      simp only [Finset.mem_insert,Finset.mem_singleton]
      tauto
  obtain ⟨d,e,hd,he,hcd,hce,hde,hO,hed⟩ := choose
  have hcF : c ∉ F := (Finset.mem_sdiff.mp hc).2
  have hdF : d ∉ F := (Finset.mem_sdiff.mp hd).2
  have heF : e ∉ F := (Finset.mem_sdiff.mp he).2
  have hcR : c ∈ R := (Finset.mem_sdiff.mp hc).1
  have hdR : d ∈ R := (Finset.mem_sdiff.mp hd).1
  have heR : e ∈ R := (Finset.mem_sdiff.mp he).1
  have hdE : d ∉ E := (Finset.mem_sdiff.mp hdR).2
  have heE : e ∉ E := (Finset.mem_sdiff.mp heR).2
  have hR : R = insert e (insert d (insert c F)) := by
    have hbase : F ∪ O = R := Finset.union_sdiff_of_subset h.companionTop.subset
    rw [← hbase,hO]
    ext g
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
    tauto
  let S := insert c F
  let D := insert d S
  let K := insert e S
  have hdS : d ∉ S := by simp [S,hdF,hcd.symm]
  have heS : e ∉ S := by simp [S,heF,hce.symm]
  have heD : e ∉ D := by simp [D,heS,hde.symm]
  have hSfloor : v 0 x ≤ value v 0 S := h.paidF.2.2.trans
    (value_subset_monotone h.nonnegative 0 (Finset.subset_insert _ _))
  have hDfloor : v 0 x ≤ value v 0 D := hSfloor.trans
    (value_subset_monotone h.nonnegative 0 (Finset.subset_insert _ _))
  have hKfloor : v 0 x ≤ value v 0 K := hSfloor.trans
    (value_subset_monotone h.nonnegative 0 (Finset.subset_insert _ _))
  have hRfloor : v 0 x ≤ value v 0 R := h.paidF.2.2.trans
    (value_subset_monotone h.nonnegative 0 h.companionTop.subset)
  have hFc : value v 0 F ≤ value v 0 E :=
    disjoint_pair_cap_cutter h h.paidF.1 h.paidF.2.1 h.disjoint
  have hHS : HeadBound v 0 S (value v 0 F) := insert_heads_of_low_pad 0 hcF
    (fun a ha => exterior_below_F h hc ha)
  have hHD : HeadBound v 0 D (value v 0 S) := by
    apply insert_heads_of_low_pad 0 hdS
    intro a ha
    rcases Finset.mem_insert.mp ha with hh | hh
    · subst a
      exact hcmax d hd
    · exact exterior_below_F h hd hh
  have hHK : HeadBound v 0 K (value v 0 S) := by
    apply insert_heads_of_low_pad 0 heS
    intro a ha
    rcases Finset.mem_insert.mp ha with hh | hh
    · subst a
      exact hcmax e he
    · exact exterior_below_F h he hh
  have hHR : HeadBound v 0 R (value v 0 D) := by
    rw [hR]
    apply insert_heads_of_low_pad 0 heD
    intro a ha
    rcases Finset.mem_insert.mp ha with hh | hh
    · subst a
      exact hed
    · rcases Finset.mem_insert.mp hh with hh | hh
      · subst a
        exact hcmax e he
      · exact exterior_below_F h he hh
  have hstock : ScalarStock (pureGoods x y) E R :=
    ⟨h.residual_disjoint,Finset.union_sdiff_of_subset h.paidE.1⟩
  have hER : HeadBound v 0 E (value v 0 R) := fun g hg =>
    (small_bundle_head_le_favorite v h.nonnegative 0 x (h.favorite 0) E h.paidE.2.1.le g hg).trans hRfloor
  by_cases hD : value v 0 D ≤ value v 0 E
  · exact ⟨E,R,hstock,⟨hER,fun g hg => (hHR g hg).trans hD⟩,
      h.paidE.2.2,hRfloor,Or.inl ⟨rfl,rfl⟩⟩
  have hED : value v 0 E < value v 0 D := lt_of_not_ge hD
  have hERase : R.erase e = D := by
    rw [hR]
    exact Finset.erase_insert heD
  have hDRase : R.erase d = K := by
    rw [hR]
    ext g
    simp only [Finset.mem_erase,Finset.mem_insert]
    aesop
  have hBothErase : (R.erase d).erase e = S := by
    rw [hDRase]
    exact Finset.erase_insert heS
  have hEeHead := (E_padded_heads h he).1
  have hEdHead := (E_padded_heads h hd).1
  have floorEe : v 0 x ≤ value v 0 (insert e E) := h.paidE.2.2.trans
    (value_subset_monotone h.nonnegative 0 (Finset.subset_insert _ _))
  have floorEd : v 0 x ≤ value v 0 (insert d E) := h.paidE.2.2.trans
    (value_subset_monotone h.nonnegative 0 (Finset.subset_insert _ _))
  by_cases hSe : value v 0 S ≤ value v 0 E + v 0 e
  · have hscalar : ScalarEFX v 0 (insert e E) D := by
      refine ⟨fun g hg => (hEeHead g hg).trans hED.le,?_⟩
      intro g hg
      rw [value_insert v 0 e E heE]
      linarith [hHD g hg]
    refine ⟨insert e E,D,?_,hscalar,floorEe,hDfloor,Or.inr (Or.inl ⟨e,he,rfl,?_⟩)⟩
    · simpa only [hERase] using hstock.transfer heR
    · exact hERase.symm
  have hSbig : value v 0 E + v 0 e < value v 0 S := lt_of_not_ge hSe
  by_cases hSd : value v 0 S ≤ value v 0 E + v 0 d
  · have hEK : value v 0 E ≤ value v 0 K := by
      rw [value_insert v 0 e S heS]
      linarith [h.nonnegative 0 e]
    have hscalar : ScalarEFX v 0 (insert d E) K := by
      refine ⟨fun g hg => (hEdHead g hg).trans hEK,?_⟩
      intro g hg
      rw [value_insert v 0 d E hdE]
      linarith [hHK g hg]
    refine ⟨insert d E,K,?_,hscalar,floorEd,hKfloor,Or.inr (Or.inl ⟨d,hd,rfl,?_⟩)⟩
    · simpa only [hDRase] using hstock.transfer hdR
    · exact hDRase.symm
  · have hDbig : value v 0 E + v 0 d < value v 0 S := lt_of_not_ge hSd
    have heEd : e ∉ insert d E := by simp [heE,hde.symm]
    have hHP : HeadBound v 0 (insert e (insert d E)) (value v 0 (insert d E)) := by
      apply insert_heads_of_low_pad 0 heEd
      intro a ha
      rcases Finset.mem_insert.mp ha with hh | hh
      · subst a
        exact hed
      · exact exterior_below_E h he hh
    have hEP : value v 0 E ≤ value v 0 (insert e (insert d E)) :=
      value_subset_monotone h.nonnegative 0
        ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))
    have hscalar : ScalarEFX v 0 (insert e (insert d E)) S := by
      constructor
      · intro g hg
        have hh := hHP g hg
        rw [value_insert v 0 d E hdE] at hh
        linarith
      · exact fun g hg => ((hHS g hg).trans hFc).trans hEP
    have heRd : e ∈ R.erase d := Finset.mem_erase.mpr ⟨hde.symm,heR⟩
    refine ⟨insert e (insert d E),S,?_,hscalar,h.paidE.2.2.trans hEP,hSfloor,
      Or.inr (Or.inr ⟨d,e,hd,he,hde,rfl,?_⟩)⟩
    · simpa only [hBothErase] using (hstock.transfer hdR).transfer heRd
    · exact hBothErase.symm

end SoleInternal

end Pro22TwoClans
