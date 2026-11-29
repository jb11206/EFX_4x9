import Pro22TwoClans.OneDefectSetup

/-!
The exact five-good reserve scalar at the capped Y row. This is the
rank-three/rank-four argument in the pinned opposite-disjoint manuscript.
It uses only actual physical minima and weak ordering comparisons.
                                       
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

namespace Pro22TwoClans
open EFXThirdMethod.Foundation EFXFourThird

namespace OneDefect

/-- A physically ranked pair maximizes all subsets of at most two goods. -/
theorem ranked_pair_max
    {v : Valuation} (hn : Nonnegative v) (i : Agent)
    {R P : Finset Good} (hP : P ⊆ R) (hcP : P.card = 2)
    (hrank : ∀ a ∈ P, ∀ b ∈ R, b ∉ P → v i b ≤ v i a) :
    PairCaps.TopSet v i R 2 P := by
  classical
  refine ⟨hP,hcP,?_⟩
  intro S hS hcS
  obtain ⟨V,hSV,hVR,hVc⟩ := Finset.exists_subsuperset_card_eq hS hcS
    (by have hh := Finset.card_le_card hP; omega)
  apply (value_subset_monotone hn i hSV).trans
  obtain ⟨a,b,hab,hPair⟩ := Finset.card_eq_two.mp hcP
  obtain ⟨c,d,hcd,hV⟩ := Finset.card_eq_two.mp hVc
  have ha : a ∈ P := by simp [hPair]
  have hb : b ∈ P := by simp [hPair]
  have hc : c ∈ R := hVR (by simp [hV])
  have hd : d ∈ R := hVR (by simp [hV])
  have hprice : v i c + v i d ≤ v i a + v i b := by
    by_cases hca : c = a
    · subst c
      by_cases hdb : d = b
      · subst d; rfl
      · have hdP : d ∉ P := by simp [hPair,hcd.symm,hdb]
        linarith [hrank b hb d hd hdP]
    by_cases hcb : c = b
    · subst c
      by_cases hda : d = a
      · subst d; linarith
      · have hdP : d ∉ P := by simp [hPair,hcd.symm,hda]
        linarith [hrank a ha d hd hdP]
    have hcP' : c ∉ P := by simp [hPair,hca,hcb]
    by_cases hda : d = a
    · subst d
      linarith [hrank b hb c hc hcP']
    by_cases hdb : d = b
    · subst d
      linarith [hrank a ha c hc hcP']
    have hdP : d ∉ P := by simp [hPair,hda,hdb]
    linarith [hrank a ha c hc hcP',hrank b hb d hd hdP]
  simpa [hV,hPair,value,hab,hcd] using hprice

theorem top_three_erase_min
    {v : Valuation} (hn : Nonnegative v) {i : Agent}
    {R Q : Finset Good} (hq : PairCaps.TopSet v i R 3 Q)
    {r : Good} (hr : SoleInternal.BestHead v i Q r) :
    PairCaps.TopSet v i R 2 (Q.erase r) := by
  apply ranked_pair_max hn i ((Finset.erase_subset _ _).trans hq.subset)
    (by rw [Finset.card_erase_of_mem hr.omitted,hq.card])
  intro a ha b hb hbP
  by_cases hbr : b = r
  · subst b
    exact hr.minimum a (Finset.mem_of_mem_erase ha)
  · have hbQ : b ∉ Q := by
      intro hh
      exact hbP (Finset.mem_erase.mpr ⟨hbr,hh⟩)
    exact hq.exchange (Finset.mem_of_mem_erase ha) hb hbQ

/-- Exact reserve outcome: either the native favorite can be paired with
one reserve atom in a 2/4 scalar cut, or the original paid triple makes
a 3/3 scalar cut and buys both mixed favorite-plus-spare heads. -/
theorem reserve_scalar
    {v : Valuation} (hn : Nonnegative v) (i : Agent) (y : Good)
    (hy : Favorite v i y)
    {R U : Finset Good} (hRc : R.card = 5) (hyR : y ∉ R)
    (hU : U ⊆ R) (hUc : U.card = 3) (hpay : v i y < value v i U)
    (hpair : PairCaps.CapAt v i R 2 (v i y)) :
    (∃ s ∈ R, ScalarEFX v i ({y,s} : Finset Good) (R.erase s)) ∨
    (ScalarEFX v i U (insert y (R \ U)) ∧
      ∀ s ∈ R \ U, v i y + v i s < value v i U) := by
  classical
  by_cases hcut : ∃ s ∈ R,
      ScalarEFX v i ({y,s} : Finset Good) (R.erase s)
  · exact Or.inl hcut
  right
  obtain ⟨Q,hQ⟩ := PairCaps.exists_top_set hn i R 3 (by omega)
  obtain ⟨r,hr⟩ := SoleInternal.exists_best_head v i Q
    (Finset.card_pos.mp (by rw [hQ.card]; decide))
  let P := Q.erase r
  have hP : PairCaps.TopSet v i R 2 P := top_three_erase_min hn hQ hr
  let V := R \ Q
  have hVc : V.card = 2 := by
    rw [Finset.card_sdiff_of_subset hQ.subset,hRc,hQ.card]
  obtain ⟨s,t,hst,hV⟩ := Finset.card_eq_two.mp hVc
  obtain ⟨s,t,hst,hV,hstval⟩ :
      ∃ s t : Good, s ≠ t ∧ V = {s,t} ∧ v i t ≤ v i s := by
    by_cases hs : v i t ≤ v i s
    · exact ⟨s,t,hst,hV,hs⟩
    · exact ⟨t,s,hst.symm,by simpa [Finset.pair_comm] using hV,(lt_of_not_ge hs).le⟩
  have hsV : s ∈ V := by rw [hV]; simp
  have htV : t ∈ V := by rw [hV]; simp
  have hsR : s ∈ R := (Finset.mem_sdiff.mp hsV).1
  have htR : t ∈ R := (Finset.mem_sdiff.mp htV).1
  have hsQ : s ∉ Q := (Finset.mem_sdiff.mp hsV).2
  have htQ : t ∉ Q := (Finset.mem_sdiff.mp htV).2
  have hrR := hQ.subset hr.omitted
  have hsr : s ≠ r := fun hh => hsQ (hh.symm ▸ hr.omitted)
  have htr : t ≠ r := fun hh => htQ (hh.symm ▸ hr.omitted)
  have hsrval : v i s ≤ v i r := hQ.exchange hr.omitted hsR hsQ
  have htrval : v i t ≤ v i r := hQ.exchange hr.omitted htR htQ
  have hsP : s ∉ P := fun hh => hsQ (Finset.mem_of_mem_erase hh)
  have htP : t ∉ P := fun hh => htQ (Finset.mem_of_mem_erase hh)
  have hPval : value v i P ≤ v i y := hpair P hP.subset hP.card.le
  have hRr : R.erase r = insert t (insert s P) := by
    ext a
    have hcov := Finset.union_sdiff_of_subset hQ.subset
    have hmem : a ∈ R ↔ a ∈ Q ∨ a ∈ V := by
      calc
        a ∈ R ↔ a ∈ Q ∪ (R \ Q) := by rw [hcov]
        _ ↔ a ∈ Q ∨ a ∈ V := Finset.mem_union
    simp only [Finset.mem_erase,Finset.mem_insert]
    simp only [hmem,hV,Finset.mem_insert,Finset.mem_singleton,P,Finset.mem_erase]
    aesop
  have htins : t ∉ insert s P := by simp [hst.symm,htP]
  have hminT : ∀ a ∈ insert s P, v i t ≤ v i a := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hstval
    · exact hQ.exchange (Finset.mem_of_mem_erase ha) htR htQ
  have hheadRr : HeadBound v i (R.erase r) (v i y + v i r) := by
    rw [hRr]
    have hh := SoleInternal.insert_heads_of_low_pad i htins hminT
    have hpv := value_insert v i s P hsP
    intro a ha
    exact (hh a ha).trans (by linarith)
  have hwholeRr : value v i (R.erase r) < v i y := by
    by_contra! hbig
    apply hcut
    refine ⟨r,hrR,?_,?_⟩
    · exact pair_buys i (by intro he; exact hyR (he.symm ▸ hrR))
        hbig ((hy r).trans hbig)
    · simpa [HeadBound,Buys,value,show y ≠ r from fun he => hyR (he.symm ▸ hrR)] using hheadRr
  have hQpaid : v i y < value v i Q :=
    hpay.trans_le (hQ.maximum U hU hUc.le)
  have hunique (Z : Finset Good) (hZ : Z ⊆ R) (hcZ : Z.card = 3)
      (hpaidZ : v i y < value v i Z) : Z = Q := by
    by_contra hne
    have hnot : ¬ Z ⊆ Q := by
      intro hh
      exact hne (Finset.eq_of_subset_of_card_le hh (by rw [hcZ,hQ.card]))
    obtain ⟨a,haZ,haQ⟩ := Finset.not_subset.mp hnot
    have haV : a ∈ V := Finset.mem_sdiff.mpr ⟨hZ haZ,haQ⟩
    have hav : v i a ≤ v i s := by
      rw [hV] at haV
      rcases Finset.mem_insert.mp haV with rfl | hat
      · exact le_rfl
      · obtain rfl := Finset.mem_singleton.mp hat
        exact hstval
    have hpairZ : value v i (Z.erase a) ≤ value v i P :=
      hP.maximum (Z.erase a) ((Finset.erase_subset _ _).trans hZ)
        (by rw [Finset.card_erase_of_mem haZ,hcZ])
    have hpins : insert s P ⊆ R.erase r := by
      rw [hRr]
      exact Finset.subset_insert _ _
    have hwhole : value v i (insert s P) ≤ value v i (R.erase r) :=
      value_subset_monotone hn i hpins
    have hvZ := value_erase v i a Z haZ
    have hvP := value_insert v i s P hsP
    linarith
  have hUQ : U = Q := hunique U hU hUc hpay
  have hRs : R.erase s = insert t Q := by
    ext a
    have hcov := Finset.union_sdiff_of_subset hQ.subset
    have hmem : a ∈ R ↔ a ∈ Q ∨ a ∈ V := by
      calc
        a ∈ R ↔ a ∈ Q ∪ (R \ Q) := by rw [hcov]
        _ ↔ a ∈ Q ∨ a ∈ V := Finset.mem_union
    simp only [Finset.mem_erase,Finset.mem_insert]
    simp only [hmem,hV,Finset.mem_insert,Finset.mem_singleton]
    aesop
  have hminTQ : ∀ a ∈ Q, v i t ≤ v i a :=
    fun a ha => hQ.exchange ha htR htQ
  have hheadRs : HeadBound v i (R.erase s) (value v i Q) := by
    rw [hRs]
    exact SoleInternal.insert_heads_of_low_pad i htQ hminTQ
  have hQmargin : v i y + v i s < value v i Q := by
    by_contra! hsmall
    apply hcut
    have hwholeRs : v i y ≤ value v i (R.erase s) := by
      rw [hRs]
      exact hQpaid.le.trans
        (value_subset_monotone hn i (Finset.subset_insert _ _))
    refine ⟨s,hsR,?_,?_⟩
    · exact pair_buys i (by intro he; exact hyR (he.symm ▸ hsR))
        hwholeRs ((hy s).trans hwholeRs)
    · intro a ha
      have hh := (hheadRs a ha).trans hsmall
      simpa [value,show y ≠ s from fun he => hyR (he.symm ▸ hsR)] using hh
  have hmargin (a : Good) (ha : a ∈ R \ U) :
      v i y + v i a < value v i U := by
    rw [hUQ] at ha ⊢
    have haV : a ∈ V := ha
    rw [hV] at haV
    rcases Finset.mem_insert.mp haV with rfl | hat
    · exact hQmargin
    · obtain rfl := Finset.mem_singleton.mp hat
      linarith
  refine ⟨⟨?_,?_⟩,hmargin⟩
  · intro a ha
    have hhead := hpair.head hU (by rw [hUc])
    exact (hhead a ha).trans
      (atom_le hn i (Finset.mem_insert_self _ _))
  · have hremc : (R \ U).card = 2 := by
      rw [Finset.card_sdiff_of_subset hU,hRc,hUc]
    exact anchor_two_heads_of_margin i y hy hremc
      (fun hh => hyR (Finset.mem_sdiff.mp hh).1) (value v i U)
      (fun a ha => (hmargin a ha).le)

end OneDefect
end Pro22TwoClans

