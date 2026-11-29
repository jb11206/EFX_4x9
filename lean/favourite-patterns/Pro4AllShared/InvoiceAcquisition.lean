import Pro4AllShared.Entrances
import Pro4AllShared.SecondThreeOne

/-!
# Obtaining the 3+1 second-favourite invoices from absence of local entry

UNCHECKED SOURCE. These are the three original-price consequences in
all-shared-proof/README.md, Section D. They are derived from actual physical
seven/eight allocations, rather than added as assumptions to the endpoint.
-/

namespace Pro4AllShared

open EFXFourThird EFXThirdMethod.Foundation

private theorem invoice_pure_subset_residue (e h g : Good) :
    threeOnePure e h g ⊆ thresholdResidue e h := by
  intro x hx
  have hh : x ≠ e ∧ x ≠ h ∧ x ≠ g := by
    simpa [threeOnePure] using hx
  exact (mem_thresholdResidue e h x).mpr ⟨hh.1, hh.2.1⟩

private theorem invoice_pure_avoids
    {e h g : Good} {W : Finset Good}
    (hW : W ⊆ threeOnePure e h g) : e ∉ W ∧ h ∉ W ∧ g ∉ W := by
  constructor
  · intro hx
    have hh : e ≠ e ∧ e ≠ h ∧ e ≠ g := by
      simpa [threeOnePure] using hW hx
    exact hh.1 rfl
  · constructor
    · intro hx
      have hh : h ≠ e ∧ h ≠ h ∧ h ≠ g := by
        simpa [threeOnePure] using hW hx
      exact hh.2.1 rfl
    · intro hx
      have hh : g ≠ e ∧ g ≠ h ∧ g ≠ g := by
        simpa [threeOnePure] using hW hx
      exact hh.2.2 rfl

private theorem invoice_spare
    {e h g : Good} (heh : e ≠ h) (heg : e ≠ g) (hhg : h ≠ g)
    {W : Finset Good} (hW : W ⊆ threeOnePure e h g) (hsize : W.card ≤ 3) :
    ∃ u, u ∈ threeOnePure e h g ∧ u ∉ W := by
  classical
  have hL : (threeOnePure e h g).card = 6 := by
    unfold threeOnePure
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp [heh, heg, hhg]
  have hR : 0 < (threeOnePure e h g \ W).card := by
    rw [Finset.card_sdiff_of_subset hW, hL]
    omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hR
  exact ⟨u, (Finset.mem_sdiff.mp hu).1, (Finset.mem_sdiff.mp hu).2⟩

/-- The outsider's native second label and a real unused pure atom form a
weak-paid pair; the pad is chosen physically outside the other packet. -/
private theorem invoice_outsider_pair
    {v : Valuation} {e h g : Good} {o : Agent} {W : Finset Good}
    (hn : Nonnegative v) (ho : SecondFavorite v e o g) (hhg : h ≠ g)
    (hW : W ⊆ threeOnePure e h g) {u : Good}
    (hu : u ∈ threeOnePure e h g) (huW : u ∉ W) :
    {g,u} ⊆ thresholdResidue e h ∧
    Disjoint W {g,u} ∧
    ({g,u} : Finset Good).card = 2 ∧
    localFloor v e o ≤ value v o {g,u} := by
  have huFacts : u ≠ e ∧ u ≠ h ∧ u ≠ g := by
    simpa [threeOnePure] using hu
  have havoid := invoice_pure_avoids hW
  have hsub : ({g,u} : Finset Good) ⊆ thresholdResidue e h := by
    intro x hx
    rcases Finset.mem_insert.mp hx with hx | hx
    · subst x
      exact (mem_thresholdResidue e h g).mpr ⟨ho.1, hhg.symm⟩
    · have hxu : x = u := Finset.mem_singleton.mp hx
      subst x
      exact (mem_thresholdResidue e h u).mpr ⟨huFacts.1, huFacts.2.1⟩
  have hdis : Disjoint W ({g,u} : Finset Good) := by
    apply Finset.disjoint_left.mpr
    intro x hxW hx
    rcases Finset.mem_insert.mp hx with hx | hx
    · exact havoid.2.2 (hx ▸ hxW)
    · exact huW ((Finset.mem_singleton.mp hx) ▸ hxW)
  have hcard : ({g,u} : Finset Good).card = 2 := by
    simp [huFacts.2.2.symm]
  have hpay : localFloor v e o ≤ value v o {g,u} := by
    rw [second_price ho, value_insert v o g {u} (by simpa using huFacts.2.2.symm)]
    simp only [value, Finset.sum_singleton]
    linarith [hn o u]
  exact ⟨hsub, hdis, hcard, hpay⟩

/-- The remaining h reserve is always held by a true majority row. -/
private theorem invoice_entry_of_packets
    {v : Valuation} {e h : Good} {o a b : Agent} {P Q : Finset Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e)
    (hm : ∀ i, i ≠ o → SecondFavorite v e i h)
    (hab : a ≠ b)
    (hP : P ⊆ thresholdResidue e h) (hQ : Q ⊆ thresholdResidue e h)
    (hdis : Disjoint P Q) (hsizeP : P.card = 2 ∨ P.card = 3)
    (hsizeQ : Q.card = 2)
    (hpayP : localFloor v e a ≤ value v a P)
    (hpayQ : localFloor v e b ≤ value v b Q)
    (hheads : ∀ i, i ≠ a → HeadBound v i P (localFloor v e i)) :
    LocalEntry v e (localFloor v e) := by
  obtain ⟨c, d, hac, had, hbc, hbd, hcd, hdo, _⟩ :=
    exists_threshold_reserve_roles a b o hab
  exact local_entry_of_two_paid_packets hn he hab had hbd hP hQ hdis
    hsizeP hsizeQ hpayP hpayQ (hm d hdo) hheads

/-- Every no-entry invoice in Section D follows from a concrete local
seven/eight construction. No global e-pair cap is assumed. -/
theorem three_one_invoices_of_no_entry
    {v : Valuation} {e h g : Good} {o : Agent}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e)
    (hhg : h ≠ g)
    (hm : ∀ i, i ≠ o → SecondFavorite v e i h)
    (ho : SecondFavorite v e o g)
    (hNo : ¬ LocalEntry v e (localFloor v e)) :
    ThreeOneNoEntryInvoices v e h g o := by
  classical
  have hpair : ∀ i, i ≠ o → ∀ W, W ⊆ threeOnePure e h g →
      W.card = 2 → value v i W < v i h := by
    intro i hi W hW hsize
    by_contra hfail
    have hweak : v i h ≤ value v i W := le_of_not_gt hfail
    obtain ⟨u, hu, huW⟩ := invoice_spare (hm i hi).1.symm ho.1.symm
      hhg hW (by omega)
    obtain ⟨hQ, hd, hQsize, hQpay⟩ :=
      invoice_outsider_pair hn ho hhg hW hu huW
    apply hNo
    apply invoice_entry_of_packets hn he hm hi
      (fun x hx => invoice_pure_subset_residue e h g (hW hx))
      hQ hd (Or.inl hsize) hQsize
      (by rw [second_price (hm i hi)]; exact hweak) hQpay
    intro j _
    exact pure_pair_head_le hn j W (invoice_pure_avoids hW).1
      (by omega)
  refine ⟨hpair, ?_, ?_⟩
  · intro W hW hsize hweak i hi P hP hPsize hdis
    by_contra hfail
    have hPweak : v i h ≤ value v i P := le_of_not_gt hfail
    apply hNo
    apply invoice_entry_of_packets hn he hm hi.symm
      (fun x hx => invoice_pure_subset_residue e h g (hW hx))
      hP hdis hsize hPsize
      (by rw [second_price ho]; exact hweak)
      (by rw [second_price (hm i hi)]; exact hPweak)
    intro j hj a ha
    rcases hsize with hsize | hsize
    · exact pure_pair_head_le hn j W (invoice_pure_avoids hW).1
        (by omega) a ha
    · have hhead : W.erase a ⊆ threeOnePure e h g :=
        fun x hx => hW (Finset.mem_of_mem_erase hx)
      have hcard : (W.erase a).card = 2 := by
        rw [Finset.card_erase_of_mem ha, hsize]
      rw [second_price (hm j hj)]
      exact (hpair j hj (W.erase a) hhead hcard).le
  · intro hOutPair i hi W hW hsize
    by_contra hfail
    have hweak : v i h ≤ value v i W := le_of_not_gt hfail
    obtain ⟨u, hu, huW⟩ := invoice_spare (hm i hi).1.symm ho.1.symm
      hhg hW (by omega)
    obtain ⟨hQ, hd, hQsize, hQpay⟩ :=
      invoice_outsider_pair hn ho hhg hW hu huW
    apply hNo
    apply invoice_entry_of_packets hn he hm hi
      (fun x hx => invoice_pure_subset_residue e h g (hW hx))
      hQ hd (Or.inr hsize) hQsize
      (by rw [second_price (hm i hi)]; exact hweak) hQpay
    intro j _ a ha
    have hhead : W.erase a ⊆ threeOnePure e h g :=
      fun x hx => hW (Finset.mem_of_mem_erase hx)
    have hcard : (W.erase a).card = 2 := by
      rw [Finset.card_erase_of_mem ha, hsize]
    by_cases hjo : j = o
    · subst j
      rw [second_price ho]
      exact (hOutPair (W.erase a) hhead hcard).le
    · rw [second_price (hm j hjo)]
      exact (hpair j hjo (W.erase a) hhead hcard).le

end Pro4AllShared
