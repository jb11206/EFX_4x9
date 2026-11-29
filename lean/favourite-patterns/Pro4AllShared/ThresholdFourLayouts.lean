import Pro4AllShared.ThresholdFourScalar
import Pro4AllShared.ThresholdFive

/-!
# Literal layouts and the two-column terminal in the same-four case
UNCHECKED SOURCE; every budget quantifies over the deleted physical good.
-/

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

theorem same4_spare_card
    {e h : Good} {P Q : Finset Good} (heh : e ≠ h)
    (hP : P ⊆ thresholdResidue e h) (hQ : Q ⊆ thresholdResidue e h)
    (hd : Disjoint P Q) (hcP : P.card = 2) (hcQ : Q.card = 2) :
    (thresholdResidue e h \ (P ∪ Q)).card = 3 := by
  have hsub : P ∪ Q ⊆ thresholdResidue e h := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact hP hz
    · exact hQ hz
  rw [Finset.card_sdiff_of_subset hsub, thresholdResidue_card heh,
    Finset.card_union_of_disjoint hd, hcP, hcQ]

theorem same4_one_bank_small_heads
    {v : Valuation} {e h : Good} {o A i : Agent} {f : Agent → ℝ}
    (ctx : AsymmetricContext v e h o f)
    (hcross : ∀ i j U V, PaidBanks v f (thresholdResidue e h) i j U V →
      U.card = 2 → V.card = 2 → i = j)
    {P Q S : Finset Good}
    (hb : PaidBanks v f (thresholdResidue e h) A A P Q) (hQ : Q.card = 2)
    (hiA : i ≠ A) (hS : S ⊆ P ∪ (thresholdResidue e h \ (P ∪ Q)))
    (hc : S.card ≤ 3) : HeadBound v i S (f i) := by
  have hSL : S ⊆ thresholdResidue e h := by
    intro z hz
    rcases Finset.mem_union.mp (hS hz) with hp | hr
    · exact hb.1 hp
    · exact (Finset.mem_sdiff.mp hr).1
  have heS : e ∉ S := fun hz => ((mem_thresholdResidue e h e).mp (hSL hz)).1 rfl
  by_cases hsmall : S.card ≤ 2
  · exact threshold_small_head ctx i S heS hsmall
  · have hthree : S.card = 3 := by omega
    intro z hz
    apply same4_one_bank_pair_cap hcross hb hQ hiA
      (fun t ht => hS (Finset.mem_of_mem_erase ht))
    rw [Finset.card_erase_of_mem hz, hthree]

theorem same4_finish_six
    {v : Valuation} {e h : Good} {o A i : Agent} {f : Agent → ℝ}
    (ctx : AsymmetricContext v e h o f) (hiA : i ≠ A)
    {S T : Finset Good}
    (hS : S ⊆ thresholdResidue e h) (hT : T ⊆ thresholdResidue e h)
    (hd : Disjoint S T) (hc : S.card + T.card = 6)
    (hpaidA : f A ≤ value v A S) (hpaidI : f i ≤ value v i T)
    (hA : HeadBound v A T (value v A S))
    (hExtS : ∀ j, j ≠ A → HeadBound v j S (f j))
    (hExtT : ∀ j, j ≠ A → HeadBound v j T (f j)) :
    HasCompleteEFX v := by
  have hsub : S ∪ T ⊆ thresholdResidue e h := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact hS hz
    · exact hT hz
  have hrem : (thresholdResidue e h \ (S ∪ T)).card ≤ 1 := by
    rw [Finset.card_sdiff_of_subset hsub, thresholdResidue_card ctx.distinct,
      Finset.card_union_of_disjoint hd, hc]
  apply threshold_paid_two_packets_complete ctx hiA.symm hS hT hd hrem
    hpaidA hpaidI hA ?_ ?_
  · exact fun z hz => (hExtS i hiA z hz).trans hpaidI
  · exact fun j hjA _ => ⟨hExtS j hjA, hExtT j hjA⟩

theorem same4_capped_column_heads
    {v : Valuation} {e h : Good} {o A : Agent} {f : Agent → ℝ}
    (ctx : AsymmetricContext v e h o f)
    (hcross : ∀ i j U V, PaidBanks v f (thresholdResidue e h) i j U V →
      U.card = 2 → V.card = 2 → i = j)
    {P Q : Finset Good}
    (hb : PaidBanks v f (thresholdResidue e h) A A P Q)
    (hP : P.card = 2) (hQ : Q.card = 2) {q : Good} (hq : q ∈ Q)
    (column : ∀ i, i ≠ A → ∀ p ∈ P, value v i ({p, q} : Finset Good) ≤ f i) :
    ∀ i, i ≠ A → HeadBound v i (insert q P) (f i) := by
  intro i hiA z hz
  have hqP : q ∉ P := fun hp => Finset.disjoint_left.mp hb.2.2.1 hp hq
  by_cases hzq : z = q
  · subst z
    rw [Finset.erase_insert hqP]
    apply same4_one_bank_pair_cap hcross hb hQ hiA
    · exact Finset.subset_union_left
    · exact hP
  · have hzP : z ∈ P := (Finset.mem_insert.mp hz).resolve_left hzq
    have hcard : (P.erase z).card = 1 := by rw [Finset.card_erase_of_mem hzP, hP]
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
    have hpE : p ∈ P.erase z := by simp [hp]
    have hpP : p ∈ P := Finset.mem_of_mem_erase hpE
    have herase : (insert q P).erase z = insert q (P.erase z) := by
      ext t
      simp only [Finset.mem_erase, Finset.mem_insert]
      aesop
    rw [herase, hp]
    simpa [Finset.pair_comm] using column i hiA p hpP

theorem same4_cross_pairs_disjoint
    {P Q : Finset Good} (hd : Disjoint P Q)
    {p p' q q' : Good} (hp : p ∈ P) (hp' : p' ∈ P)
    (hq : q ∈ Q) (hq' : q' ∈ Q) (hpp : p ≠ p') (hqq : q ≠ q') :
    Disjoint ({p, q} : Finset Good) ({p', q'} : Finset Good) := by
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz hz'
  rcases hz with hz | hz <;> rcases hz' with hz' | hz'
  · exact hpp (hz.symm.trans hz')
  · exact Finset.disjoint_left.mp hd hp ((hz.symm.trans hz').symm ▸ hq')
  · exact Finset.disjoint_left.mp hd hp' ((hz'.symm.trans hz).symm ▸ hq)
  · exact hqq (hz.symm.trans hz')

/-- Two retained bank atoms dominate every actual pair head of the three
spares, including a head produced by deleting a zero-valued spare. -/
theorem same4_top_pair_buys_spare_heads
    {v : Valuation} {A : Agent} {Q R : Finset Good}
    (hQ : Q.card = 2) (hR : R.card = 3)
    (hdom : ∀ q ∈ Q, ∀ r ∈ R, v A r ≤ v A q) :
    HeadBound v A R (value v A Q) := by
  obtain ⟨q₁, q₂, hqq, hQeq⟩ := Finset.card_eq_two.mp hQ
  intro z hz
  have hc : (R.erase z).card = 2 := by rw [Finset.card_erase_of_mem hz, hR]
  obtain ⟨r₁, r₂, hrr, hReq⟩ := Finset.card_eq_two.mp hc
  have hr₁e : r₁ ∈ R.erase z := by simp [hReq]
  have hr₂e : r₂ ∈ R.erase z := by simp [hReq]
  have hr₁ : r₁ ∈ R := Finset.mem_of_mem_erase hr₁e
  have hr₂ : r₂ ∈ R := Finset.mem_of_mem_erase hr₂e
  have hq₁ : q₁ ∈ Q := by simp [hQeq]
  have hq₂ : q₂ ∈ Q := by simp [hQeq]
  have h1 := hdom q₁ hq₁ r₁ hr₁
  have h2 := hdom q₂ hq₂ r₂ hr₂
  simp only [hReq, hQeq]
  simpa [value, hrr, hqq] using add_le_add h1 h2

def CappedColumn (v : Valuation) (f : Agent → ℝ) (A : Agent)
    (P : Finset Good) (q : Good) : Prop :=
  ∀ i, i ≠ A → ∀ p ∈ P, value v i ({p, q} : Finset Good) ≤ f i

theorem uncapped_column_witness
    {v : Valuation} {f : Agent → ℝ} {A : Agent} {P : Finset Good} {q : Good}
    (hc : ¬ CappedColumn v f A P q) :
    ∃ i p, i ≠ A ∧ p ∈ P ∧ StrictPaid v f i ({p, q} : Finset Good) := by
  classical
  by_contra hnone
  apply hc
  intro i hiA p hp
  by_contra hbad
  exact hnone ⟨i, p, hiA, hp, lt_of_not_ge hbad⟩

/-- The final paid-spare-triple, two-column star case. This is a full
allocation theorem, not a callback to the threshold master. -/
theorem same4_paid_spare_triple_complete
    {v : Valuation} {e h : Good} {o A i : Agent} {f : Agent → ℝ}
    (ctx : AsymmetricContext v e h o f)
    (hcross : ∀ i j U V, PaidBanks v f (thresholdResidue e h) i j U V →
      U.card = 2 → V.card = 2 → i = j)
    {P Q : Finset Good}
    (hb : PaidBanks v f (thresholdResidue e h) A A P Q)
    (hP : P.card = 2) (hQ : Q.card = 2)
    (hdom : ∀ x ∈ P ∪ Q, ∀ z ∈ thresholdResidue e h \ (P ∪ Q), v A z ≤ v A x)
    (hiA : i ≠ A)
    (hpaidR : StrictPaid v f i (thresholdResidue e h \ (P ∪ Q)))
    (hAR : HeadBound v A (thresholdResidue e h \ (P ∪ Q)) (value v A P)) :
    HasCompleteEFX v := by
  classical
  let L := thresholdResidue e h
  let R := L \ (P ∪ Q)
  have hRc : R.card = 3 := same4_spare_card ctx.distinct hb.1 hb.2.1 hb.2.2.1 hP hQ
  have hRL : R ⊆ L := fun z hz => (Finset.mem_sdiff.mp hz).1
  have hPR : Disjoint P R := by
    apply Finset.disjoint_left.mpr
    intro z hp hr
    exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_union.mpr (Or.inl hp))
  have hQR : Disjoint Q R := by
    apply Finset.disjoint_left.mpr
    intro z hq hr
    exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_union.mpr (Or.inr hq))
  have hExtR : ∀ j, j ≠ A → HeadBound v j R (f j) := by
    intro j hjA
    apply same4_one_bank_small_heads ctx hcross hb hQ hjA
    · exact Finset.subset_union_right
    · omega
  have hAmarked : MarkedFour v f L A := ⟨P, Q, hb, hP, hQ⟩
  have pairL (p q : Good) (hp : p ∈ P) (hq : q ∈ Q) :
      ({p, q} : Finset Good) ⊆ L := by
    intro z hz
    rcases Finset.mem_insert.mp hz with hzp | hzq
    · exact hzp.symm ▸ hb.1 hp
    · exact (Finset.mem_singleton.mp hzq).symm ▸ hb.2.1 hq
  have pairCard (p q : Good) (hp : p ∈ P) (hq : q ∈ Q) :
      ({p, q} : Finset Good).card = 2 := by
    have hpq : p ≠ q := fun he => Finset.disjoint_left.mp hb.2.2.1 hp (he.symm ▸ hq)
    simp [hpq]
  have finishColumn {q : Good} (hq : q ∈ Q)
      (column : CappedColumn v f A P q) : HasCompleteEFX v := by
    have hqP : q ∉ P := fun hp => Finset.disjoint_left.mp hb.2.2.1 hp hq
    have hqR : q ∉ R := fun hr => Finset.disjoint_left.mp hQR hq hr
    have hnewL : insert q P ⊆ L := by
      intro z hz
      rcases Finset.mem_insert.mp hz with hzq | hzP
      · exact hzq.symm ▸ hb.2.1 hq
      · exact hb.1 hzP
    have hd : Disjoint (insert q P) R := by
      apply Finset.disjoint_left.mpr
      intro z hz hr
      rcases Finset.mem_insert.mp hz with hzq | hp
      · exact hqR (hzq ▸ hr)
      · exact Finset.disjoint_left.mp hPR hp hr
    have hc : (insert q P).card + R.card = 6 := by
      rw [Finset.card_insert_of_notMem hqP, hP, hRc]
    have hmono := value_mono_nonnegative ctx.nonnegative A (Finset.subset_insert q P)
    apply same4_finish_six ctx hiA hnewL hRL hd hc
      ((show f A < value v A P from hb.2.2.2.1).le.trans hmono)
      (show f i < value v i R from hpaidR).le
      (fun z hz => (hAR z hz).trans hmono)
      (same4_capped_column_heads ctx hcross hb hP hQ hq column) hExtR
  by_cases hcolumn : ∃ q ∈ Q, CappedColumn v f A P q
  · obtain ⟨q, hq, hc⟩ := hcolumn
    exact finishColumn hq hc
  obtain ⟨q₁, q₂, hqq, hQeq⟩ := Finset.card_eq_two.mp hQ
  have hq₁ : q₁ ∈ Q := by simp [hQeq]
  have hq₂ : q₂ ∈ Q := by simp [hQeq]
  have hc₁ : ¬ CappedColumn v f A P q₁ := fun hc => hcolumn ⟨q₁, hq₁, hc⟩
  have hc₂ : ¬ CappedColumn v f A P q₂ := fun hc => hcolumn ⟨q₂, hq₂, hc⟩
  obtain ⟨j, p, hjA, hp, hpaid₁⟩ := uncapped_column_witness hc₁
  obtain ⟨k, p₂, hkA, hp₂, hpaid₂⟩ := uncapped_column_witness hc₂
  have hpp : p = p₂ := by
    by_contra hne
    exact markedFour_outside_pair_intersection hcross hAmarked hjA hkA
      (pairL p q₁ hp hq₁) (pairL p₂ q₂ hp₂ hq₂)
      (pairCard p q₁ hp hq₁) (pairCard p₂ q₂ hp₂ hq₂) hpaid₁ hpaid₂
      (same4_cross_pairs_disjoint hb.2.2.1 hp hp₂ hq₁ hq₂ hne hqq)
  subst p₂
  have hPe : (P.erase p).card = 1 := by rw [Finset.card_erase_of_mem hp, hP]
  obtain ⟨p', hp'Eq⟩ := Finset.card_eq_one.mp hPe
  have hp'E : p' ∈ P.erase p := by simp [hp'Eq]
  have hp' : p' ∈ P := Finset.mem_of_mem_erase hp'E
  have hp'p : p' ≠ p := (Finset.mem_erase.mp hp'E).1
  have unused : ∀ z ∈ Q, CappedColumn v f A Q p' := by
    intro _ _
    intro l hlA q hq
    by_contra hbad
    have hpaid : StrictPaid v f l ({p', q} : Finset Good) := by
      simpa [StrictPaid, Finset.pair_comm] using (lt_of_not_ge hbad : f l < value v l ({q, p'} : Finset Good))
    have casesQ : q = q₁ ∨ q = q₂ := by simpa [hQeq] using hq
    rcases casesQ with hqEq | hqEq
    · subst q
      exact markedFour_outside_pair_intersection hcross hAmarked hlA hkA
        (pairL p' q₁ hp' hq₁) (pairL p q₂ hp hq₂)
        (pairCard p' q₁ hp' hq₁) (pairCard p q₂ hp hq₂) hpaid hpaid₂
        (same4_cross_pairs_disjoint hb.2.2.1 hp' hp hq₁ hq₂ hp'p hqq)
    · subst q
      exact markedFour_outside_pair_intersection hcross hAmarked hlA hjA
        (pairL p' q₂ hp' hq₂) (pairL p q₁ hp hq₁)
        (pairCard p' q₂ hp' hq₂) (pairCard p q₁ hp hq₁) hpaid hpaid₁
        (same4_cross_pairs_disjoint hb.2.2.1 hp' hp hq₂ hq₁ hp'p hqq.symm)
  have column' : CappedColumn v f A Q p' := unused q₁ hq₁
  have hp'Q : p' ∉ Q := Finset.disjoint_left.mp hb.2.2.1 hp'
  have hp'R : p' ∉ R := fun hr => Finset.disjoint_left.mp hPR hp' hr
  have hnewL : insert p' Q ⊆ L := by
    intro z hz
    rcases Finset.mem_insert.mp hz with hzp | hzQ
    · exact hzp.symm ▸ hb.1 hp'
    · exact hb.2.1 hzQ
  have hd : Disjoint (insert p' Q) R := by
    apply Finset.disjoint_left.mpr
    intro z hz hr
    rcases Finset.mem_insert.mp hz with hzp | hq
    · exact hp'R (hzp ▸ hr)
    · exact Finset.disjoint_left.mp hQR hq hr
  have hc : (insert p' Q).card + R.card = 6 := by
    rw [Finset.card_insert_of_notMem hp'Q, hQ, hRc]
  have hmono := value_mono_nonnegative ctx.nonnegative A (Finset.subset_insert p' Q)
  have hAQ : HeadBound v A R (value v A Q) :=
    same4_top_pair_buys_spare_heads hQ hRc
      (fun q hq z hz => hdom q (Finset.mem_union.mpr (Or.inr hq)) z hz)
  have hExtNew : ∀ l, l ≠ A → HeadBound v l (insert p' Q) (f l) :=
    same4_capped_column_heads ctx hcross (paidBanks_swap hb) hQ hP hp' column'
  exact same4_finish_six ctx hiA hnewL hRL hd hc
    ((show f A < value v A Q from hb.2.2.2.2).le.trans hmono)
    (show f i < value v i R from hpaidR).le
    (fun z hz => (hAQ z hz).trans hmono) hExtNew hExtR

end Pro4AllShared
