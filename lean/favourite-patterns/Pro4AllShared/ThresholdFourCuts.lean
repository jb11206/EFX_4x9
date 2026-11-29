import Pro4AllShared.ThresholdFourLayouts

/-!
# Actual paid heads in the anchored same-four scalar cut

The short side is a pair or triple. A paid long head is spent as its
actual physical set. Every unused pure mark is the single refund in the
six-good layout, including when that mark has price zero.
                 
-/

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

theorem same4_three_four_complete
    {v : Valuation} {e h : Good} {o A : Agent} {f : Agent → ℝ}
    (ctx : AsymmetricContext v e h o f)
    (hcross : ∀ i j U V, PaidBanks v f (thresholdResidue e h) i j U V →
      U.card = 2 → V.card = 2 → i = j)
    {P Q S T : Finset Good}
    (hb : PaidBanks v f (thresholdResidue e h) A A P Q)
    (hP : P.card = 2) (hQ : Q.card = 2)
    (stock : ScalarStock (thresholdResidue e h) S T)
    (hPS : P ⊆ S)
    (hSR : S ⊆ P ∪ (thresholdResidue e h \ (P ∪ Q)))
    (hTR : T ⊆ Q ∪ (thresholdResidue e h \ (P ∪ Q)))
    (scalar : ScalarIsEFX v A S T)
    (hS : S.card = 3) (hT : T.card = 4) : HasCompleteEFX v := by
  classical
  have hExtS : ∀ j, j ≠ A → HeadBound v j S (f j) :=
    fun j hjA => same4_one_bank_small_heads ctx hcross hb hQ hjA hSR (by omega)
  by_cases hExtT : ∀ j, j ≠ A → HeadBound v j T (f j)
  · have hex : ∃ b : Agent, b ≠ A := by
      by_cases hA0 : A = 0
      · subst A
        exact ⟨1, by decide⟩
      · exact ⟨0, Ne.symm hA0⟩
    obtain ⟨b, hbA⟩ := hex
    exact threshold_scalar_chooser_complete ctx hbA.symm stock scalar
      (fun j hjA _ => ⟨hExtS j hjA, hExtT j hjA⟩)
  · have hex : ∃ i, i ≠ A ∧ ¬ HeadBound v i T (f i) := by
      by_contra hnone
      apply hExtT
      intro i hiA
      by_contra hbad
      exact hnone ⟨i, hiA, hbad⟩
    obtain ⟨i, hiA, hbad⟩ := hex
    obtain ⟨x, hx, hpaid⟩ := (not_headBound_iff v i T (f i)).mp hbad
    have hW : (T.erase x).card = 3 := by rw [Finset.card_erase_of_mem hx, hT]
    have hWL : T.erase x ⊆ thresholdResidue e h :=
      fun z hz => stock.right_subset (Finset.mem_of_mem_erase hz)
    have hd : Disjoint S (T.erase x) := by
      apply Finset.disjoint_left.mpr
      intro z hzS hzW
      exact Finset.disjoint_left.mp stock.disjoint hzS (Finset.mem_of_mem_erase hzW)
    have hExtW : ∀ j, j ≠ A → HeadBound v j (T.erase x) (f j) := by
      intro j hjA
      apply same4_one_bank_small_heads ctx hcross (paidBanks_swap hb) hP hjA
      · intro z hz
        simpa [Finset.union_comm] using hTR (Finset.mem_of_mem_erase hz)
      · omega
    have hpaidA : f A ≤ value v A S :=
      (show f A < value v A P from hb.2.2.2.1).le.trans
        (value_mono_nonnegative ctx.nonnegative A hPS)
    exact same4_finish_six ctx hiA stock.left_subset hWL hd (by omega)
      hpaidA hpaid.le
      (threshold_headBound_of_subset ctx.nonnegative A
        (fun z hz => Finset.mem_of_mem_erase hz) scalar.2) hExtS hExtW

/-- A paid triple touching the retained long bank leaves an actual spare
for the short native pair. Both resulting triples are guarded by the
one-bank pair cap. -/
theorem same4_mixed_triple_complete
    {v : Valuation} {e h : Good} {o A i : Agent} {f : Agent → ℝ}
    (ctx : AsymmetricContext v e h o f)
    (hcross : ∀ i j U V, PaidBanks v f (thresholdResidue e h) i j U V →
      U.card = 2 → V.card = 2 → i = j)
    {P Q T X : Finset Good}
    (hb : PaidBanks v f (thresholdResidue e h) A A P Q)
    (hP : P.card = 2) (hQ : Q.card = 2)
    (stock : ScalarStock (thresholdResidue e h) P T)
    (hTeq : T = Q ∪ (thresholdResidue e h \ (P ∪ Q)))
    (scalar : ScalarIsEFX v A P T)
    (hiA : i ≠ A) (hXT : X ⊆ T) (hX : X.card = 3)
    (hpaidX : StrictPaid v f i X) (htouch : ∃ q ∈ X, q ∈ Q) :
    HasCompleteEFX v := by
  classical
  let R := thresholdResidue e h \ (P ∪ Q)
  have hR : R.card = 3 := same4_spare_card ctx.distinct hb.1 hb.2.1 hb.2.2.1 hP hQ
  have hRL : R ⊆ thresholdResidue e h := fun z hz => (Finset.mem_sdiff.mp hz).1
  have hQR : Disjoint Q R := by
    apply Finset.disjoint_left.mpr
    intro z hq hr
    exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_union.mpr (Or.inr hq))
  have hex : ∃ u, u ∈ R ∧ u ∉ X := by
    by_contra hnone
    have hRX : R ⊆ X := by
      intro u hu
      by_contra huX
      exact hnone ⟨u, hu, huX⟩
    have hRXeq : R = X := Finset.eq_of_subset_of_card_le hRX (by omega)
    obtain ⟨q, hqX, hqQ⟩ := htouch
    exact Finset.disjoint_left.mp hQR hqQ (hRXeq.symm ▸ hqX)
  obtain ⟨u, huR, huX⟩ := hex
  have huP : u ∉ P := by
    intro huP
    exact (Finset.mem_sdiff.mp huR).2 (Finset.mem_union.mpr (Or.inl huP))
  have hnewL : insert u P ⊆ thresholdResidue e h := by
    intro z hz
    rcases Finset.mem_insert.mp hz with hzu | hzP
    · exact hzu.symm ▸ hRL huR
    · exact hb.1 hzP
  have hnewR : insert u P ⊆ P ∪ R := by
    intro z hz
    rcases Finset.mem_insert.mp hz with hzu | hzP
    · exact Finset.mem_union.mpr (Or.inr (hzu.symm ▸ huR))
    · exact Finset.mem_union.mpr (Or.inl hzP)
  have hnewC : (insert u P).card = 3 := by rw [Finset.card_insert_of_notMem huP, hP]
  have hd : Disjoint (insert u P) X := by
    apply Finset.disjoint_left.mpr
    intro z hz hzX
    rcases Finset.mem_insert.mp hz with hzu | hzP
    · exact huX (hzu ▸ hzX)
    · exact Finset.disjoint_left.mp stock.disjoint hzP (hXT hzX)
  have hExtNew : ∀ j, j ≠ A → HeadBound v j (insert u P) (f j) := by
    intro j hjA
    exact same4_one_bank_small_heads ctx hcross hb hQ hjA hnewR (by omega)
  have hExtX : ∀ j, j ≠ A → HeadBound v j X (f j) := by
    intro j hjA
    apply same4_one_bank_small_heads ctx hcross (paidBanks_swap hb) hP hjA
    · simpa [hTeq, Finset.union_comm] using hXT
    · omega
  have hmono : value v A P ≤ value v A (insert u P) :=
    value_mono_nonnegative ctx.nonnegative A (Finset.subset_insert u P)
  have hAX : HeadBound v A X (value v A P) :=
    threshold_headBound_of_subset ctx.nonnegative A hXT scalar.2
  exact same4_finish_six ctx hiA hnewL (fun z hz => stock.right_subset (hXT hz))
    hd (by omega) ((show f A < value v A P from hb.2.2.2.1).le.trans hmono)
    (show f i < value v i X from hpaidX).le
    (fun z hz => (hAX z hz).trans hmono) hExtNew hExtX

/-- Full pair/five side of the anchored scalar case: mixed paid triple,
paid spare triple, and the remaining four-good physical head. -/
theorem same4_two_five_complete
    {v : Valuation} {e h : Good} {o A : Agent} {f : Agent → ℝ}
    (ctx : AsymmetricContext v e h o f)
    (hcross : ∀ i j U V, PaidBanks v f (thresholdResidue e h) i j U V →
      U.card = 2 → V.card = 2 → i = j)
    {P Q T : Finset Good}
    (hb : PaidBanks v f (thresholdResidue e h) A A P Q)
    (hP : P.card = 2) (hQ : Q.card = 2)
    (hdom : ∀ x ∈ P ∪ Q, ∀ z ∈ thresholdResidue e h \ (P ∪ Q), v A z ≤ v A x)
    (stock : ScalarStock (thresholdResidue e h) P T)
    (hTeq : T = Q ∪ (thresholdResidue e h \ (P ∪ Q)))
    (scalar : ScalarIsEFX v A P T) (hT : T.card = 5) :
    HasCompleteEFX v := by
  classical
  let R := thresholdResidue e h \ (P ∪ Q)
  have hR : R.card = 3 := same4_spare_card ctx.distinct hb.1 hb.2.1 hb.2.2.1 hP hQ
  have hRT : R ⊆ T := by
    intro z hz
    rw [hTeq]
    exact Finset.mem_union.mpr (Or.inr hz)
  have hExtP : ∀ j, j ≠ A → HeadBound v j P (f j) := by
    intro j hjA
    exact same4_one_bank_small_heads ctx hcross hb hQ hjA
      Finset.subset_union_left (by omega)
  by_cases hmix : ∃ i X, i ≠ A ∧ X ⊆ T ∧ X.card = 3 ∧
      StrictPaid v f i X ∧ ∃ q ∈ X, q ∈ Q
  · obtain ⟨i, X, hiA, hXT, hX, hpaidX, htouch⟩ := hmix
    exact same4_mixed_triple_complete ctx hcross hb hP hQ stock hTeq scalar
      hiA hXT hX hpaidX htouch
  by_cases hspare : ∃ i, i ≠ A ∧ StrictPaid v f i R
  · obtain ⟨i, hiA, hpaidR⟩ := hspare
    exact same4_paid_spare_triple_complete ctx hcross hb hP hQ hdom hiA hpaidR
      (threshold_headBound_of_subset ctx.nonnegative A hRT scalar.2)
  have htriples : ∀ i, i ≠ A → ∀ X, X ⊆ T → X.card = 3 → value v i X ≤ f i := by
    intro i hiA X hXT hX
    by_contra hbad
    have hpaidX : StrictPaid v f i X := lt_of_not_ge hbad
    have hnoQ : ∀ q ∈ X, q ∉ Q := by
      intro q hqX hqQ
      exact hmix ⟨i, X, hiA, hXT, hX, hpaidX, q, hqX, hqQ⟩
    have hXR : X ⊆ R := by
      intro z hz
      have ht := hXT hz
      rw [hTeq] at ht
      exact (Finset.mem_union.mp ht).resolve_left (hnoQ z hz)
    have hXR_eq : X = R := Finset.eq_of_subset_of_card_le hXR (by omega)
    exact hspare ⟨i, hiA, hXR_eq ▸ hpaidX⟩
  by_cases hExtT : ∀ i, i ≠ A → HeadBound v i T (f i)
  · have hex : ∃ b : Agent, b ≠ A := by
      by_cases hA0 : A = 0
      · subst A
        exact ⟨1, by decide⟩
      · exact ⟨0, Ne.symm hA0⟩
    obtain ⟨b, hbA⟩ := hex
    exact threshold_scalar_chooser_complete ctx hbA.symm stock scalar
      (fun i hiA _ => ⟨hExtP i hiA, hExtT i hiA⟩)
  · have hex : ∃ i, i ≠ A ∧ ¬ HeadBound v i T (f i) := by
      by_contra hnone
      apply hExtT
      intro i hiA
      by_contra hbad
      exact hnone ⟨i, hiA, hbad⟩
    obtain ⟨i, hiA, hbad⟩ := hex
    obtain ⟨x, hx, hpaid⟩ := (not_headBound_iff v i T (f i)).mp hbad
    have hW : (T.erase x).card = 4 := by rw [Finset.card_erase_of_mem hx, hT]
    have hWL : T.erase x ⊆ thresholdResidue e h :=
      fun z hz => stock.right_subset (Finset.mem_of_mem_erase hz)
    have hd : Disjoint P (T.erase x) := by
      apply Finset.disjoint_left.mpr
      intro z hzP hzW
      exact Finset.disjoint_left.mp stock.disjoint hzP (Finset.mem_of_mem_erase hzW)
    have hExtW : ∀ j, j ≠ A → HeadBound v j (T.erase x) (f j) := by
      intro j hjA z hz
      apply htriples j hjA ((T.erase x).erase z)
        (fun u hu => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu))
      rw [Finset.card_erase_of_mem hz, hW]
    exact same4_finish_six ctx hiA hb.1 hWL hd (by omega)
      (show f A < value v A P from hb.2.2.2.1).le hpaid.le
      (threshold_headBound_of_subset ctx.nonnegative A
        (fun z hz => Finset.mem_of_mem_erase hz) scalar.2) hExtP hExtW

end Pro4AllShared

