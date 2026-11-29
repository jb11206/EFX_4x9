import Pro4AllShared.Basic
import Pro4AllShared.Threshold
import EFXFourThird.ScalarStock

/-!
# Strict native scalar cuts and physical threshold layouts

UNCHECKED SOURCE. Lean 4.36.0 and the pinned Mathlib commit are required.
The scalar selector is the checkpoint's own floor-constrained scalar lemma.
The reserve custody always assigns h to an actual majority row.
-/

namespace Pro4AllShared

open EFXFourThird EFXThirdMethod.Foundation

theorem threshold_stock_card {L S T : Finset Good}
    (stock : ScalarStock L S T) : S.card + T.card = L.card := by
  rw [← Finset.card_union_of_disjoint stock.disjoint, stock.union_eq]

theorem threshold_complement_stock {L S : Finset Good} (hS : S ⊆ L) :
    ScalarStock L (L \ S) S := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro g hg hs
    exact (Finset.mem_sdiff.mp hg).2 hs
  · ext g
    by_cases hg : g ∈ S
    · simp [hg, hS hg]
    · simp [hg]

/-- Any two disjoint strict native banks at one cutter give a scalar cut
whose two whole receipts remain strictly above the original floor. -/
theorem threshold_native_scalar
    {v : Valuation} {f : Agent → ℝ} {L : Finset Good}
    {a : Agent} {P Q : Finset Good}
    (hn : Nonnegative v) (banks : PaidBanks v f L a a P Q) :
    ∃ S T : Finset Good, ScalarStock L S T ∧
      StrictPaid v f a S ∧ StrictPaid v f a T ∧ ScalarIsEFX v a S T := by
  classical
  let q := min (value v a P) (value v a Q)
  have hq : f a < q := lt_min banks.2.2.2.1 banks.2.2.2.2
  have hPcomp : P ⊆ L \ Q := by
    intro g hg
    exact Finset.mem_sdiff.mpr
      ⟨banks.1 hg, Finset.disjoint_left.mp banks.2.2.1 hg⟩
  have hqA : q ≤ value v a (L \ Q) :=
    (min_le_left _ _).trans (value_mono_nonnegative hn a hPcomp)
  have hqB : q ≤ value v a Q := min_le_right _ _
  have cap : ∀ U : Finset Good, U ⊆ L → U.card ≤ 0 →
      ∀ t ∈ U, value v a (U.erase t) ≤ q := by
    intro U _ hUc t ht
    have hU : U = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [hU] at ht
  obtain ⟨S, T, stock, _, _, hS, hT, scalar⟩ :=
    exists_scalar_cut_with_floor_and_width hn a L 0 q cap
      ⟨L \ Q, Q, threshold_complement_stock banks.2.1,
        Nat.zero_le _, Nat.zero_le _, hqA, hqB⟩
  exact ⟨S, T, stock, hq.trans_le hS, hq.trans_le hT, scalar⟩

theorem threshold_scalar_cut_exists
    (v : Valuation) (hn : Nonnegative v) (a : Agent) (L : Finset Good) :
    ∃ S T : Finset Good, ScalarStock L S T ∧ ScalarIsEFX v a S T := by
  obtain ⟨S, T, cut, _⟩ := exists_scalar_cut v hn a L
  exact ⟨S, T, ⟨cut.1, cut.2.1⟩, cut.2.2⟩

/-- Two active packets, bare e, and h with at most one physical refund.
The active receipts need their floors only when that refund is present. -/
theorem threshold_two_packets_complete
    {v : Valuation} {e h : Good} {o : Agent} {f : Agent → ℝ}
    (ctx : AsymmetricContext v e h o f)
    {a b : Agent} {S T : Finset Good}
    (hab : a ≠ b)
    (hS : S ⊆ thresholdResidue e h) (hT : T ⊆ thresholdResidue e h)
    (hST : Disjoint S T)
    (hrem : (thresholdResidue e h \ (S ∪ T)).card ≤ 1)
    (hfee : (thresholdResidue e h \ (S ∪ T)).Nonempty →
      f a ≤ value v a S ∧ f b ≤ value v b T)
    (ha : HeadBound v a T (value v a S))
    (hb : HeadBound v b S (value v b T))
    (guards : ∀ i, i ≠ a → i ≠ b →
      HeadBound v i S (f i) ∧ HeadBound v i T (f i)) :
    HasCompleteEFX v := by
  classical
  obtain ⟨c, d, hac, had, hbc, hbd, hcd, hdo, cover⟩ :=
    exists_threshold_reserve_roles a b o hab
  let R := thresholdResidue e h \ (S ∪ T)
  let X := thresholdBankAllocation a b c S T R e h
  have hXa : X a = S := by simp [X, thresholdBankAllocation]
  have hXb : X b = T := by simp [X, thresholdBankAllocation, hab.symm]
  have hXc : X c = {e} := by
    simp [X, thresholdBankAllocation, hac.symm, hbc.symm]
  have hXd : X d = insert h R := by
    simp [X, thresholdBankAllocation, had.symm, hbd.symm, hcd.symm]
  have hR : R ⊆ thresholdResidue e h :=
    fun g hg => (Finset.mem_sdiff.mp hg).1
  have heS : e ∉ S := by
    intro hg
    exact ((mem_thresholdResidue e h e).mp (hS hg)).1 rfl
  have hhS : h ∉ S := by
    intro hg
    exact ((mem_thresholdResidue e h h).mp (hS hg)).2 rfl
  have heT : e ∉ T := by
    intro hg
    exact ((mem_thresholdResidue e h e).mp (hT hg)).1 rfl
  have hhT : h ∉ T := by
    intro hg
    exact ((mem_thresholdResidue e h h).mp (hT hg)).2 rfl
  have heR : e ∉ R := by
    intro hg
    exact ((mem_thresholdResidue e h e).mp (hR hg)).1 rfl
  have hhR : h ∉ R := by
    intro hg
    exact ((mem_thresholdResidue e h h).mp (hR hg)).2 rfl
  have hSR : Disjoint S R := by
    apply Finset.disjoint_left.mpr
    intro g hg hgr
    exact (Finset.mem_sdiff.mp hgr).2 (Finset.mem_union.mpr (Or.inl hg))
  have hTR : Disjoint T R := by
    apply Finset.disjoint_left.mpr
    intro g hg hgr
    exact (Finset.mem_sdiff.mp hgr).2 (Finset.mem_union.mpr (Or.inr hg))
  have hSH : Disjoint S (insert h R) := by
    apply Finset.disjoint_left.mpr
    intro g hg hgr
    rcases Finset.mem_insert.mp hgr with hgh | hgr
    · exact hhS (hgh ▸ hg)
    · exact Finset.disjoint_left.mp hSR hg hgr
  have hTH : Disjoint T (insert h R) := by
    apply Finset.disjoint_left.mpr
    intro g hg hgr
    rcases Finset.mem_insert.mp hgr with hgh | hgr
    · exact hhT (hgh ▸ hg)
    · exact Finset.disjoint_left.mp hTR hg hgr
  have hSE : Disjoint S ({e} : Finset Good) := by simpa using heS
  have hTE : Disjoint T ({e} : Finset Good) := by simpa using heT
  have hEH : Disjoint ({e} : Finset Good) (insert h R) := by
    simp [ctx.distinct, heR]
  have hdisjoint : ∀ i j : Agent, i ≠ j → Disjoint (X i) (X j) := by
    intro i j hij
    rcases cover i with rfl | rfl | rfl | rfl <;>
      rcases cover j with rfl | rfl | rfl | rfl <;>
      simp_all only [hXa, hXb, hXc, hXd, ne_eq, not_true_eq_false,
        hST, hST.symm, hSE, hSE.symm, hSH, hSH.symm,
        hTE, hTE.symm, hTH, hTH.symm, hEH, hEH.symm]
  have howner : ∀ g : Good, ∃ i : Agent, g ∈ X i := by
    intro g
    by_cases hge : g = e
    · exact ⟨c, by simp [hXc, hge]⟩
    by_cases hgh : g = h
    · exact ⟨d, by simp [hXd, hgh]⟩
    by_cases hgS : g ∈ S
    · exact ⟨a, by simpa [hXa] using hgS⟩
    by_cases hgT : g ∈ T
    · exact ⟨b, by simpa [hXb] using hgT⟩
    have hgR : g ∈ R := by
      simp [R, thresholdResidue, hge, hgh, hgS, hgT]
    exact ⟨d, by simp [hXd, hgR]⟩
  have hcomplete : Complete X := complete_of_disjoint_cover hdisjoint howner
  have hguardFloor : ∀ i, i ≠ a → i ≠ b → f i ≤ value v i (X i) := by
    intro i hia hib
    rcases cover i with rfl | rfl | rfl | rfl
    · exact False.elim (hia rfl)
    · exact False.elim (hib rfl)
    · simpa [hXc, value] using ctx.floor_below_e i
    · rw [hXd, value_insert v i h R hhR, ctx.majority i hdo]
      exact le_add_of_nonneg_right (value_nonnegative v ctx.nonnegative i R)
  have hHcard : (insert h R).card ≤ 2 := by
    rw [Finset.card_insert_of_notMem hhR]
    change R.card ≤ 1 at hrem
    omega
  have heH : e ∉ insert h R := by simp [ctx.distinct, heR]
  have hHcap (i : Agent) : HeadBound v i (insert h R) (f i) :=
    threshold_small_head ctx i (insert h R) heH hHcard
  have hactiveH (i : Agent) (U : Finset Good)
      (budget : R.Nonempty → f i ≤ value v i U) :
      HeadBound v i (insert h R) (value v i U) := by
    by_cases hRn : R.Nonempty
    · intro t ht
      exact (hHcap i t ht).trans (budget hRn)
    · have hRe : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hRn
      intro t ht
      have hth : t = h := by simpa [hRe] using ht
      subst t
      simpa [hRe] using value_nonnegative v ctx.nonnegative i U
  have hPhead (i : Agent) (hia : i ≠ a) :
      HeadBound v i S (value v i (X i)) := by
    by_cases hib : i = b
    · subst i
      rw [hXb]
      exact hb
    · intro t ht
      exact ((guards i hia hib).1 t ht).trans (hguardFloor i hia hib)
  have hQhead (i : Agent) (hib : i ≠ b) :
      HeadBound v i T (value v i (X i)) := by
    by_cases hia : i = a
    · subst i
      rw [hXa]
      exact ha
    · intro t ht
      exact ((guards i hia hib).2 t ht).trans (hguardFloor i hia hib)
  have hHhead (i : Agent) :
      HeadBound v i (insert h R) (value v i (X i)) := by
    by_cases hia : i = a
    · subst i
      rw [hXa]
      exact hactiveH a S (fun hr => (hfee hr).1)
    by_cases hib : i = b
    · subst i
      rw [hXb]
      exact hactiveH b T (fun hr => (hfee hr).2)
    · intro t ht
      exact (hHcap i t ht).trans (hguardFloor i hia hib)
  refine ⟨X, hcomplete, ?_⟩
  intro i j t ht
  by_cases hij : i = j
  · subst j
    exact value_erase_le v ctx.nonnegative i (X i) t ht
  rcases cover j with rfl | rfl | rfl | rfl
  · rw [hXa] at ht ⊢
    exact hPhead i hij t ht
  · rw [hXb] at ht ⊢
    exact hQhead i hij t ht
  · rw [hXc] at ht ⊢
    have hte : t = e := Finset.mem_singleton.mp ht
    subst t
    simpa using value_nonnegative v ctx.nonnegative i (X i)
  · rw [hXd] at ht ⊢
    exact hHhead i t ht

/-- The ordinary scalar/chooser layout: both reserve bundles are bare,
so neither active row needs an additional floor assumption. -/
theorem threshold_two_active_complete
    {v : Valuation} {e h : Good} {o : Agent} {f : Agent → ℝ}
    (ctx : AsymmetricContext v e h o f)
    {a b : Agent} {S T : Finset Good}
    (hab : a ≠ b) (stock : ScalarStock (thresholdResidue e h) S T)
    (ha : HeadBound v a T (value v a S))
    (hb : HeadBound v b S (value v b T))
    (guards : ∀ i, i ≠ a → i ≠ b →
      HeadBound v i S (f i) ∧ HeadBound v i T (f i)) :
    HasCompleteEFX v := by
  have hR : thresholdResidue e h \ (S ∪ T) = ∅ := by
    simp [stock.union_eq]
  apply threshold_two_packets_complete ctx hab stock.left_subset stock.right_subset
    stock.disjoint (by simp [hR]) ?_ ha hb guards
  intro hr
  simp [hR] at hr

/-- The same physical layout with a possible one-good h refund, when both
active rows already pay their local floors. -/
theorem threshold_paid_two_packets_complete
    {v : Valuation} {e h : Good} {o : Agent} {f : Agent → ℝ}
    (ctx : AsymmetricContext v e h o f)
    {a b : Agent} {S T : Finset Good}
    (hab : a ≠ b)
    (hS : S ⊆ thresholdResidue e h) (hT : T ⊆ thresholdResidue e h)
    (hST : Disjoint S T)
    (hrem : (thresholdResidue e h \ (S ∪ T)).card ≤ 1)
    (hfa : f a ≤ value v a S) (hfb : f b ≤ value v b T)
    (ha : HeadBound v a T (value v a S))
    (hb : HeadBound v b S (value v b T))
    (guards : ∀ i, i ≠ a → i ≠ b →
      HeadBound v i S (f i) ∧ HeadBound v i T (f i)) :
    HasCompleteEFX v :=
  threshold_two_packets_complete ctx hab hS hT hST hrem
    (fun _ => ⟨hfa, hfb⟩) ha hb guards

theorem threshold_scalar_chooser_complete
    {v : Valuation} {e h : Good} {o : Agent} {f : Agent → ℝ}
    (ctx : AsymmetricContext v e h o f)
    {a b : Agent} {S T : Finset Good}
    (hab : a ≠ b) (stock : ScalarStock (thresholdResidue e h) S T)
    (scalar : ScalarIsEFX v a S T)
    (guards : ∀ i, i ≠ a → i ≠ b →
      HeadBound v i S (f i) ∧ HeadBound v i T (f i)) :
    HasCompleteEFX v := by
  rcases le_total (value v b S) (value v b T) with h | h
  · apply threshold_two_active_complete ctx hab stock scalar.2 ?_ guards
    intro t ht
    exact (value_erase_le v ctx.nonnegative b S t ht).trans h
  · apply threshold_two_active_complete ctx hab stock.symm scalar.1 ?_ ?_
    · intro t ht
      exact (value_erase_le v ctx.nonnegative b T t ht).trans h
    · intro i hia hib
      exact ⟨(guards i hia hib).2, (guards i hia hib).1⟩

end Pro4AllShared

