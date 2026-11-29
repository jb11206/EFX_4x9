import Pro4AllShared.EightNonsourceCash

namespace Pro4AllShared.NonsourceCross
open EFXFourThird EFXThirdMethod.Foundation

theorem Context.P_below_e {v f} (ctx : Context v f) :
    value v 0 ({1,2} : Finset Good) < v 0 0 := by
  simpa [StrictWholeEnvy, old, value] using ctx.pathP

theorem Context.T_above_Q {v f} (ctx : Context v f) :
    value v 1 ({3,4} : Finset Good) < value v 1 T := by
  simpa [StrictWholeEnvy, old, T] using ctx.pathQ

theorem Context.C_qx_above_e {v f} (ctx : Context v f) :
    v 2 0 < value v 2 ({3,5} : Finset Good) := by
  simpa [old, value] using ctx.cashC.2.2

theorem Context.D_px_above_T {v f} (ctx : Context v f) :
    value v 3 T < value v 3 ({1,5} : Finset Good) := by
  simpa [old, T, value] using ctx.cashD.2.2

theorem Context.T_guarded {v f} (ctx : Context v f) (i : Agent) :
    HeadBound v i T (value v i (old i)) := by
  intro a ha
  simpa [old, T] using
    ctx.maximum.state.efx i 3 a (by simpa [old, T] using ha)

theorem exists_head_gt_of_not
    {v : Valuation} {i : Agent} {S : Finset Good} {b : ℝ}
    (h : ¬ HeadBound v i S b) :
    ∃ a ∈ S, b < value v i (S.erase a) := by
  classical
  by_contra hh
  apply h
  intro a ha
  exact le_of_not_gt (fun hx => hh ⟨a, ha, hx⟩)

/-- The two physical refunds cannot themselves be a strict cash denial at
C: otherwise C takes that pair, D takes p+x, and both source paths move. -/
theorem Context.two_refunds_cap {v f} (ctx : Context v f) :
    v 2 2 + v 2 4 ≤ v 2 3 + v 2 5 := by
  classical
  by_contra! hbad
  let Y : Agent → Finset Good := ![{0}, T, {2,4}, {1,5}]
  have hstrict : ∀ i, value v i (old i) < value v i (Y i) := by
    intro i
    fin_cases i
    · simpa [old, Y, value] using ctx.P_below_e
    · simpa [old, Y] using ctx.T_above_Q
    · have hc := ctx.C_qx_above_e
      norm_num [old, Y, value] at hc ⊢
      linarith
    · simpa [old, Y, T] using ctx.D_px_above_T
  exact ctx.no_old_triple_strict_recut Y 0 1 (by decide) (by rfl) (by decide)
    (by intro i hi; fin_cases i <;> simp_all [Y, T]) (by rfl) hstrict

/-- A strict cash pair at C and an exact three-good cash packet S are enough
to show that the newly bare source pays every actual S head. A failed
comparison makes either an e-count-improving eight or an all-e seven. -/
theorem Context.e_buys_cash_triple {v f} (ctx : Context v f)
    (hNo : ¬ HasCompleteEFX v) {S R : Finset Good}
    (hdis : ∀ i j, i ≠ j →
      Disjoint ((![{0}, S, R, T] : Agent → Finset Good) i)
        ((![{0}, S, R, T] : Agent → Finset Good) j))
    (hS : S.card = 3) (hR : R.card = 2)
    (hRpay : v 2 0 < value v 2 R) :
    HeadBound v 0 S (v 0 0) := by
  classical
  intro a ha
  by_contra! hfee
  let A : Agent → Finset Good := ![{0}, S, R, T]
  let Y : Agent → Finset Good := ![S.erase a, {0}, R, T]
  have hdisA : ∀ i j, i ≠ j → Disjoint (A i) (A j) := hdis
  have hdisY : ∀ i j, i ≠ j → Disjoint (Y i) (Y j) := by
    apply disjoint_recut_subsets hdisA (Equiv.swap 0 1)
    intro i
    fin_cases i
    · simpa [A, Y] using Finset.erase_subset a S
    · simp [A, Y]
    · have hs : (Equiv.swap (0 : Agent) 1) 2 = 2 := by decide
      simp [A, Y, hs]
    · have hs : (Equiv.swap (0 : Agent) 1) 3 = 3 := by decide
      simp [A, Y, hs]
  have hpair : (S.erase a).card = 2 := by
    rw [Finset.card_erase_of_mem ha, hS]
  by_cases hsafe : HeadBound v 1 T (v 1 0)
  · have hfloor : ∀ i, f i ≤ value v i (Y i) := by
      intro i
      fin_cases i
      · exact (ctx.local.le_favorite ctx.common 0).trans
          (by simpa [Y] using hfee.le)
      · simpa [Y, value] using ctx.local.le_favorite ctx.common 1
      · exact (ctx.local.le_favorite ctx.common 2).trans
          (by simpa [Y] using hRpay.le)
      · simpa [old, Y, T] using ctx.maximum.state.floor 3
    have hheads : ∀ i, i ≠ 3 →
        HeadBound v i (Y 3) (value v i (Y i)) := by
      intro i hi
      fin_cases i
      · apply headBound_mono_budget (ctx.T_guarded 0)
        simpa [old, Y] using (ctx.P_below_e.le.trans hfee.le)
      · simpa [Y, value] using hsafe
      · apply headBound_mono_budget (ctx.T_guarded 2)
        simpa [old, Y, value] using hRpay.le
      · exact False.elim (hi rfl)
    obtain ⟨y, hy⟩ := eight_of_disjoint_triple_heads ctx.nonnegative ctx.local
      hdisY (r := 1) (t := 3) (by rfl) (by decide)
      (by intro i hi; fin_cases i <;> simp_all [Y, T, hpair, hR])
      hfloor hheads
    apply ctx.maximum.no_funded_gain hy (s := 0)
    · intro i hpaid
      fin_cases i
      · simpa [Y] using hfee.le
      · simp [Y, value]
      · simpa [Y] using hRpay.le
      · simpa [old, Y, T] using hpaid
    · simpa [old] using ctx.P_below_e
    · simpa [Y] using hfee.le
  · obtain ⟨z, hz, hfeeT⟩ := exists_head_gt_of_not hsafe
    let V : Agent → Finset Good := ![S.erase a, T.erase z, R, {0}]
    have hdisV : ∀ i j, i ≠ j → Disjoint (V i) (V j) := by
      apply disjoint_recut_subsets hdisY (Equiv.swap 1 3)
      intro i
      fin_cases i
      · have hs : (Equiv.swap (1 : Agent) 3) 0 = 0 := by decide
        simp [V, Y, hs]
      · simpa [V, Y] using Finset.erase_subset z T
      · have hs : (Equiv.swap (1 : Agent) 3) 2 = 2 := by decide
        simp [V, Y, hs]
      · simp [V, Y]
    have hTpair : (T.erase z).card = 2 := by
      rw [Finset.card_erase_of_mem hz]
      decide
    apply hNo
    apply all_e_seven_of_disjoint ctx.nonnegative ctx.common ctx.local
      hdisV (r := 3) (by rfl)
    · intro i hi
      fin_cases i <;> simp_all [V, hpair, hTpair, hR]
    · intro i
      fin_cases i
      · simpa [V] using hfee.le
      · simpa [V] using hfeeT.le
      · simpa [V] using hRpay.le
      · simp [V, value]

/-- Giving an actual S head to the Q source cannot beat its whole incoming
T receipt. Such a head would make a genuine monotone eight improvement. -/
theorem Context.T_buys_cash_triple {v f} (ctx : Context v f)
    {S R : Finset Good}
    (hdis : ∀ i j, i ≠ j →
      Disjoint ((![{0}, S, R, T] : Agent → Finset Good) i)
        ((![{0}, S, R, T] : Agent → Finset Good) j))
    (hS : S.card = 3) (hR : R.card = 2)
    (hRpay : v 2 0 < value v 2 R) :
    HeadBound v 1 S (value v 1 T) := by
  classical
  intro a ha
  by_contra! hfee
  let A : Agent → Finset Good := ![{0}, S, R, T]
  let Y : Agent → Finset Good := ![{0}, S.erase a, R, T]
  have hdisY : ∀ i j, i ≠ j → Disjoint (Y i) (Y j) := by
    apply disjoint_recut_subsets hdis (Equiv.refl Agent)
    intro i
    fin_cases i
    · simp [Y]
    · simpa [Y] using Finset.erase_subset a S
    · simp [Y]
    · simp [Y]
  have hpair : (S.erase a).card = 2 := by
    rw [Finset.card_erase_of_mem ha, hS]
  have hstrict : ∀ i, i ≠ 3 → value v i (old i) < value v i (Y i) := by
    intro i hi
    fin_cases i
    · simpa [old, Y, value] using ctx.P_below_e
    · simpa [old, Y] using lt_trans ctx.T_above_Q hfee
    · simpa [old, Y, value] using hRpay
    · exact False.elim (hi rfl)
  have hmono : ∀ i, value v i (old i) ≤ value v i (Y i) := by
    intro i
    by_cases hi : i = 3
    · subst i
      simp [old, Y, T]
    · exact (hstrict i hi).le
  have hsize : WeakMovePreservesSize v old Y := by
    intro i heq
    by_cases hi : i = 3
    · subst i
      simp [old, Y, T]
    · exact False.elim ((ne_of_lt (hstrict i hi)) heq)
  exact ctx.no_old_triple_recut Y 0 3 hdisY (by rfl) (by decide)
    (by intro i hi; fin_cases i <;> simp_all [Y, T, hpair, hR])
    (by rfl) hmono hsize ⟨0, hstrict 0 (by decide)⟩

end Pro4AllShared.NonsourceCross
