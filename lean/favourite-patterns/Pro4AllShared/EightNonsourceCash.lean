import Pro4AllShared.EightNonsourceGeometry

namespace Pro4AllShared.NonsourceCross
open EFXFourThird EFXThirdMethod.Foundation

def old : Agent → Finset Good := ![{1,2}, {3,4}, {0}, {6,7,8}]
def T : Finset Good := {6,7,8}
def Z : Finset Good := {1,2,4}
def W : Finset Good := {2,3,4}

structure Context (v : Valuation) (f : Agent → ℝ) : Prop where
  nonnegative : Nonnegative v
  common : ∀ i, Favorite v i (0 : Good)
  «local» : IsLocalFloor v 0 f
  maximum : EightMaximum v 0 f old 2 3 5
  sourceP : SeedSource v old 0
  sourceQ : SeedSource v old 1
  pathP : StrictWholeEnvy v old 0 2
  pathQ : StrictWholeEnvy v old 1 3
  cashC : MarkDebt v old 5 1 2 3
  cashD : MarkDebt v old 5 0 3 1

theorem Context.no_old_triple_recut
    {v : Valuation} {f : Agent → ℝ} (ctx : Context v f)
    (Y : Agent → Finset Good) (r t : Agent)
    (hdis : ∀ i j, i ≠ j → Disjoint (Y i) (Y j))
    (hbare : Y r = {0}) (htr : t ≠ r)
    (hsizes : ∀ i, i ≠ r → (Y i).card = if i = t then 3 else 2)
    (hT : Y t = T)
    (hmono : ∀ i, value v i (old i) ≤ value v i (Y i))
    (hsize : WeakMovePreservesSize v old Y)
    (hstrict : ∃ i, value v i (old i) < value v i (Y i)) : False := by
  obtain ⟨y, hy⟩ := eight_recut_keeps_triple ctx.nonnegative ctx.local
    ctx.maximum.state hdis hbare htr hsizes (by simpa [old, T] using hT) hmono
  exact ctx.maximum.no_strict_receipt_improvement hy hmono hsize hstrict

theorem Context.no_old_triple_strict_recut
    {v : Valuation} {f : Agent → ℝ} (ctx : Context v f)
    (Y : Agent → Finset Good) (r t : Agent)
    (hdis : ∀ i j, i ≠ j → Disjoint (Y i) (Y j))
    (hbare : Y r = {0}) (htr : t ≠ r)
    (hsizes : ∀ i, i ≠ r → (Y i).card = if i = t then 3 else 2)
    (hT : Y t = T)
    (hstrict : ∀ i, value v i (old i) < value v i (Y i)) : False := by
  exact ctx.no_old_triple_recut Y r t hdis hbare htr hsizes hT
    (fun i => (hstrict i).le)
    (fun i heq => False.elim ((ne_of_lt (hstrict i)) heq))
    ⟨0, hstrict 0⟩

theorem Context.P_guarded {v f} (ctx : Context v f) (i : Agent) :
    value v i ({1,2} : Finset Good) ≤ value v i (old i) := by
  exact le_of_not_gt (ctx.sourceP i)

theorem Context.Q_guarded {v f} (ctx : Context v f) (i : Agent) :
    value v i ({3,4} : Finset Good) ≤ value v i (old i) := by
  exact le_of_not_gt (ctx.sourceQ i)

/-- The Q source cannot strictly prefer the bare e socket: its own marked
debtor at that socket would then permit an improving eight-state. -/
theorem Context.Q_e_funded {v f} (ctx : Context v f) :
    v 1 0 ≤ value v 1 ({3,4} : Finset Good) := by
  classical
  by_contra! hbad
  let Y : Agent → Finset Good := ![{1,2}, {0}, {3,5}, {6,7,8}]
  have hmono : ∀ i, value v i (old i) ≤ value v i (Y i) := by
    intro i
    fin_cases i
    · simp [old, Y]
    · simpa [old, Y, value] using hbad.le
    · simpa [old, Y, value] using ctx.cashC.2.2.le
    · simp [old, Y]
  have hsize : WeakMovePreservesSize v old Y := by
    intro i heq
    fin_cases i
    · norm_num [old, Y]
    · have hbad' : value v 1 (old 1) < value v 1 (Y 1) := by
        simpa [old, Y, value] using hbad
      exact False.elim ((ne_of_lt hbad') heq)
    · norm_num [old, Y]
    · norm_num [old, Y]
  exact ctx.no_old_triple_recut Y 1 3 (by decide) (by rfl) (by decide)
    (by intro i hi; fin_cases i <;> simp_all [Y]) (by rfl) hmono hsize
    ⟨1, by simpa [old, Y, value] using hbad⟩

theorem Context.own_refunds {v f} (ctx : Context v f) :
    v 3 2 < v 3 5 ∧ v 2 4 < v 2 5 := by
  constructor
  · have hp := ctx.P_guarded 3
    have hd := ctx.cashD.2.2
    norm_num [old, value] at hp hd
    linarith
  · have hq := ctx.Q_guarded 2
    have hc := ctx.cashC.2.2
    norm_num [old, value] at hq hc
    linarith

/-- The opposite refunds are also strictly below the actual free good at
each cash debtor. Otherwise one debtor uses that real refund while the
other consumes the free label, and all four receipts strictly improve. -/
theorem Context.cross_refunds {v f} (ctx : Context v f) :
    v 2 2 < v 2 5 ∧ v 3 4 < v 3 5 := by
  classical
  constructor
  · by_contra! hbad
    let Y : Agent → Finset Good := ![{0}, {6,7,8}, {2,3}, {1,5}]
    have hstrict : ∀ i, value v i (old i) < value v i (Y i) := by
      intro i
      fin_cases i
      · simpa [StrictWholeEnvy, old, Y, value] using ctx.pathP
      · simpa [StrictWholeEnvy, old, Y, value] using ctx.pathQ
      · have hc := ctx.cashC.2.2
        norm_num [old, Y, value] at hc ⊢
        linarith
      · simpa [old, Y, value] using ctx.cashD.2.2
    exact ctx.no_old_triple_strict_recut Y 0 1 (by decide) (by rfl) (by decide)
      (by intro i hi; fin_cases i <;> simp_all [Y]) (by rfl) hstrict
  · by_contra! hbad
    let Y : Agent → Finset Good := ![{0}, {6,7,8}, {3,5}, {1,4}]
    have hstrict : ∀ i, value v i (old i) < value v i (Y i) := by
      intro i
      fin_cases i
      · simpa [StrictWholeEnvy, old, Y, value] using ctx.pathP
      · simpa [StrictWholeEnvy, old, Y, value] using ctx.pathQ
      · simpa [old, Y, value] using ctx.cashC.2.2
      · have hd := ctx.cashD.2.2
        norm_num [old, Y, value] at hd ⊢
        linarith
    exact ctx.no_old_triple_strict_recut Y 0 1 (by decide) (by rfl) (by decide)
      (by intro i hi; fin_cases i <;> simp_all [Y]) (by rfl) hstrict

end Pro4AllShared.NonsourceCross
