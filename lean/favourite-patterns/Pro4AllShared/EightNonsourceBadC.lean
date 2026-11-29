import Pro4AllShared.EightNonsourceHeads

namespace Pro4AllShared.NonsourceCross
open EFXFourThird EFXThirdMethod.Foundation

/-- The residual genuine p+q' denial at C closes by the physical W=Q+p'
layout. Every W deletion is checked, including deletion of a zero good. -/
theorem Context.complete_of_bad_C {v f} (ctx : Context v f)
    (hbad : v 2 3 + v 2 5 < v 2 1 + v 2 4) : HasCompleteEFX v := by
  classical
  by_contra hNo
  have hpq : v 2 3 < v 2 1 := by
    have hrefund := ctx.own_refunds.2
    linarith
  have hcash : v 2 0 < value v 2 ({1,5} : Finset Good) := by
    have hc := ctx.C_qx_above_e
    norm_num [value] at hc ⊢
    linarith
  have hWe : HeadBound v 0 W (v 0 0) :=
    ctx.e_buys_cash_triple hNo (S := W) (R := {1,5}) (by decide)
      (by decide) (by decide) hcash
  have hWc : HeadBound v 2 W (value v 2 ({1,5} : Finset Good)) := by
    intro a ha
    have hq := ctx.Q_guarded 2
    have hc := ctx.C_qx_above_e
    have hp' := ctx.cross_refunds.1
    have htwo := ctx.two_refunds_cap
    norm_num [old, value] at hq hc
    simp only [W, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> norm_num [W, value] <;> linarith
  have hWd : HeadBound v 3 W (value v 3 T) := by
    intro a ha
    by_contra! hfee
    let A : Agent → Finset Good := ![{0}, W, {1,5}, T]
    let Y : Agent → Finset Good := ![{0}, T, {1,5}, W.erase a]
    have hdisA : ∀ i j, i ≠ j → Disjoint (A i) (A j) := by decide
    have hdisY : ∀ i j, i ≠ j → Disjoint (Y i) (Y j) := by
      apply disjoint_recut_subsets hdisA (Equiv.swap 1 3)
      intro i
      fin_cases i
      · have hs : (Equiv.swap (1 : Agent) 3) 0 = 0 := by decide
        simp [A, Y, hs]
      · simp [A, Y]
      · have hs : (Equiv.swap (1 : Agent) 3) 2 = 2 := by decide
        simp [A, Y, hs]
      · simpa [A, Y] using Finset.erase_subset a W
    have hpair : (W.erase a).card = 2 := by
      rw [Finset.card_erase_of_mem ha]
      decide
    have hstrict : ∀ i, value v i (old i) < value v i (Y i) := by
      intro i
      fin_cases i
      · simpa [old, Y, value] using ctx.P_below_e
      · simpa [old, Y] using ctx.T_above_Q
      · simpa [old, Y, value] using hcash
      · simpa [old, Y, T] using hfee
    exact ctx.no_old_triple_strict_recut Y 0 1 hdisY (by rfl) (by decide)
      (by intro i hi; fin_cases i <;> simp_all [Y, T, hpair]) (by rfl) hstrict
  let Y : Agent → Finset Good := ![{0}, W, {1,5}, T]
  have hmono : ∀ i, value v i (old i) ≤ value v i (Y i) := by
    intro i
    fin_cases i
    · simpa [old, Y, value] using ctx.P_below_e.le
    · have hp' := ctx.nonnegative 1 2
      norm_num [old, Y, W, value]
      linarith
    · simpa [old, Y, value] using hcash.le
    · simp [old, Y, T]
  have hfloor : ∀ i, f i ≤ value v i (Y i) :=
    fun i => (ctx.maximum.state.floor i).trans (hmono i)
  have hdis : ∀ i j, i ≠ j → Disjoint (Y i) (Y j) := by decide
  apply hNo
  have hcomplete : Complete Y := by
    apply complete_of_disjoint_cover hdis
    intro g
    fin_cases g <;> first
    | exact ⟨0, by decide⟩
    | exact ⟨1, by decide⟩
    | exact ⟨2, by decide⟩
    | exact ⟨3, by decide⟩
  refine ⟨Y, hcomplete, ?_⟩
  apply literalEFX_of_disjoint_pure_heads ctx.nonnegative ctx.local
    hdis (r := 0) (by rfl) hfloor
  intro i j hij hbig
  fin_cases j
  · norm_num [Y] at hbig
  · fin_cases i
    · simpa [Y, value] using hWe
    · exact False.elim (hij rfl)
    · simpa [Y] using hWc
    · simpa [Y] using hWd
  · norm_num [Y] at hbig
  · exact headBound_mono_budget (ctx.T_guarded i) (hmono i)

end Pro4AllShared.NonsourceCross
