import Pro4AllShared.EightNonsourceBadC

namespace Pro4AllShared.NonsourceCross
open EFXFourThird EFXThirdMethod.Foundation

/-- A greatest actual one-deletion head among two finite physical packets.
This is a maximizing existing packet, never a synthetic price or label. -/
theorem exists_greatest_actual_head
    {v : Valuation} {i : Agent} {S U : Finset Good} {b : ℝ}
    (hbad : ¬ (HeadBound v i S b ∧ HeadBound v i U b)) :
    ∃ A : Finset Good,
      ((∃ a ∈ S, A = S.erase a) ∨ (∃ a ∈ U, A = U.erase a)) ∧
      b < value v i A ∧
      HeadBound v i S (value v i A) ∧ HeadBound v i U (value v i A) := by
  classical
  let H := S.image (fun a => S.erase a) ∪ U.image (fun a => U.erase a)
  have hcharged : ∃ A ∈ H, b < value v i A := by
    by_cases hs : HeadBound v i S b
    · have hu : ¬ HeadBound v i U b := fun hh => hbad ⟨hs, hh⟩
      obtain ⟨a, ha, hp⟩ := exists_head_gt_of_not hu
      exact ⟨U.erase a, Finset.mem_union.mpr
        (Or.inr (Finset.mem_image.mpr ⟨a, ha, rfl⟩)), hp⟩
    · obtain ⟨a, ha, hp⟩ := exists_head_gt_of_not hs
      exact ⟨S.erase a, Finset.mem_union.mpr
        (Or.inl (Finset.mem_image.mpr ⟨a, ha, rfl⟩)), hp⟩
  obtain ⟨B, hB, hpB⟩ := hcharged
  obtain ⟨A, hA, hmax⟩ := Finset.exists_max_image H (value v i) ⟨B, hB⟩
  refine ⟨A, ?_, hpB.trans_le (hmax B hB), ?_, ?_⟩
  · rcases Finset.mem_union.mp hA with hS | hU
    · obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp hS
      exact Or.inl ⟨a, ha, heq.symm⟩
    · obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp hU
      exact Or.inr ⟨a, ha, heq.symm⟩
  · intro a ha
    exact hmax (S.erase a) (Finset.mem_union.mpr
      (Or.inl (Finset.mem_image.mpr ⟨a, ha, rfl⟩)))
  · intro a ha
    exact hmax (U.erase a) (Finset.mem_union.mpr
      (Or.inr (Finset.mem_image.mpr ⟨a, ha, rfl⟩)))

/-- The non-residual cash lane. The final maximality argument uses physical
width below e, so the added q' is permitted to have value zero. -/
theorem Context.complete_of_C_buys_Z {v f} (ctx : Context v f)
    (hC : HeadBound v 2 Z (value v 2 ({3,5} : Finset Good))) :
    HasCompleteEFX v := by
  classical
  by_contra hNo
  have hZe : HeadBound v 0 Z (v 0 0) :=
    ctx.e_buys_cash_triple hNo (S := Z) (R := {3,5}) (by decide)
      (by decide) (by decide) ctx.C_qx_above_e
  have hZt : HeadBound v 1 Z (value v 1 T) :=
    ctx.T_buys_cash_triple (S := Z) (R := {3,5}) (by decide)
      (by decide) (by decide) ctx.C_qx_above_e
  have hPZ : ∀ i, value v i ({1,2} : Finset Good) ≤ value v i Z := by
    intro i
    exact value_mono_nonnegative ctx.nonnegative i (by decide)
  by_cases hD : f 3 ≤ value v 3 Z ∧ HeadBound v 3 T (value v 3 Z)
  · let Y : Agent → Finset Good := ![{0}, T, {3,5}, Z]
    have hfloor : ∀ i, f i ≤ value v i (Y i) := by
      intro i
      fin_cases i
      · simpa [Y, value] using ctx.local.le_favorite ctx.common 0
      · exact (ctx.maximum.state.floor 1).trans
          (by simpa [old, Y] using ctx.T_above_Q.le)
      · exact (ctx.local.le_favorite ctx.common 2).trans
          (by simpa [Y] using ctx.C_qx_above_e.le)
      · simpa [Y] using hD.1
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
      · apply headBound_mono_budget (ctx.T_guarded 0)
        simpa [old, Y, value] using ctx.P_below_e.le
      · exact False.elim (hij rfl)
      · apply headBound_mono_budget (ctx.T_guarded 2)
        simpa [old, Y, value] using ctx.C_qx_above_e.le
      · simpa [Y] using hD.2
    · norm_num [Y] at hbig
    · fin_cases i
      · simpa [Y, value] using hZe
      · simpa [Y] using hZt
      · simpa [Y] using hC
      · exact False.elim (hij rfl)
  have hZD : value v 3 Z < value v 3 T := by
    by_cases hfD : f 3 ≤ value v 3 Z
    · obtain ⟨a, ha, hfee⟩ := exists_head_gt_of_not
        (fun hh => hD ⟨hfD, hh⟩)
      exact hfee.trans_le (value_erase_le v ctx.nonnegative 3 T a ha)
    · exact (lt_of_not_ge hfD).trans_le
        (by simpa [old, T] using ctx.maximum.state.floor 3)
  have hDZ : HeadBound v 3 Z (value v 3 T) :=
    headBound_of_whole ctx.nonnegative 3 hZD.le
  by_cases htSafe : HeadBound v 1 T (v 1 0) ∧ HeadBound v 1 Z (v 1 0)
  · let Y : Agent → Finset Good := ![Z, {0}, {3,5}, T]
    have hfloor : ∀ i, f i ≤ value v i (Y i) := by
      intro i
      fin_cases i
      · exact (ctx.maximum.state.floor 0).trans (by simpa [old, Y] using hPZ 0)
      · simpa [Y, value] using ctx.local.le_favorite ctx.common 1
      · exact (ctx.local.le_favorite ctx.common 2).trans
          (by simpa [Y] using ctx.C_qx_above_e.le)
      · simpa [Y, old, T] using ctx.maximum.state.floor 3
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
      hdis (r := 1) (by rfl) hfloor
    intro i j hij hbig
    fin_cases j
    · fin_cases i
      · exact False.elim (hij rfl)
      · simpa [Y, value] using htSafe.2
      · simpa [Y] using hC
      · simpa [Y] using hDZ
    · norm_num [Y] at hbig
    · norm_num [Y] at hbig
    · fin_cases i
      · apply headBound_mono_budget (ctx.T_guarded 0)
        simpa [old, Y] using hPZ 0
      · simpa [Y, value] using htSafe.1
      · apply headBound_mono_budget (ctx.T_guarded 2)
        simpa [old, Y, value] using ctx.C_qx_above_e.le
      · exact False.elim (hij rfl)
  obtain ⟨U, hU, hUe, hUT, hUZ⟩ := exists_greatest_actual_head htSafe
  rcases hU with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
  · -- The greatest charged head is an actual T pair.
    have hpairT : (T.erase a).card = 2 := by
      rw [Finset.card_erase_of_mem ha]
      decide
    have hDe : HeadBound v 3 Z (v 3 0) := by
      intro b hb
      by_contra! hfee
      let A : Agent → Finset Good := ![Z, T, {3,5}, {0}]
      let V : Agent → Finset Good := ![{0}, T.erase a, {3,5}, Z.erase b]
      have hdisA : ∀ i j, i ≠ j → Disjoint (A i) (A j) := by decide
      have hdisV : ∀ i j, i ≠ j → Disjoint (V i) (V j) := by
        apply disjoint_recut_subsets hdisA (Equiv.swap 0 3)
        intro i
        fin_cases i
        · simp [A, V]
        · have hs : (Equiv.swap (0 : Agent) 3) 1 = 1 := by decide
          simpa [A, V, hs] using Finset.erase_subset a T
        · have hs : (Equiv.swap (0 : Agent) 3) 2 = 2 := by decide
          simp [A, V, hs]
        · simpa [A, V] using Finset.erase_subset b Z
      have hpairZ : (Z.erase b).card = 2 := by
        rw [Finset.card_erase_of_mem hb]
        decide
      apply hNo
      apply all_e_seven_of_disjoint ctx.nonnegative ctx.common ctx.local
        hdisV (r := 0) (by rfl)
      · intro i hi
        fin_cases i <;> simp_all [V, hpairT, hpairZ]
      · intro i
        fin_cases i
        · simp [V, value]
        · simpa [V] using hUe.le
        · simpa [V] using ctx.C_qx_above_e.le
        · simpa [V] using hfee.le
    let A : Agent → Finset Good := ![Z, T, {3,5}, {0}]
    let Y : Agent → Finset Good := ![Z, T.erase a, {3,5}, {0}]
    have hdisA : ∀ i j, i ≠ j → Disjoint (A i) (A j) := by decide
    have hdisY : ∀ i j, i ≠ j → Disjoint (Y i) (Y j) := by
      apply disjoint_recut_subsets hdisA (Equiv.refl Agent)
      intro i
      fin_cases i
      · simp [A, Y]
      · simpa [A, Y] using Finset.erase_subset a T
      · simp [A, Y]
      · simp [A, Y]
    have hfloor : ∀ i, f i ≤ value v i (Y i) := by
      intro i
      fin_cases i
      · exact (ctx.maximum.state.floor 0).trans (by simpa [old, Y] using hPZ 0)
      · exact (ctx.local.le_favorite ctx.common 1).trans (by simpa [Y] using hUe.le)
      · exact (ctx.local.le_favorite ctx.common 2).trans
          (by simpa [Y] using ctx.C_qx_above_e.le)
      · simpa [Y, value] using ctx.local.le_favorite ctx.common 3
    have hheads : ∀ i, i ≠ 0 →
        HeadBound v i (Y 0) (value v i (Y i)) := by
      intro i hi
      fin_cases i
      · exact False.elim (hi rfl)
      · simpa [Y] using hUZ
      · simpa [Y] using hC
      · simpa [Y, value] using hDe
    obtain ⟨y, hy⟩ := eight_of_disjoint_triple_heads ctx.nonnegative ctx.local
      hdisY (r := 3) (t := 0) (by rfl) (by decide)
      (by intro i hi; fin_cases i <;> simp_all [Y, Z, hpairT])
      hfloor hheads
    apply ctx.maximum.no_deficient_pad_with_other_rows_funded hy (s := 0)
    · simpa [old] using ctx.P_below_e
    · simpa [old, Y] using hPZ 0
    · intro i hi
      fin_cases i
      · exact False.elim (hi rfl)
      · simpa [Y] using hUe.le
      · simpa [Y] using ctx.C_qx_above_e.le
      · simp [Y, value]
    · norm_num [old, Y, Z]
  · -- The greatest charged head is an actual Z pair.
    let A : Agent → Finset Good := ![{0}, Z, {3,5}, T]
    let Y : Agent → Finset Good := ![{0}, Z.erase a, {3,5}, T]
    have hdisA : ∀ i j, i ≠ j → Disjoint (A i) (A j) := by decide
    have hdisY : ∀ i j, i ≠ j → Disjoint (Y i) (Y j) := by
      apply disjoint_recut_subsets hdisA (Equiv.refl Agent)
      intro i
      fin_cases i
      · simp [A, Y]
      · simpa [A, Y] using Finset.erase_subset a Z
      · simp [A, Y]
      · simp [A, Y]
    have hpairZ : (Z.erase a).card = 2 := by
      rw [Finset.card_erase_of_mem ha]
      decide
    have hfloor : ∀ i, f i ≤ value v i (Y i) := by
      intro i
      fin_cases i
      · simpa [Y, value] using ctx.local.le_favorite ctx.common 0
      · exact (ctx.local.le_favorite ctx.common 1).trans (by simpa [Y] using hUe.le)
      · exact (ctx.local.le_favorite ctx.common 2).trans
          (by simpa [Y] using ctx.C_qx_above_e.le)
      · simpa [old, Y, T] using ctx.maximum.state.floor 3
    have hheads : ∀ i, i ≠ 3 →
        HeadBound v i (Y 3) (value v i (Y i)) := by
      intro i hi
      fin_cases i
      · apply headBound_mono_budget (ctx.T_guarded 0)
        simpa [old, Y, value] using ctx.P_below_e.le
      · simpa [Y] using hUT
      · apply headBound_mono_budget (ctx.T_guarded 2)
        simpa [old, Y, value] using ctx.C_qx_above_e.le
      · exact False.elim (hi rfl)
    obtain ⟨y, hy⟩ := eight_of_disjoint_triple_heads ctx.nonnegative ctx.local
      hdisY (r := 0) (t := 3) (by rfl) (by decide)
      (by intro i hi; fin_cases i <;> simp_all [Y, T, hpairZ])
      hfloor hheads
    apply ctx.maximum.no_funded_gain hy (s := 0)
    · intro i hpaid
      fin_cases i
      · simp [Y, value]
      · simpa [Y] using hUe.le
      · simpa [Y] using ctx.C_qx_above_e.le
      · simpa [old, Y, T] using hpaid
    · simpa [old] using ctx.P_below_e
    · simp [Y, value]

/-- Complete normalized two-positive crossing with a nonsource triple.
Every hypothesis is an actual old state, source relation, strict path,
or strict physical marked-pair debt; there is no branch callback. -/
theorem Context.complete {v f} (ctx : Context v f) : HasCompleteEFX v := by
  by_cases hbad : v 2 3 + v 2 5 < v 2 1 + v 2 4
  · exact ctx.complete_of_bad_C hbad
  · apply ctx.complete_of_C_buys_Z
    intro a ha
    have hP := ctx.P_guarded 2
    have hc := ctx.C_qx_above_e
    have htwo := ctx.two_refunds_cap
    have hgood := le_of_not_gt hbad
    norm_num [old, value] at hP hc
    simp only [Z, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> norm_num [Z, value] <;> linarith

end Pro4AllShared.NonsourceCross
