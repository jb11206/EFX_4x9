import Pro211HigherCap.NativeNumeric

namespace Pro211HigherCap
open EFXFourThird EFXThirdMethod.Foundation

open Lean Meta Elab Tactic in
elab "native_two_five_closed_heads" : tactic => withMainContext do
  let hasClosedHead (p : Expr) := p.find? (fun e =>
    e.isApp && e.getAppFn.isConstOf ``EFXThirdMethod.Foundation.value &&
      e.getAppNumArgs == 6 && !e.getAppArgs.back!.hasLooseBVars &&
      !e.getAppArgs.back!.hasFVar)
  let mut names := #[]
  for decl in ← getLCtx do
    if !decl.isImplementationDetail && (hasClosedHead decl.type).isSome then
      names := names.push (mkIdent decl.userName)
  for id in names do
    if (← getGoals).isEmpty then break
    evalTactic (← `(tactic| try simp [EFXThirdMethod.Foundation.value] at $id:ident))

/-- Check the listed physical allocation, separately for every actual deletion.
The local fallback discharges only the displayed linear price inequality. -/
macro "native_two_five_literal " h:term " using " X:term : tactic =>
  `(tactic| (
    refine ⟨$X, (by unfold EFXThirdMethod.Foundation.Complete ExistsUnique; decide), ?_⟩
    all_goals native_two_five_closed_heads
    intro i j g hg
    by_cases hij : i = j
    · subst j
      exact value_erase_le _ ($h).nonnegative i _ g hg
    · fin_cases i <;> fin_cases j
      all_goals try exact (hij rfl).elim
      all_goals simp at hg
      all_goals (repeat' first | subst g | rcases hg with hg | hg)
      all_goals simp [EFXThirdMethod.Foundation.value,EFXFourThird.threeAnchors]
      all_goals first
        | native_row_linarith $h
        | linarith
  ))

end Pro211HigherCap
