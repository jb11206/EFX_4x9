import Pro4AllShared.EightIndirectCBase

/-! Kernel-checked arithmetic for the original fixed physical packets.
This tactic only enumerates physical bundle memberships and calls linear
arithmetic on prices of the corresponding observer. -/
namespace Pro4AllShared.IndirectC
open EFXFourThird EFXThirdMethod.Foundation

open Lean Meta Elab Tactic in
elab "indirectC_row_balance " v:term : tactic => withMainContext do
  let val ← Term.elabTerm v none
  let findPrice (e : Expr) := e.find? (fun x =>
    x.isApp && x.getAppNumArgs == 2 && x.getAppFn == val)
  let target ← getMainTarget
  let some price := findPrice target
    | throwError "no literal observer price in the arithmetic goal"
  let row := price.getAppArgs[0]!
  let hyps ← (← getLocalHyps).filterM fun hyp => do
    let p ← inferType hyp
    match findPrice p with
    | none => return false
    | some x => return ← isDefEq row x.getAppArgs[0]!
  let goal ← getMainGoal
  Mathlib.Tactic.Linarith.linarith true hyps.toList {} goal
  replaceMainGoal []

macro "indirectC_literal_heads " v:term " using " hn:term : tactic => `(tactic|(
  intro i j g hg
  by_cases hij : i = j
  · subst j
    exact value_erase_le $v $hn _ _ g hg
  · fin_cases i <;> fin_cases j
    all_goals try exact (hij rfl).elim
    all_goals simp at hg
    all_goals (repeat' first | subst g | rcases hg with hg | hg)
    all_goals norm_num [EFXThirdMethod.Foundation.value]
    all_goals first | indirectC_row_balance $v | linarith
))
macro "indirectC_triple_heads " v:term : tactic => `(tactic|(
  intro i hi g hg
  fin_cases i
  all_goals norm_num at hi
  all_goals simp at hg
  all_goals (repeat' first | subst g | rcases hg with hg | hg)
  all_goals norm_num [EFXThirdMethod.Foundation.value]
  all_goals first | indirectC_row_balance $v | linarith
))
end Pro4AllShared.IndirectC
