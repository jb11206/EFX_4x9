import EFXFourThird.PairPaths

/-! A path permutation from actual injective row witnesses, using only
    successive transpositions. -/

namespace EFXFourThird

open EFXThirdMethod.Foundation

/-- Move each listed row to its successor, and the last row to the first. -/
def pathPerm (a : Agent) : List Agent → Equiv.Perm Agent
  | [] => Equiv.refl Agent
  | b :: L => (pathPerm b L).trans (Equiv.swap a b)

theorem pathPerm_fix_outside
    (a : Agent) (L : List Agent) (i : Agent) (hi : i ∉ a :: L) :
    pathPerm a L i = i := by
  induction L generalizing a with
  | nil => rfl
  | cons b L ih =>
    have hib : i ∉ b :: L := fun h => hi (List.mem_cons.mpr (Or.inr h))
    have hia : i ≠ a := fun h => hi (List.mem_cons.mpr (Or.inl h))
    have hibEq : i ≠ b := fun h => hib (List.mem_cons.mpr (Or.inl h))
    rw [pathPerm, Equiv.trans_apply, ih b hib,
      Equiv.swap_apply_of_ne_of_ne hia hibEq]

theorem pathPerm_last
    (a : Agent) (L : List Agent) :
    pathPerm a L (L.getLastD a) = a := by
  induction L generalizing a with
  | nil => rfl
  | cons b L ih =>
    rw [List.getLastD_cons, pathPerm, Equiv.trans_apply, ih b,
      Equiv.swap_apply_right]

theorem pathPerm_relation_before_last
    (R : Agent → Agent → Prop)
    (a : Agent) (L : List Agent)
    (hn : (a :: L).Nodup)
    (hc : List.IsChain R (a :: L))
    (i : Agent) (hi : i ∈ a :: L) (hilast : i ≠ L.getLastD a) :
    R i (pathPerm a L i) := by
  induction L generalizing a with
  | nil =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    exact False.elim (hilast (by simpa using hi))
  | cons b L ih =>
    obtain ⟨ha, hn'⟩ := List.nodup_cons.mp hn
    obtain ⟨hab, hc'⟩ := List.isChain_cons_cons.mp hc
    by_cases hia : i = a
    · subst i
      rw [pathPerm, Equiv.trans_apply, pathPerm_fix_outside b L a ha,
        Equiv.swap_apply_left]
      exact hab
    · have hiL : i ∈ b :: L := (List.mem_cons.mp hi).resolve_left hia
      have hiNL : i ≠ L.getLastD b := by
        simpa only [List.getLastD_cons] using hilast
      have hrec := ih b hn' hc' hiL hiNL
      have hoffA : pathPerm b L i ≠ a := by
        intro h
        apply hia
        apply (pathPerm b L).injective
        rw [pathPerm_fix_outside b L a ha]
        exact h
      have hoffB : pathPerm b L i ≠ b := by
        intro h
        apply hiNL
        apply (pathPerm b L).injective
        rw [pathPerm_last b L]
        exact h
      rw [pathPerm, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hoffA hoffB]
      exact hrec

theorem pathPerm_strict_before_last
    (v : Valuation) (P : Agent → Finset Good)
    (a : Agent) (L : List Agent)
    (hn : (a :: L).Nodup)
    (hc : List.IsChain (StrictWholeEnvy v P) (a :: L))
    (i : Agent) (hi : i ∈ a :: L) (hilast : i ≠ L.getLastD a) :
    StrictWholeEnvy v P i (pathPerm a L i) :=
  pathPerm_relation_before_last (StrictWholeEnvy v P) a L hn hc i hi hilast

/-- A marked debtor cannot end a physical simple strict path from its source. -/
theorem no_debt_along_simple_chain
    {v : Valuation} {p : Agent → Good} {P : Agent → Finset Good}
    {ρ s i : Agent} {g a : Good}
    (hm : PriorityMaximal v p ρ P g) (hd : MarkDebt v P g s i a)
    (L : List Agent) (hn : (s :: L).Nodup)
    (hc : List.IsChain (StrictWholeEnvy v P) (s :: L))
    (hterminal : L.getLastD s = i) : False := by
  apply no_debt_along_paid_permutation hm hd (pathPerm s L)
  · rw [← hterminal, pathPerm_last]
  · intro j hj
    by_cases hmem : j ∈ s :: L
    · exact (pathPerm_strict_before_last v P s L hn hc j hmem
        (fun h => hj (h.trans hterminal))).le
    · rw [pathPerm_fix_outside s L j hmem]

/-- A strict simple cycle realizing actual whole pairs is impossible. -/
theorem no_simple_whole_envy_cycle
    {v : Valuation} {p : Agent → Good} {P : Agent → Finset Good}
    {ρ : Agent} {g : Good}
    (hm : PriorityMaximal v p ρ P g)
    (s : Agent) (L : List Agent) (hn : (s :: L).Nodup)
    (hc : List.IsChain (StrictWholeEnvy v P) (s :: L))
    (hclose : StrictWholeEnvy v P (L.getLastD s) s) : False := by
  have hlast : L.getLastD s ≠ s := by
    intro h
    rw [h] at hclose
    exact lt_irrefl _ hclose
  apply no_whole_envy_permutation hm (pathPerm s L)
  · intro i hi
    by_cases hilast : i = L.getLastD s
    · subst i
      rw [pathPerm_last]
      exact hclose
    · have hmem : i ∈ s :: L := by
        by_contra hs
        exact hi (pathPerm_fix_outside s L i hs)
      exact pathPerm_strict_before_last v P s L hn hc i hmem hilast
  · refine ⟨L.getLastD s, ?_⟩
    rw [pathPerm_last]
    exact Ne.symm hlast

end EFXFourThird
