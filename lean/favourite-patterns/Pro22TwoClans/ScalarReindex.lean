import Pro22TwoClans.ScalarMaximum

/-!
# Physical-row transport of scalar maxima

Rows may be renamed to expose a source topology.  Physical goods and the
physical tie order never move, and the preselected row priority is
transported with the rows.

                                         
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

theorem scalar_reach_reindex
    (R : Agent → Agent → Prop) (e : Equiv.Perm Agent) {i j : Agent}
    (hr : Relation.ReflTransGen R i j) :
    Relation.ReflTransGen (fun a b => R (e a) (e b)) (e.symm i) (e.symm j) := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    exact Relation.ReflTransGen.tail ih (by simpa using hbc)

theorem scalar_reach_rename_iff
    (R : Agent → Agent → Prop) (e : Equiv.Perm Agent) (i j : Agent) :
    Relation.ReflTransGen (fun a b => R (e a) (e b)) i j ↔
      Relation.ReflTransGen R (e i) (e j) := by
  constructor
  · intro hr
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih => exact Relation.ReflTransGen.tail ih hbc
  · intro hr
    simpa using scalar_reach_reindex R e hr

/-- Transport the selected lexicographic order, rather than selecting a
new order after seeing the maximum's source configuration. -/
theorem ScalarLexMaximum.reindex
    {w : Valuation} {B : Finset Good} {priority : Equiv.Perm Agent}
    {X : Agent → Finset Good} (hm : ScalarLexMaximum w B priority X)
    (e : Equiv.Perm Agent) :
    ScalarLexMaximum (fun i g => w (e i) g) B (priority.trans e.symm) (fun i => X (e i)) := by
  refine ⟨hm.state.permute e,?_,?_,?_⟩
  · intro i j g hg
    exact hm.efx (e i) (e j) g hg
  · rw [physicalLoad_permute]
    exact hm.load
  · intro Y hY hE hload k hprior
    let Z : Agent → Finset Good := fun i => Y (e.symm i)
    have hZ : PartialCoreState B Z := hY.permute e.symm
    have hZE : LiteralEFX w Z := by
      intro i j g hg
      have hh := hE (e.symm i) (e.symm j) g hg
      simpa only [value,Equiv.apply_symm_apply] using hh
    have hZload : physicalLoad Z = 8 := by
      rw [physicalLoad_permute]
      exact hload
    have hp (l : Agent) (hl : l < k) :
        value w (priority l) (X (priority l)) ≤ value w (priority l) (Z (priority l)) := by
      have hh := hprior l hl
      simpa only [Equiv.trans_apply,Equiv.apply_symm_apply,value,Z] using hh
    have hh := hm.prefixBudget Z hZ hZE hZload k hp
    simpa only [Equiv.trans_apply,Equiv.apply_symm_apply,value,Z] using hh

/-- Pull a complete one-core scalar allocation back to the original rows. -/
theorem unpermute_complete_scalar
    {w : Valuation} {B : Finset Good} (e : Equiv.Perm Agent)
    (h : ∃ Y, Complete Y ∧ LiteralEFX (fun i g => w (e i) g) Y ∧ oneCore B Y) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  obtain ⟨X,hC,hE,hO⟩ := h
  let Y : Agent → Finset Good := fun i => X (e.symm i)
  refine ⟨Y,?_,?_,?_⟩
  · intro g
    obtain ⟨i,hi,hu⟩ := hC g
    refine ⟨e i,by simpa [Y] using hi,?_⟩
    intro j hj
    have heq : e.symm j = i := hu (e.symm j) hj
    rw [← heq,Equiv.apply_symm_apply]
  · intro i j g hg
    have hh := hE (e.symm i) (e.symm j) g hg
    simpa only [Y,value,Equiv.apply_symm_apply] using hh
  · exact fun i => hO (e.symm i)

end Pro22TwoClans
