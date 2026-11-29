import Pro22TwoClans.ScalarThreeOneDisjoint
import Pro22TwoClans.ScalarThreeOneClanGeometry

/-! Exhaustive 3+1 source topology, with the original clan data carried
through a possible bare-row exchange.  The original scalar lexicographic
priority is transported, never reselected.  Physical goods and their
tie order do not change.  UNCHECKED pending pinned Lean replay. -/

set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo

section

variable {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
  {lower : Agent → ℝ} {X : Agent → Finset Good}
variable (h : ScalarThreeOneContext w B base low lower X)

include h

theorem ScalarThreeOneContext.source_topology :
    (∀ i : Agent, i ≠ 0 → Relation.ReflTransGen (StrictWholeEnvy w X) 1 i) ∨
    (∀ i : Agent, i ≠ 1 → Relation.ReflTransGen (StrictWholeEnvy w X) 0 i) ∨
    ((¬ Relation.ReflTransGen (StrictWholeEnvy w X) 0 2 ∧
       ¬ Relation.ReflTransGen (StrictWholeEnvy w X) 1 3) ∨
     (¬ Relation.ReflTransGen (StrictWholeEnvy w X) 0 3 ∧
       ¬ Relation.ReflTransGen (StrictWholeEnvy w X) 1 2)) := by
  by_cases hT : Relation.ReflTransGen (StrictWholeEnvy w X) 1 2 ∧
      Relation.ReflTransGen (StrictWholeEnvy w X) 1 3
  · left
    intro i hi
    fin_cases i
    · exact False.elim (hi rfl)
    · exact Relation.ReflTransGen.refl
    · exact hT.1
    · exact hT.2
  by_cases hS : Relation.ReflTransGen (StrictWholeEnvy w X) 0 2 ∧
      Relation.ReflTransGen (StrictWholeEnvy w X) 0 3
  · right; left
    intro i hi
    fin_cases i
    · exact Relation.ReflTransGen.refl
    · exact False.elim (hi rfl)
    · exact hS.1
    · exact hS.2
  right; right
  by_cases hS2 : Relation.ReflTransGen (StrictWholeEnvy w X) 0 2
  · right
    have hS3 : ¬ Relation.ReflTransGen (StrictWholeEnvy w X) 0 3 := fun hr => hS ⟨hS2,hr⟩
    have hT3 := (h.source_reach 3).resolve_left hS3
    exact ⟨hS3,fun hr => hT ⟨hr,hT3⟩⟩
  · left
    have hT2 := (h.source_reach 2).resolve_left hS2
    exact ⟨hS2,fun hr => hT ⟨hT2,hr⟩⟩

theorem ScalarThreeOneContext.graph_of_separated_sources
    (hS2 : ¬ Relation.ReflTransGen (StrictWholeEnvy w X) 0 2)
    (hT3 : ¬ Relation.ReflTransGen (StrictWholeEnvy w X) 1 3) :
    ∀ i j, StrictWholeEnvy w X i j ↔ (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2) := by
  have hSJ := (h.source_reach 3).resolve_right hT3
  have hTI := (h.source_reach 2).resolve_left hS2
  have h03 : StrictWholeEnvy w X 0 3 := by
    rcases two_source_reach_three (StrictWholeEnvy w X) h.source_zero h.source_one
        (by simp [StrictWholeEnvy]) hSJ with hh | hh
    · exact hh
    · exact False.elim (hS2 (Relation.ReflTransGen.single hh.1))
  have h12 : StrictWholeEnvy w X 1 2 := by
    let e : Equiv.Perm Agent := Equiv.swap 0 1
    have he2 : e 2 = 2 := by decide
    have he3 : e 3 = 3 := by decide
    let E : Agent → Agent → Prop := fun i j => StrictWholeEnvy w X (e i) (e j)
    have h0 (i : Agent) : ¬ E i 0 := by simpa [E,e] using h.source_one (e i)
    have h1 (i : Agent) : ¬ E i 1 := by simpa [E,e] using h.source_zero (e i)
    have hr : Relation.ReflTransGen E 0 2 := by
      apply (scalar_reach_rename_iff (StrictWholeEnvy w X) e 0 2).mpr
      simpa [e,he2] using hTI
    rcases two_source_reach_two E h0 h1 (by simp [E,e,StrictWholeEnvy]) hr with hh | hh
    · simpa [E,e,he2,he3] using hh
    · have he : StrictWholeEnvy w X 1 3 := by simpa [E,e,he2,he3] using hh.1
      exact False.elim (hT3 (Relation.ReflTransGen.single he))
  have h02 : ¬ StrictWholeEnvy w X 0 2 := fun hh => hS2 (Relation.ReflTransGen.single hh)
  have h13 : ¬ StrictWholeEnvy w X 1 3 := fun hh => hT3 (Relation.ReflTransGen.single hh)
  have h23 : ¬ StrictWholeEnvy w X 2 3 := fun hh => hT3 (Relation.ReflTransGen.tail hTI hh)
  have h32 : ¬ StrictWholeEnvy w X 3 2 := fun hh => hS2 (Relation.ReflTransGen.tail hSJ hh)
  have h0 := h.source_zero
  have h1 := h.source_one
  intro i j
  fin_cases i <;> fin_cases j <;> simp_all [StrictWholeEnvy]
  all_goals first | exact le_of_not_gt (h0 _) | exact le_of_not_gt (h1 _)

end

theorem threeOneTails_source_permutation
    (e : Equiv.Perm Agent) (he0 : e 0 = 0) (he1 : e 1 = 1) (i : Agent) :
    threeOneTails (e i) = threeOneTails i := by
  by_cases hi0 : i = 0
  · simp [hi0,he0]
  by_cases hi1 : i = 1
  · simp [hi1,he1]
  have h0 : e i ≠ 0 := fun hh => hi0 (e.injective (hh.trans he0.symm))
  have h1 : e i ≠ 1 := fun hh => hi1 (e.injective (hh.trans he1.symm))
  have hcases (a : Agent) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
    fin_cases a <;> decide
  have hi : i = 2 ∨ i = 3 := by
    rcases hcases i with hi | hi | hi | hi
    · exact False.elim (hi0 hi)
    · exact False.elim (hi1 hi)
    · exact Or.inl hi
    · exact Or.inr hi
  have he : e i = 2 ∨ e i = 3 := by
    rcases hcases (e i) with hi | hi | hi | hi
    · exact False.elim (h0 hi)
    · exact False.elim (h1 hi)
    · exact Or.inl hi
    · exact Or.inr hi
  rcases hi with rfl | rfl <;> rcases he with he | he <;> simp [he,threeOneTails]

/-- A source-fixing row permutation uses the bounded maximum derived
from the same transported lex maximum. The lower vector is the actual
old receipt vector, so no separate selector or new priority is needed. -/
theorem ScalarThreeOneContext.reindex_of_clans
    {v : Valuation} {native : Agent → Good} {x y : Good} {B : Finset Good}
    {z : Agent → ℝ} {priority : Equiv.Perm Agent} {base : Agent → Good} {low : Fin 5 → Good}
    {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : ScalarThreeOneContext (coreShift v B z) B base low lower X)
    (hc : ScalarClanContext v native x y B z priority X)
    (e : Equiv.Perm Agent) (he0 : e 0 = 0) (he1 : e 1 = 1) :
    ScalarThreeOneContext
      (coreShift (fun i g => v (e i) g) B (fun i => z (e i))) B
      (fun i => base (e i)) low
      (fun i => value (coreShift v B z) (e i) (X (e i))) (fun i => X (e i)) := by
  let hn := hc.reindex e
  refine {
    nonnegative := hn.shift_nonneg
    inventory := h.inventory.permute_cores e
    shape := ?_
    maximum := hn.bounded
    premium := hn.premium
    source_zero := ?_
    source_one := ?_
    only_sources := ?_ }
  · funext i
    rw [h.shape]
    simp only [threeOneOld,scalarLayoutBy,id_eq,threeOneTails_source_permutation e he0 he1 i]
  · intro i
    simpa [StrictWholeEnvy,value,coreShift,he0] using h.source_zero (e i)
  · intro i
    simpa [StrictWholeEnvy,value,coreShift,he1] using h.source_one (e i)
  · intro i hi
    have hi' : SeedSource (coreShift v B z) X (e i) :=
      (scalar_source_reindex (coreShift v B z) X e i).mp hi
    rcases h.only_sources (e i) hi' with hh | hh
    · exact Or.inl (e.injective (hh.trans he0.symm))
    · exact Or.inr (e.injective (hh.trans he1.symm))

/-- All source topologies are exhausted.  Shared cones are completed
immediately; the only remainder is the actual disjoint graph, after at
most swapping the two bare observers and their own receipt priority. -/
theorem ScalarThreeOneContext.normalize_of_clans
    {v : Valuation} {native : Agent → Good} {x y : Good} {B : Finset Good}
    {z : Agent → ℝ} {priority : Equiv.Perm Agent} {base : Agent → Good} {low : Fin 5 → Good}
    {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : ScalarThreeOneContext (coreShift v B z) B base low lower X)
    (hc : ScalarClanContext v native x y B z priority X) :
    (∃ Y, Complete Y ∧ LiteralEFX (coreShift v B z) Y ∧ oneCore B Y) ∨
      ∃ (e : Equiv.Perm Agent) (lower' : Agent → ℝ), e 0 = 0 ∧ e 1 = 1 ∧
        DisjointScalarClanContext (fun i g => v (e i) g) (fun i => native (e i)) x y B
          (fun i => z (e i)) (priority.trans e.symm) (fun i => base (e i)) low lower'
          (fun i => X (e i)) := by
  rcases h.source_topology with hT | hS | ⟨hS2,hT3⟩ | ⟨hS3,hT2⟩
  · exact Or.inl (h.complete_T_cone hT)
  · exact Or.inl (h.complete_S_cone hS)
  · right
    let e : Equiv.Perm Agent := Equiv.refl _
    let lower' := fun i => value (coreShift v B z) (e i) (X (e i))
    have hn := h.reindex_of_clans hc e rfl rfl
    refine ⟨e,lower',rfl,rfl,⟨hc.reindex e,hn,?_⟩⟩
    intro i j
    simpa [e,StrictWholeEnvy,value,coreShift] using h.graph_of_separated_sources hS2 hT3 i j
  · right
    let e : Equiv.Perm Agent := Equiv.swap 2 3
    let lower' := fun i => value (coreShift v B z) (e i) (X (e i))
    have he0 : e 0 = 0 := by decide
    have he1 : e 1 = 1 := by decide
    have he2 : e 2 = 3 := by decide
    have he3 : e 3 = 2 := by decide
    have hn := h.reindex_of_clans hc e he0 he1
    have hnS2 : ¬ Relation.ReflTransGen
        (StrictWholeEnvy (coreShift (fun i g => v (e i) g) B (fun i => z (e i))) (fun i => X (e i))) 0 2 := by
      intro hr
      have hh := (scalar_reach_rename_iff (StrictWholeEnvy (coreShift v B z) X) e 0 2).mp hr
      exact hS3 (by simpa only [he0,he2] using hh)
    have hnT3 : ¬ Relation.ReflTransGen
        (StrictWholeEnvy (coreShift (fun i g => v (e i) g) B (fun i => z (e i))) (fun i => X (e i))) 1 3 := by
      intro hr
      have hh := (scalar_reach_rename_iff (StrictWholeEnvy (coreShift v B z) X) e 1 3).mp hr
      exact hT2 (by simpa only [he1,he3] using hh)
    exact ⟨e,lower',he0,he1,⟨hc.reindex e,hn,hn.graph_of_separated_sources hnS2 hnT3⟩⟩

end Pro22TwoClans
