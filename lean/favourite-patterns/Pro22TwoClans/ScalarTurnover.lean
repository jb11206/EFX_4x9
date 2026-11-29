import Pro22TwoClans.ScalarLayouts

/-!
# Two-packet scalar turnover from a pooled physical source stock

Unlike the two-free-low crossed-reset lemma, this move may transfer an
old low from one source's packet to the other new packet.  The source
pool, the one fresh physical label, disjoint new packets, retained cores,
and literal head prices are all checked explicitly.

                                         
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

def pooledTurnover (X : Agent → Finset Good) (e : Equiv.Perm Agent)
    (i j : Agent) (Q R : Finset Good) : Agent → Finset Good :=
  fun k => if k = i then Q else if k = j then R else X (e k)

theorem pooled_turnover_state
    {B : Finset Good} {X : Agent → Finset Good} (hX : PartialCoreState B X)
    (s t i j : Agent) (hij : i ≠ j) (e : Equiv.Perm Agent)
    (hei : e i = s) (hej : e j = t) (Q R : Finset Good) (q : Good)
    (hq : ∀ k, q ∉ X k)
    (hstock : Q ∪ R ⊆ insert q (X s ∪ X t)) (hQR : Disjoint Q R)
    (hQc : ∃! c, c ∈ B ∧ c ∈ Q) (hRc : ∃! c, c ∈ B ∧ c ∈ R)
    (hkeep : ∀ c ∈ B, c ∈ X s ∪ X t → c ∈ Q ∪ R) :
    PartialCoreState B (pooledTurnover X e i j Q R) := by
  have other_s (k : Agent) (hki : k ≠ i) : e k ≠ s := by
    intro he
    exact hki (e.injective (he.trans hei.symm))
  have other_t (k : Agent) (hkj : k ≠ j) : e k ≠ t := by
    intro he
    exact hkj (e.injective (he.trans hej.symm))
  have other_dis (k : Agent) (hki : k ≠ i) (hkj : k ≠ j) :
      Disjoint (Q ∪ R) (X (e k)) := by
    apply Finset.disjoint_left.mpr
    intro g hg hOld
    rcases Finset.mem_insert.mp (hstock hg) with he | hh
    · exact hq (e k) (he ▸ hOld)
    · rcases Finset.mem_union.mp hh with hs | ht
      · exact Finset.disjoint_left.mp (hX.disjoint s (e k) (other_s k hki).symm) hs hOld
      · exact Finset.disjoint_left.mp (hX.disjoint t (e k) (other_t k hkj).symm) ht hOld
  have Qdis (k : Agent) (hki : k ≠ i) (hkj : k ≠ j) : Disjoint Q (X (e k)) := by
    apply Finset.disjoint_left.mpr
    intro g hg hh
    exact Finset.disjoint_left.mp (other_dis k hki hkj) (Finset.mem_union_left _ hg) hh
  have Rdis (k : Agent) (hki : k ≠ i) (hkj : k ≠ j) : Disjoint R (X (e k)) := by
    apply Finset.disjoint_left.mpr
    intro g hg hh
    exact Finset.disjoint_left.mp (other_dis k hki hkj) (Finset.mem_union_right _ hg) hh
  constructor
  · intro k
    by_cases hki : k = i
    · subst k
      simpa [pooledTurnover] using hQc
    by_cases hkj : k = j
    · subst k
      simpa [pooledTurnover,hij.symm] using hRc
    · simpa [pooledTurnover,hki,hkj] using hX.cores (e k)
  · intro k l hkl
    by_cases hki : k = i
    · subst k
      by_cases hlj : l = j
      · subst l
        simpa [pooledTurnover,hij.symm] using hQR
      · simpa [pooledTurnover,hkl.symm,hlj] using Qdis l hkl.symm hlj
    by_cases hkj : k = j
    · subst k
      by_cases hli : l = i
      · subst l
        simpa [pooledTurnover,hij.symm] using hQR.symm
      · simpa [pooledTurnover,hij.symm,hli,hkl.symm] using Rdis l hli hkl.symm
    by_cases hli : l = i
    · subst l
      simpa [pooledTurnover,hki,hkj] using (Qdis k hki hkj).symm
    by_cases hlj : l = j
    · subst l
      simpa [pooledTurnover,hki,hkj,hij.symm] using (Rdis k hki hkj).symm
    · simpa [pooledTurnover,hki,hkj,hli,hlj] using
        hX.disjoint (e k) (e l) (fun he => hkl (e.injective he))
  · intro g hg
    obtain ⟨k,hk⟩ := hX.coreOwned g hg
    by_cases hpool : k = s ∨ k = t
    · have hOld : g ∈ X s ∪ X t := by
        rcases hpool with rfl | rfl
        · exact Finset.mem_union_left _ hk
        · exact Finset.mem_union_right _ hk
      rcases Finset.mem_union.mp (hkeep g hg hOld) with hQ | hR
      · exact ⟨i,by simpa [pooledTurnover] using hQ⟩
      · exact ⟨j,by simpa [pooledTurnover,hij.symm] using hR⟩
    · have hki : e.symm k ≠ i := by
        intro he
        have hh : k = s := by simpa [hei] using congrArg e he
        exact hpool (Or.inl hh)
      have hkj : e.symm k ≠ j := by
        intro he
        have hh : k = t := by simpa [hej] using congrArg e he
        exact hpool (Or.inr hh)
      exact ⟨e.symm k,by simpa [pooledTurnover,hki,hkj] using hk⟩

theorem pooled_turnover_load
    (X : Agent → Finset Good) (s t i j : Agent) (hij : i ≠ j)
    (e : Equiv.Perm Agent) (hei : e i = s) (hej : e j = t)
    (Q R : Finset Good) (hQ : Q.card ≤ (X s).card) (hR : R.card ≤ (X t).card) :
    physicalLoad (pooledTurnover X e i j Q R) ≤ physicalLoad X := by
  rw [← physicalLoad_permute X e]
  unfold physicalLoad
  apply Finset.sum_le_sum
  intro k _
  by_cases hki : k = i
  · subst k
    simpa [pooledTurnover,hei] using hQ
  by_cases hkj : k = j
  · subst k
    simpa [pooledTurnover,hij.symm,hej] using hR
  · simp [pooledTurnover,hki,hkj]

theorem pooled_turnover_literalEFX
    (w : Valuation) (X : Agent → Finset Good) (hE : LiteralEFX w X)
    (e : Equiv.Perm Agent) (i j : Agent) (Q R : Finset Good)
    (hQ : OldPaidHeads w X Q) (hR : OldPaidHeads w X R)
    (hgains : ∀ k, value w k (X k) ≤ value w k (pooledTurnover X e i j Q R k)) :
    LiteralEFX w (pooledTurnover X e i j Q R) := by
  intro k l g hg
  by_cases hli : l = i
  · subst l
    have hh : g ∈ Q := by simpa [pooledTurnover] using hg
    simpa [pooledTurnover] using (hQ k g hh).trans (hgains k)
  by_cases hlj : l = j
  · subst l
    have hh : g ∈ R := by simpa [pooledTurnover,hli] using hg
    simpa [pooledTurnover,hli] using (hR k g hh).trans (hgains k)
  · have hh : g ∈ X (e l) := by simpa [pooledTurnover,hli,hlj] using hg
    simpa [pooledTurnover,hli,hlj] using (hE k (e l) g hh).trans (hgains k)

theorem source_reachable_only_itself
    (w : Valuation) (X : Agent → Finset Good) (s t : Agent)
    (ht : SeedSource w X t) (hr : Relation.ReflTransGen (StrictWholeEnvy w X) s t) : s = t := by
  cases hr with
  | refl => rfl
  | @tail u _ _ he => exact False.elim (ht u he)

end Pro22TwoClans
