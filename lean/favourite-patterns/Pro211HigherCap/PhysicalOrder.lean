import EFXFourThird.ThreeAnchorRouter

/-!
Physical selections for the higher detached-cap branch.
Good = Fin 9 has the checkpoint's fixed physical tie order. All value
comparisons are weak. UNCHECKED SOURCE.
-/

namespace Pro211HigherCap
open EFXFourThird

structure FirstMax (v : Valuation) (i : Agent) (S : Finset Good)
    (a : Good) : Prop where
  mem : a ∈ S
  greatest : ∀ t ∈ S, v i t ≤ v i a
  first : ∀ t ∈ S, v i a ≤ v i t → a ≤ t

theorem exists_firstMax (v : Valuation) (i : Agent) (S : Finset Good)
    (hS : S.Nonempty) : ∃ a, FirstMax v i S a := by
  classical
  obtain ⟨p,hp,hmax⟩ := Finset.exists_max_image S (v i) hS
  let T := S.filter (fun g => v i g = v i p)
  have hT : T.Nonempty := ⟨p,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩
  obtain ⟨a,ha,hmin⟩ := Finset.exists_min_image T (fun g : Good => g) hT
  have haS : a ∈ S := (Finset.mem_filter.mp ha).1
  have hav : v i a = v i p := (Finset.mem_filter.mp ha).2
  refine ⟨a,haS,?_,?_⟩
  · intro t ht
    rw [hav]
    exact hmax t ht
  · intro t ht hle
    apply hmin t
    apply Finset.mem_filter.mpr
    refine ⟨ht,le_antisymm (hmax t ht) ?_⟩
    simpa only [hav] using hle

theorem FirstMax.unique {v : Valuation} {i : Agent} {S : Finset Good}
    {a b : Good} (ha : FirstMax v i S a) (hb : FirstMax v i S b) : a = b := by
  apply le_antisymm
  · exact ha.first b hb.mem (hb.greatest a ha.mem)
  · exact hb.first a ha.mem (ha.greatest b hb.mem)

theorem exists_first_top_two (v : Valuation) (i : Agent) (L : Finset Good)
    (hL : 2 ≤ L.card) :
    ∃ p q, TopTwo v i L p q ∧ FirstMax v i L p ∧
      FirstMax v i (L.erase p) q := by
  classical
  obtain ⟨p,hp⟩ := exists_firstMax v i L (Finset.card_pos.mp (by omega))
  have hrest : (L.erase p).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hp.mem]
    omega
  obtain ⟨q,hq⟩ := exists_firstMax v i (L.erase p) hrest
  refine ⟨p,q,?_,hp,hq⟩
  exact ⟨hp.mem,Finset.mem_of_mem_erase hq.mem,
    (Finset.mem_erase.mp hq.mem).1.symm,hp.greatest,hq.greatest⟩

/-- Prefer a common C/D maximum when it exists; then use the first physical
label among those common maxima. Otherwise use C's first physical maximum. -/
structure PreferredCMaximum (v : Valuation) (S : Finset Good)
    (a : Good) : Prop where
  mem : a ∈ S
  c_greatest : ∀ t ∈ S, v 2 t ≤ v 2 a
  d_if_common :
    (∃ g ∈ S, (∀ t ∈ S, v 2 t ≤ v 2 g) ∧
      (∀ t ∈ S, v 3 t ≤ v 3 g)) →
    ∀ t ∈ S, v 3 t ≤ v 3 a
  first_common : ∀ g ∈ S,
    (∀ t ∈ S, v 2 t ≤ v 2 g) →
    (∀ t ∈ S, v 3 t ≤ v 3 g) → a ≤ g
  first_if_no_common :
    (¬ ∃ g ∈ S, (∀ t ∈ S, v 2 t ≤ v 2 g) ∧
      (∀ t ∈ S, v 3 t ≤ v 3 g)) → FirstMax v 2 S a

theorem exists_preferredCMaximum (v : Valuation) (S : Finset Good)
    (hS : S.Nonempty) : ∃ a, PreferredCMaximum v S a := by
  classical
  by_cases hcommon : ∃ g ∈ S, (∀ t ∈ S, v 2 t ≤ v 2 g) ∧
      (∀ t ∈ S, v 3 t ≤ v 3 g)
  · let T := S.filter (fun g => (∀ t ∈ S, v 2 t ≤ v 2 g) ∧
        (∀ t ∈ S, v 3 t ≤ v 3 g))
    have hT : T.Nonempty := by
      obtain ⟨g,hg,hc,hd⟩ := hcommon
      exact ⟨g,Finset.mem_filter.mpr ⟨hg,hc,hd⟩⟩
    obtain ⟨a,ha,hmin⟩ := Finset.exists_min_image T (fun g : Good => g) hT
    obtain ⟨haS,hc,hd⟩ := Finset.mem_filter.mp ha
    refine ⟨a,haS,hc,?_,?_,?_⟩
    · intro _
      exact hd
    · intro g hg hgc hgd
      exact hmin g (Finset.mem_filter.mpr ⟨hg,hgc,hgd⟩)
    · intro hno
      exact False.elim (hno hcommon)
  · obtain ⟨a,ha⟩ := exists_firstMax v 2 S hS
    refine ⟨a,ha.mem,ha.greatest,?_,?_,?_⟩
    · intro hc
      exact False.elim (hcommon hc)
    · intro g hg hc hd
      exact False.elim (hcommon ⟨g,hg,hc,hd⟩)
    · intro _
      exact ha

theorem exists_c_maximum_preferring_common (v : Valuation) (S : Finset Good)
    (hS : S.Nonempty) :
    ∃ a ∈ S, (∀ t ∈ S, v 2 t ≤ v 2 a) ∧
      ((∃ g ∈ S, (∀ t ∈ S, v 2 t ≤ v 2 g) ∧
        (∀ t ∈ S, v 3 t ≤ v 3 g)) →
        ∀ t ∈ S, v 3 t ≤ v 3 a) := by
  obtain ⟨a,ha⟩ := exists_preferredCMaximum v S hS
  exact ⟨a,ha.mem,ha.c_greatest,ha.d_if_common⟩

end Pro211HigherCap
