import EFXFourThird.EnvyGraph

/-! Actual marked-pair cycles in the pinned four-pair completion. -/

namespace EFXFourThird

open EFXThirdMethod.Foundation

def DebtEdge (v : Valuation) (P : Agent → Finset Good)
    (g : Good) (s i : Agent) : Prop :=
  ∃ a, MarkDebt v P g s i a

def markShift (P : Agent → Finset Good) (a : Agent → Good)
    (σ : Equiv.Perm Agent) : Agent → Finset Good :=
  fun i => insert (a (σ i)) ((P i).erase (a i))

private theorem mark_not_mate
    {v : Valuation} {p : Agent → Good} {P : Agent → Finset Good} {g : Good}
    (hs : PairSeed v p P g) (a : Agent → Good) (ha : ∀ i, a i ∈ P i)
    (i j : Agent) : a j ∉ (P i).erase (a i) := by
  intro h
  have hji : j = i := hs.owner_unique (ha j) (Finset.mem_of_mem_erase h)
  subst j
  exact (Finset.mem_erase.mp h).1 rfl

theorem PairSeed.mark_shift
    {v : Valuation} {p : Agent → Good} {P : Agent → Finset Good} {g : Good}
    (hs : PairSeed v p P g) (a : Agent → Good) (ha : ∀ i, a i ∈ P i)
    (σ : Equiv.Perm Agent)
    (hfloor : ∀ i, v i (p i) ≤ value v i (markShift P a σ i)) :
    PairSeed v p (markShift P a σ) g := by
  have haInj : Function.Injective a := by
    intro i j h
    exact hs.owner_unique (ha i) (h.symm ▸ ha j)
  constructor
  · intro i
    unfold markShift
    rw [Finset.card_insert_of_notMem (mark_not_mate hs a ha i (σ i)),
      Finset.card_erase_of_mem (ha i), hs.size i]
  · intro i h
    rcases Finset.mem_insert.mp h with hh | hm
    · exact hs.free (σ i) (hh.symm ▸ ha (σ i))
    · exact hs.free i (Finset.mem_of_mem_erase hm)
  · intro x hfree
    by_cases hx : ∃ j, x = a j
    · obtain ⟨j, rfl⟩ := hx
      refine ⟨σ.symm j, ?_, ?_⟩
      · simp [markShift]
      · intro i hi
        have he : a j = a (σ i) :=
          (Finset.mem_insert.mp hi).resolve_right (mark_not_mate hs a ha i j)
        apply σ.injective
        simpa using (haInj he).symm
    · have hx' : ∀ i, x ≠ a i := fun i he => hx ⟨i, he⟩
      have he : ∀ i, x ∈ markShift P a σ i ↔ x ∈ P i := by
        intro i
        constructor
        · intro hm
          exact Finset.mem_of_mem_erase ((Finset.mem_insert.mp hm).resolve_left (hx' (σ i)))
        · intro hi
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hx' i, hi⟩)
      obtain ⟨i, hi, hu⟩ := hs.otherOwned x hfree
      exact ⟨i, (he i).mpr hi, fun j hj => hu j ((he j).mp hj)⟩
  · exact hfloor

private theorem mate_price_le
    {v : Valuation} {p : Agent → Good} {P : Agent → Finset Good} {g : Good}
    {ρ : Agent} (hm : PriorityMaximal v p ρ P g) (i : Agent)
    (a : Good) (ha : a ∈ P i) :
    v i g ≤ value v i ((P i).erase a) := by
  have hc : ((P i).erase a).card = 1 := by
    rw [Finset.card_erase_of_mem ha, hm.seed.size i]
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hc
  have hbe : b ∈ (P i).erase a := by rw [hb]; exact Finset.mem_singleton_self b
  have hbp : b ∈ P i := Finset.mem_of_mem_erase hbe
  simpa [hb, value] using (free_price_le_own_atom hm hbp)

theorem no_marked_debt_permutation
    {v : Valuation} {p : Agent → Good} {P : Agent → Finset Good}
    {g : Good} {ρ : Agent}
    (hm : PriorityMaximal v p ρ P g) (a : Agent → Good) (ha : ∀ i, a i ∈ P i)
    (σ : Equiv.Perm Agent) (hmoves : ∀ i, σ i ≠ i → MarkDebt v P g (σ i) i (a (σ i)))
    (hnontriv : ∃ i, σ i ≠ i) : False := by
  have hstrong : ∀ i, σ i ≠ i →
      value v i (P i) < value v i (markShift P a σ i) := by
    intro i hi
    have hd := (hmoves i hi).2.2
    have hmate := mate_price_le hm i (a i) (ha i)
    unfold markShift
    rw [value_insert v i (a (σ i)) ((P i).erase (a i))
      (mark_not_mate hm.seed a ha i (σ i))]
    linarith
  have hweak : ∀ i, value v i (P i) ≤ value v i (markShift P a σ i) := by
    intro i
    by_cases hi : σ i = i
    · unfold markShift
      rw [hi, Finset.insert_erase (ha i)]
    · exact (hstrong i hi).le
  have hnew : PairSeed v p (markShift P a σ) g :=
    hm.seed.mark_shift a ha σ (fun i => (hm.seed.native i).trans (hweak i))
  obtain ⟨i, hi⟩ := hnontriv
  exact no_strict_pareto hm hnew hweak ⟨i, hstrong i hi⟩

private theorem no_simple_debt_cycle
    {v : Valuation} {p : Agent → Good} {P : Agent → Finset Good}
    {g : Good} {ρ : Agent}
    (hm : PriorityMaximal v p ρ P g)
    (s : Agent) (L : List Agent) (hn : (s :: L).Nodup)
    (hc : List.IsChain (DebtEdge v P g) (s :: L))
    (hclose : DebtEdge v P g (L.getLastD s) s) : False := by
  classical
  let σ := pathPerm s L
  have hmove : ∀ i, σ i ≠ i → DebtEdge v P g i (σ i) := by
    intro i hi
    by_cases hil : i = L.getLastD s
    · subst i
      change DebtEdge v P g (L.getLastD s) (pathPerm s L (L.getLastD s))
      simpa only [pathPerm_last] using hclose
    · have him : i ∈ s :: L := by
        by_contra hh
        exact hi (pathPerm_fix_outside s L i hh)
      exact pathPerm_relation_before_last (DebtEdge v P g) s L hn hc i him hil
  have hmarks : ∀ i : Agent, ∃ a, a ∈ P i ∧
      (σ i ≠ i → MarkDebt v P g i (σ i) a) := by
    intro i
    by_cases hi : σ i ≠ i
    · obtain ⟨a, ha⟩ := hmove i hi
      exact ⟨a, ha.2.1, fun _ => ha⟩
    · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [hm.seed.size i]; decide)
      exact ⟨a, ha, fun h => False.elim (hi h)⟩
  choose a ha hmoves using hmarks
  have invMoves : ∀ i, σ.symm i ≠ i → MarkDebt v P g (σ.symm i) i (a (σ.symm i)) := by
    intro i hi
    have hfor : σ (σ.symm i) ≠ σ.symm i := by
      rw [Equiv.apply_symm_apply]
      exact Ne.symm hi
    simpa only [Equiv.apply_symm_apply] using hmoves (σ.symm i) hfor
  have hnontriv : ∃ i, σ.symm i ≠ i := by
    obtain ⟨_, hd⟩ := hclose
    refine ⟨s, ?_⟩
    have hls : σ (L.getLastD s) = s := pathPerm_last s L
    rw [← hls, Equiv.symm_apply_apply]
    exact Ne.symm (by simpa only [hls] using hd.1)
  exact no_marked_debt_permutation hm a ha σ.symm invMoves hnontriv

theorem debt_acyclic
    {v : Valuation} {p : Agent → Good} {P : Agent → Finset Good}
    {g : Good} {ρ : Agent} (hm : PriorityMaximal v p ρ P g) :
    ∀ i : Agent, ¬ Relation.TransGen (DebtEdge v P g) i i := by
  intro i h
  cases h with
  | single he => obtain ⟨_, hd⟩ := he; exact hd.1 rfl
  | @tail j _ hr he =>
    obtain ⟨a, hd⟩ := he
    obtain ⟨L, hn, hc, hl⟩ := simple_chain_of_transGen hr hd.1
    exact no_simple_debt_cycle hm i L hn hc (by rw [hl]; exact ⟨a, hd⟩)

theorem pair_seed_all_sources
    {v : Valuation} {p : Agent → Good} {P : Agent → Finset Good}
    {g : Good} {ρ : Agent} (hm : PriorityMaximal v p ρ P g)
    (hn : Nonnegative v) (hp : ∀ i, Favorite v i (p i))
    (hsource : ∀ i, SeedSource v P i) :
    CanAppend v P g := by
  classical
  by_contra hf
  have hout : ∀ i, ∃ j, DebtEdge v P g i j := by
    intro i
    rcases source_append_or_mark_debt v hn p hp P g hm.seed i (hsource i) with hh | hd
    · exact False.elim (hf ⟨i, hh⟩)
    · exact hd
  let R := fun i j : Agent => Relation.TransGen (DebtEdge v P g) j i
  have : IsTrans Agent R := ⟨fun _ _ _ h1 h2 => h2.trans h1⟩
  have : Std.Irrefl R := ⟨debt_acyclic hm⟩
  have hw : WellFounded R := Finite.wellFounded_of_trans_of_irrefl R
  refine hw.induction (C := fun _ => False) (0 : Agent) ?_
  intro i ih
  obtain ⟨j, hj⟩ := hout i
  exact ih j (Relation.TransGen.single hj)

end EFXFourThird
