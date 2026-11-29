import EFXFourThird.DebtCycle

/-! The distinct inventory and receipt checks for the pinned mixed ordinary
and marked paths in four-paired-floors-complete.md. -/

namespace EFXFourThird

open EFXThirdMethod.Foundation

private theorem unique_mate
    {v : Valuation} {p : Agent → Good} {P : Agent → Finset Good} {g : Good}
    (hs : PairSeed v p P g) (i : Agent) {a : Good} (ha : a ∈ P i) :
    ∃ b ∈ P i, (P i).erase a = {b} := by
  have hc : ((P i).erase a).card = 1 := by
    rw [Finset.card_erase_of_mem ha, hs.size i]
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hc
  have hbe : b ∈ (P i).erase a := by rw [hb]; exact Finset.mem_singleton_self b
  exact ⟨b, Finset.mem_of_mem_erase hbe, hb⟩

/-- First place whole packets, then place the marks, then convert exactly
the terminal's unmarked physical mate to the new unallocated good. This is
the common inventory operation in the two mixed path branches. -/
theorem no_mixed_cash_permutation
    {v : Valuation} {p : Agent → Good} {P : Agent → Finset Good}
    {g : Good} {ρ : Agent}
    (hm : PriorityMaximal v p ρ P g) (a : Agent → Good)
    (ha : ∀ j, a j ∈ P j) (σ τ : Equiv.Perm Agent) (u : Agent)
    (hwhole : ∀ i, i ≠ u → τ i = i →
      value v i (P i) ≤ value v i (P (σ i)))
    (hmark : ∀ i, i ≠ u → τ i ≠ i → σ i = i ∧
      MarkDebt v P g (σ (τ i)) i (a (σ (τ i))))
    (hcash : MarkDebt v P g (σ (τ u)) u (a (σ (τ u)))) : False := by
  let w : Valuation := fun _ _ => 0
  let R : Agent → Finset Good := fun i => P (σ i)
  let m : Agent → Good := fun i => a (σ i)
  have hR : PairSeed w p R g := by
    apply hm.seed.reindex_with_floors σ
    intro i
    simp [w, value]
  have hmem : ∀ i, m i ∈ R i := fun i => ha (σ i)
  obtain ⟨b, hb, hmate⟩ := unique_mate hR u (hmem u)
  let S := markShift R m τ
  have hS : PairSeed w p S g := hR.mark_shift m hmem τ (by
    intro i
    simp [w, value])
  have hSu : S u = insert (m (τ u)) {b} := by
    change insert (m (τ u)) ((R u).erase (m u)) = _
    rw [hmate]
  have hbm : m (τ u) ≠ b := by
    intro h
    have hr : m (τ u) ∈ R u := h.symm ▸ hb
    have hu : τ u = u := hR.owner_unique (hmem (τ u)) hr
    have he : b ∈ (R u).erase (m u) := by simp [hmate]
    rw [hu] at h
    exact (Finset.mem_erase.mp he).1 h.symm
  have hbS : b ∈ S u := by simp [hSu]
  let Q := swapFree S u b g
  have hQ : PairSeed w p Q b := hS.swap_free hbS (by simp [w])
  have hQu : Q u = insert g {m (τ u)} := by
    simp only [Q, swapFree, ite_true]
    rw [hSu, Finset.erase_insert_of_ne hbm]
    simp
  have hgt : value v u (P u) < value v u (Q u) := by
    rw [hQu, value_insert]
    · simpa [m, value, add_comm] using hcash.2.2
    · simpa only [Finset.mem_singleton] using
        (hm.seed.member_ne_free (ha (σ (τ u)))).symm
  have hweak : ∀ i, value v i (P i) ≤ value v i (Q i) := by
    intro i
    by_cases hi : i = u
    · subst i
      exact hgt.le
    have hiQ : Q i = S i := by simp [Q, swapFree, hi]
    rw [hiQ]
    by_cases ht : τ i = i
    · have hSi : S i = R i := by
        change insert (m (τ i)) ((R i).erase (m i)) = R i
        rw [ht, Finset.insert_erase (hmem i)]
      rw [hSi]
      exact hwhole i hi ht
    · obtain ⟨he, hd⟩ := hmark i hi ht
      have hri : R i = P i := by change P (σ i) = P i; rw [he]
      have hmi : m i = a i := by change a (σ i) = a i; rw [he]
      obtain ⟨d, hdP, hdSingle⟩ := unique_mate hm.seed i (ha i)
      have hnd : m (τ i) ≠ d := by
        intro hh
        have hdd : d ∈ R i := by simpa [hri] using hdP
        exact ht (hR.owner_unique (hmem (τ i)) (hh.symm ▸ hdd))
      have hSi : S i = insert (m (τ i)) {d} := by
        change insert (m (τ i)) ((R i).erase (m i)) = _
        rw [hri, hmi, hdSingle]
      rw [hSi, value_insert]
      · change value v i (P i) ≤ v i (a (σ (τ i))) + value v i ({d} : Finset Good)
        have hdFloor := free_price_le_own_atom hm hdP
        rw [show value v i ({d} : Finset Good) = v i d by simp [value]]
        linarith [hd.2.2]
      · simpa only [Finset.mem_singleton] using hnd
  exact no_strict_pareto hm
    ⟨hQ.size, hQ.free, hQ.otherOwned, fun i => (hm.seed.native i).trans (hweak i)⟩
    hweak ⟨u, hgt⟩

/-- The exact mixed two-source repair: s owes a mark to t, t owes a
mark to u, and an ordinary s-to-u path avoids the other source t. -/
theorem no_mixed_two_source_chain
    {v : Valuation} {p : Agent → Good} {P : Agent → Finset Good}
    {g a b : Good} {ρ s t u : Agent}
    (hm : PriorityMaximal v p ρ P g)
    (hst : MarkDebt v P g s t a) (htu : MarkDebt v P g t u b)
    (L : List Agent) (hn : (s :: L).Nodup)
    (hc : List.IsChain (StrictWholeEnvy v P) (s :: L))
    (hl : L.getLastD s = u) (ht : t ∉ s :: L) : False := by
  classical
  let σ := pathPerm s L
  have hσu : σ u = s := by rw [← hl]; exact pathPerm_last s L
  have hσt : σ t = t := pathPerm_fix_outside s L t ht
  have htu' : t ≠ u := Ne.symm htu.1
  have hs' : t ≠ s := hst.1
  have hmarks : ∀ i : Agent, ∃ c, c ∈ P i := by
    intro i
    exact Finset.card_pos.mp (by rw [hm.seed.size i]; decide)
  choose c hmem using hmarks
  let m : Agent → Good := fun i => if i = s then a else if i = t then b else c i
  have hms : m s = a := by simp [m]
  have hmt : m t = b := by simp [m, hs']
  have hm' : ∀ i, m i ∈ P i := by
    intro i
    by_cases his : i = s
    · subst i
      simpa only [hms] using hst.2.1
    by_cases hit : i = t
    · subst i
      simpa only [hmt] using htu.2.1
    · simp [m, his, hit, hmem]
  apply no_mixed_cash_permutation hm m hm' σ (Equiv.swap t u) u
  · intro i hi hswap
    have hit : i ≠ t := by
      intro h
      subst i
      rw [Equiv.swap_apply_left] at hswap
      exact htu.1 hswap
    by_cases hh : i ∈ s :: L
    · exact (pathPerm_strict_before_last v P s L hn hc i hh
        (fun h => hi (h.trans hl))).le
    · change value v i (P i) ≤ value v i (P (pathPerm s L i))
      rw [pathPerm_fix_outside s L i hh]
  · intro i hi hswap
    have hit : i = t := by
      by_contra hh
      exact hswap (Equiv.swap_apply_of_ne_of_ne hh hi)
    subst i
    simp only [hσt, Equiv.swap_apply_left, hσu, hms, true_and]
    exact hst
  · simpa only [Equiv.swap_apply_right, hσt, hmt] using htu

private theorem debt_path_to_exception
    {v : Valuation} {p : Agent → Good} {P : Agent → Finset Good}
    {g : Good} {ρ c : Agent}
    (hm : PriorityMaximal v p ρ P g)
    (hout : ∀ i, i ≠ c → ∃ j, DebtEdge v P g i j) (t : Agent) (ht : t ≠ c) :
    Relation.TransGen (DebtEdge v P g) t c := by
  let R := fun i j : Agent => Relation.TransGen (DebtEdge v P g) j i
  have : IsTrans Agent R := ⟨fun _ _ _ h₁ h₂ => h₂.trans h₁⟩
  have : Std.Irrefl R := ⟨debt_acyclic hm⟩
  have hw : WellFounded R := Finite.wellFounded_of_trans_of_irrefl R
  refine hw.induction (C := fun i => i ≠ c → Relation.TransGen (DebtEdge v P g) i c) t ?_ ht
  intro i ih hi
  obtain ⟨j, hj⟩ := hout i hi
  by_cases h : j = c
  · subst j
    exact Relation.TransGen.single hj
  · exact Relation.TransGen.head hj (ih j (Relation.TransGen.single hj) h)

/-- Exact three-source repair. Follow the chosen debt path from the ordinary
predecessor of the one nonsource to that nonsource. The predecessor takes
the nonsource's whole packet; the last debt is cashed against the free good.
This is the same compressed cycle with its unique compressed edge opened. -/
theorem pair_seed_three_sources
    {v : Valuation} {p : Agent → Good} {P : Agent → Finset Good}
    {g : Good} {ρ c : Agent} (hm : PriorityMaximal v p ρ P g)
    (hn : Nonnegative v) (hp : ∀ i, Favorite v i (p i))
    (hc : ¬ SeedSource v P c) (hsource : ∀ i, i ≠ c → SeedSource v P i) :
    CanAppend v P g := by
  classical
  by_contra hf
  have hout : ∀ i, i ≠ c → ∃ j, DebtEdge v P g i j := by
    intro i hi
    rcases source_append_or_mark_debt v hn p hp P g hm.seed i (hsource i hi) with hh | hd
    · exact False.elim (hf ⟨i, hh⟩)
    · exact hd
  have hex : ∃ t, StrictWholeEnvy v P t c := by
    by_contra! h
    exact hc h
  obtain ⟨t, htcEnv⟩ := hex
  have htc : t ≠ c := by
    intro h
    subst t
    exact lt_irrefl _ htcEnv
  obtain ⟨L, hnL, hcL, hL⟩ :=
    simple_chain_of_transGen (debt_path_to_exception hm hout t htc) htc
  let η := pathPerm t L
  let σ := Equiv.swap t c
  let τ := (σ.trans η).symm
  have hσt : σ t = c := Equiv.swap_apply_left t c
  have hτeq : ∀ i, η (σ (τ i)) = i := (σ.trans η).apply_symm_apply
  have hηc : η c = t := by rw [← hL]; exact pathPerm_last t L
  have hτt : τ t = t := by
    apply (σ.trans η).injective
    rw [Equiv.apply_symm_apply]
    change t = η (σ t)
    rw [hσt, hηc]
  have hmarkexists : ∀ j : Agent, ∃ a, a ∈ P j ∧
      (j ∈ t :: L → j ≠ c → MarkDebt v P g j (η j) a) := by
    intro j
    by_cases h : j ∈ t :: L ∧ j ≠ c
    · have hd := pathPerm_relation_before_last (DebtEdge v P g) t L hnL hcL j h.1
        (fun hh => h.2 (hh.trans hL))
      obtain ⟨a, ha⟩ := hd
      exact ⟨a, ha.2.1, fun _ _ => ha⟩
    · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [hm.seed.size j]; decide)
      exact ⟨a, ha, fun hj hjc => False.elim (h ⟨hj, hjc⟩)⟩
  choose a ha hmarks using hmarkexists
  have debtAt : ∀ i, i ≠ t → (i = c ∨ τ i ≠ i) →
      MarkDebt v P g (σ (τ i)) i (a (σ (τ i))) := by
    intro i hit hmoved
    let j := σ (τ i)
    have hηj : η j = i := hτeq i
    have hjc : j ≠ c := by
      intro he
      rw [he, hηc] at hηj
      exact hit hηj.symm
    have hjmem : j ∈ t :: L := by
      by_contra hh
      have hji : j = i := (pathPerm_fix_outside t L j hh).symm.trans hηj
      have hic : i ≠ c := fun he => hjc (hji.trans he)
      have hs : σ i = i := Equiv.swap_apply_of_ne_of_ne hit hic
      have hfixed : τ i = i := σ.injective (hji.trans hs.symm)
      exact (hmoved.resolve_left hic) hfixed
    simpa only [hηj] using hmarks j hjmem hjc
  apply no_mixed_cash_permutation hm a ha σ τ c
  · intro i hic _
    by_cases hit : i = t
    · subst i
      rw [hσt]
      exact htcEnv.le
    · rw [show σ i = i from Equiv.swap_apply_of_ne_of_ne hit hic]
  · intro i hic hτi
    have hit : i ≠ t := by intro he; subst i; exact hτi hτt
    exact ⟨Equiv.swap_apply_of_ne_of_ne hit hic, debtAt i hit (Or.inr hτi)⟩
  · exact debtAt c (Ne.symm htc) (Or.inl rfl)

end EFXFourThird
