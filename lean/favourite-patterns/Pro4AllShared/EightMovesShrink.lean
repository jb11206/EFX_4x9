import Pro4AllShared.EightGraphSelected

/-! Actual seven-state realization of a source circuit that shrinks T.
Every zero terminal is an old pair row and retains its own omitted atom;
the terminal carrying the rotated T uses x and frees the two old T refunds. -/

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

theorem EightMaximum.complete_of_shrunk_cash_permutation
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t : Agent} {x : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e) (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x)
    (a : Agent → Good) (ha : ∀ j, a j ∈ X j)
    (σ τ : Equiv.Perm Agent) (u : Agent) (hreturn : σ u = t)
    (hfixR : τ (σ.symm r) = σ.symm r)
    (hwhole : ∀ i, i ≠ u → τ i = i → σ i ≠ i → StrictWholeEnvy v X i (σ i))
    (hmark : ∀ i, i ≠ u → τ i ≠ i → σ i = i ∧
      MarkDebt v X x (σ (τ i)) i (a (σ (τ i))))
    (hcash : MarkDebt v X x (σ (τ u)) u (a (σ (τ u)))) : HasCompleteEFX v := by
  classical
  let R : Agent → Finset Good := fun i => X (σ i)
  let M : Agent → Good := fun i => a (σ i)
  let S := markShift R M τ
  have hR := (EightFrame.ofLocal hm.state).reindex σ
  have hM : ∀ i, M i ∈ R i := fun i => ha (σ i)
  have htri : σ.symm t = u := by rw [← hreturn]; simp
  have hS : EightFrame e S (σ.symm r) u x := by
    simpa only [htri] using hR.markShift M hM τ hfixR
  have hcashMem : M (τ u) ∈ S u := by simp [S, markShift]
  let Y := takeMarkWithFree S u (M (τ u)) x
  have hYu : Y u = {M (τ u), x} := by simp [Y, takeMarkWithFree]
  have hmx : M (τ u) ≠ x := by
    simpa [M] using hm.state.inventory.not_free_of_mem (ha (σ (τ u)))
  have hcashGain : value v u (X u) < value v u (Y u) := by
    rw [hYu]
    simpa [M, value, hmx] using hcash.2.2
  have hmarkGain : ∀ i, i ≠ u → τ i ≠ i →
      value v i (X i) < value v i (Y i) := by
    intro i hi ht
    obtain ⟨hσi, hd⟩ := hmark i hi ht
    have hir : i ≠ r := by
      intro hh
      subst i
      have hr' : σ.symm r = r := by
        apply σ.injective
        simpa using hσi.symm
      rw [hr'] at hfixR
      exact ht hfixR
    have hit : i ≠ t := by
      intro hh
      subst i
      exact hi (σ.injective (hσi.trans hreturn.symm))
    have hri : R i = X i := by simp [R, hσi]
    have hmi : M i = a i := by simp [M, hσi]
    change value v i (X i) < value v i (takeMarkWithFree S u (M (τ u)) x i)
    simp only [takeMarkWithFree, if_neg hi]
    change value v i (X i) < value v i (insert (M (τ i)) ((R i).erase (M i)))
    rw [value_insert v i (M (τ i)) ((R i).erase (M i))
      (hR.inventory.mark_not_mate M hM i (τ i)), hri, hmi]
    have hmate := hm.pair_free_price_le_mate hn hf hir hit (ha i)
    change value v i (X i) < v i (a (σ (τ i))) + value v i ((X i).erase (a i))
    linarith [hd.2.2]
  have hsame : ∀ i, i ≠ u → τ i = i → Y i = X (σ i) := by
    intro i hi ht
    change takeMarkWithFree S u (M (τ u)) x i = X (σ i)
    simp only [takeMarkWithFree, if_neg hi]
    change insert (M (τ i)) ((R i).erase (M i)) = R i
    rw [ht, Finset.insert_erase (hM i)]
  have hmono : ∀ i, value v i (X i) ≤ value v i (Y i) := by
    intro i
    by_cases hi : i = u
    · subst i
      exact hcashGain.le
    by_cases ht : τ i = i
    · rw [hsame i hi ht]
      by_cases hs : σ i = i
      · rw [hs]
      · exact (hwhole i hi ht hs).le
    · exact (hmarkGain i hi ht).le
  have h7 := hS.cropTriple_to_seven hn hf hcashMem
    (fun i => (hm.state.floor i).trans (hmono i))
  have htGain : value v t (X t) < value v t (Y t) := by
    by_cases htu : t = u
    · simpa only [htu] using hcashGain
    · have hσt : σ t ≠ t := by
        intro hh
        exact htu (σ.injective (hh.trans hreturn.symm))
      have hτt : τ t = t := by
        by_contra hτt
        exact hσt (hmark t htu hτt).1
      rw [hsame t htu hτt]
      exact hwhole t htu hτt hσt
  exact hm.complete_of_monotone_seven hn he hf h7 hmono htGain

/-- The three-source unsafe circuit with the T path possibly empty.
T sends a true mixed mark to D, D sends one to B, and B sends one to K in
the T cone. The intermediate allocation is a literal monotone seven. -/
theorem EightMaximum.complete_of_unsafe_three_source_permutation
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B D K : Agent} {x p q m : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e) (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x)
    (hBr : B ≠ r) (hBt : B ≠ t) (hDr : D ≠ r) (hDt : D ≠ t) (hBD : B ≠ D)
    (hTD : MarkDebt v X x t D m) (hDB : MarkDebt v X x D B q)
    (hBK : MarkDebt v X x B K p)
    (σ : Equiv.Perm Agent) (hσK : σ K = t) (hσB : σ B = B) (hσD : σ D = D)
    (hpath : ∀ i, i ≠ K → σ i ≠ i → StrictWholeEnvy v X i (σ i)) :
    HasCompleteEFX v := by
  classical
  have hKB : K ≠ B := hBK.1
  have hKD : K ≠ D := by
    intro hh
    subst K
    rw [hσD] at hσK
    exact hDt hσK
  have hmarks : ∀ i : Agent, ∃ a, a ∈ X i :=
    fun i => (EightFrame.ofLocal hm.state).nonempty i
  choose c hc using hmarks
  let a : Agent → Good := fun i =>
    if i = t then m else if i = B then p else if i = D then q else c i
  have hat : a t = m := by simp [a]
  have haB : a B = p := by simp [a, hBt]
  have haD : a D = q := by simp [a, hDt, hBD.symm]
  have ha : ∀ i, a i ∈ X i := by
    intro i
    by_cases hit : i = t
    · subst i
      simpa only [hat] using hTD.2.1
    by_cases hiB : i = B
    · subst i
      simpa only [haB] using hBK.2.1
    by_cases hiD : i = D
    · subst i
      simpa only [haD] using hDB.2.1
    · simp [a, hit, hiB, hiD, hc]
  let τ : Equiv.Perm Agent := (Equiv.swap B K).trans (Equiv.swap D K)
  have hτB : τ B = D := by
    change (Equiv.swap D K) ((Equiv.swap B K) B) = D
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
  have hτD : τ D = K := by
    change (Equiv.swap D K) ((Equiv.swap B K) D) = K
    rw [Equiv.swap_apply_of_ne_of_ne hBD.symm hKD.symm, Equiv.swap_apply_left]
  have hτK : τ K = B := by
    change (Equiv.swap D K) ((Equiv.swap B K) K) = B
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hBD hKB.symm]
  have hτfix : ∀ i, i ≠ B → i ≠ D → i ≠ K → τ i = i := by
    intro i hiB hiD hiK
    change (Equiv.swap D K) ((Equiv.swap B K) i) = i
    rw [Equiv.swap_apply_of_ne_of_ne hiB hiK,
      Equiv.swap_apply_of_ne_of_ne hiD hiK]
  have hbareB : σ.symm r ≠ B := by
    intro hh
    have hh' := congrArg σ hh
    rw [Equiv.apply_symm_apply, hσB] at hh'
    exact hBr hh'.symm
  have hbareD : σ.symm r ≠ D := by
    intro hh
    have hh' := congrArg σ hh
    rw [Equiv.apply_symm_apply, hσD] at hh'
    exact hDr hh'.symm
  have hbareK : σ.symm r ≠ K := by
    intro hh
    have hh' := congrArg σ hh
    rw [Equiv.apply_symm_apply, hσK] at hh'
    exact hm.state.triple_ne hh'.symm
  apply hm.complete_of_shrunk_cash_permutation hn he hf a ha σ τ K hσK
    (hτfix _ hbareB hbareD hbareK)
  · intro i hi _ hs
    exact hpath i hi hs
  · intro i hi hτi
    have hcases : i = B ∨ i = D := by
      by_contra! hbad
      exact hτi (hτfix i hbad.1 hbad.2 hi)
    rcases hcases with hh | hh
    · subst i
      refine ⟨hσB, ?_⟩
      simpa only [hτB, hσD, haD] using hDB
    · subst i
      refine ⟨hσD, ?_⟩
      simpa only [hτD, hσK, hat] using hTD
  · simpa only [hτK, hσB, haB] using hBK

theorem EightMaximum.complete_of_unsafe_three_source_reach
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B D K : Agent} {x p q m : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e) (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x)
    (hBr : B ≠ r) (hBt : B ≠ t) (hDr : D ≠ r) (hDt : D ≠ t) (hBD : B ≠ D)
    (hB : SeedSource v X B) (hD : SeedSource v X D)
    (hTD : MarkDebt v X x t D m) (hDB : MarkDebt v X x D B q)
    (hBK : MarkDebt v X x B K p)
    (hr : Relation.ReflTransGen (StrictWholeEnvy v X) t K) : HasCompleteEFX v := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp hr with heq | hp
  · subst K
    apply hm.complete_of_unsafe_three_source_permutation hn he hf
      hBr hBt hDr hDt hBD hTD hDB hBK (Equiv.refl Agent) rfl rfl rfl
    intro i _ hi
    exact False.elim (hi rfl)
  · have htK : t ≠ K := by intro hh; subst K; exact hm.envy_acyclic t hp
    obtain ⟨L, hnd, hc, hl⟩ := simple_chain_of_transGen hp htK
    have hBmem := source_not_mem_strict_chain hB hBt L hc
    have hDmem := source_not_mem_strict_chain hD hDt L hc
    apply hm.complete_of_unsafe_three_source_permutation hn he hf
      hBr hBt hDr hDt hBD hTD hDB hBK (pathPerm t L)
      (by rw [← hl, pathPerm_last]) (pathPerm_fix_outside t L B hBmem)
      (pathPerm_fix_outside t L D hDmem)
    intro i hi hmove
    have hmem : i ∈ t :: L := by
      by_contra hnot
      exact hmove (pathPerm_fix_outside t L i hnot)
    exact pathPerm_strict_before_last v X t L hnd hc i hmem
      (fun hh => hi (hh.trans hl))

end Pro4AllShared
