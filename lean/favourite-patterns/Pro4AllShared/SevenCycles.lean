import Pro4AllShared.SevenPaths

namespace Pro4AllShared.Seven
open EFXFourThird EFXThirdMethod.Foundation

/-- A source's actual marked debt may use either of the two physical frees. -/
def FreeDebt (v : Valuation) (X : Agent → Finset Good) (F : Finset Good)
    (s i : Agent) : Prop :=
  SeedSource v X s ∧ ∃ g, g ∈ F ∧ ∃ a, MarkDebt v X g s i a

theorem no_marked_debt_permutation {v e f X0 X r F}
    (hn : Nonnegative v) (hf : IsLocalFloor v e f)
    (hm : Maximum v e f X0 X r F)
    (a : Agent → Good) (ha : ∀ i, a i ∈ X i)
    (σ : Equiv.Perm Agent) (hfix : σ r = r)
    (hmoves : ∀ i, σ i ≠ i → ∃ g, g ∈ F ∧
      MarkDebt v X g (σ i) i (a (σ i)))
    (hnontriv : ∃ i, σ i ≠ i) : False := by
  have hstrong : ∀ i, σ i ≠ i →
      value v i (X i) < value v i (markShift X a σ i) := by
    intro i hi
    have hir : i ≠ r := by intro h; subst i; exact hi hfix
    obtain ⟨g, hg, hd⟩ := hmoves i hi
    have hmate := mate_price_le hn hf hm hir (ha i) hg
    unfold markShift
    rw [value_insert v i (a (σ i)) ((X i).erase (a i))
      ((Frame.ofLocal hm.seed).mark_not_mate a ha i (σ i))]
    linarith [hd.2.2]
  have hweak : ∀ i, value v i (X i) ≤ value v i (markShift X a σ i) := by
    intro i
    by_cases hi : σ i = i
    · unfold markShift
      rw [hi, Finset.insert_erase (ha i)]
    · exact (hstrong i hi).le
  obtain ⟨i, hi⟩ := hnontriv
  exact no_strict_pareto hn hf hm
    ((Frame.ofLocal hm.seed).markShift a ha σ hfix) hweak ⟨i, hstrong i hi⟩

theorem no_simple_debt_cycle {v e f X0 X r F}
    (hnn : Nonnegative v) (hf : IsLocalFloor v e f)
    (hm : Maximum v e f X0 X r F) (hbare : ¬ SeedSource v X r)
    (s : Agent) (L : List Agent) (hnd : (s :: L).Nodup)
    (hc : List.IsChain (FreeDebt v X F) (s :: L))
    (hclose : FreeDebt v X F (L.getLastD s) s) : False := by
  classical
  let σ := pathPerm s L
  have hmove : ∀ i, σ i ≠ i → FreeDebt v X F i (σ i) := by
    intro i hi
    by_cases hil : i = L.getLastD s
    · subst i
      change FreeDebt v X F (L.getLastD s) (pathPerm s L (L.getLastD s))
      simpa only [pathPerm_last] using hclose
    · have him : i ∈ s :: L := by
        by_contra hh
        exact hi (pathPerm_fix_outside s L i hh)
      exact pathPerm_relation_before_last (FreeDebt v X F) s L hnd hc i him hil
  have hmarks : ∀ i : Agent, ∃ a, a ∈ X i ∧
      (σ i ≠ i → ∃ g, g ∈ F ∧ MarkDebt v X g i (σ i) a) := by
    intro i
    by_cases hi : σ i ≠ i
    · obtain ⟨_, g, hg, a, ha⟩ := hmove i hi
      exact ⟨a, ha.2.1, fun _ => ⟨g, hg, ha⟩⟩
    · obtain ⟨a, ha⟩ := (Frame.ofLocal hm.seed).nonempty i
      exact ⟨a, ha, fun h => False.elim (hi h)⟩
  choose a ha hmoves using hmarks
  have invMoves : ∀ i, σ.symm i ≠ i → ∃ g, g ∈ F ∧
      MarkDebt v X g (σ.symm i) i (a (σ.symm i)) := by
    intro i hi
    have hfor : σ (σ.symm i) ≠ σ.symm i := by
      rw [Equiv.apply_symm_apply]
      exact Ne.symm hi
    simpa only [Equiv.apply_symm_apply] using hmoves (σ.symm i) hfor
  have hfix : σ.symm r = r := by
    by_contra hh
    have hfor : σ r ≠ r := by
      intro he
      apply hh
      have H := congrArg σ.symm he
      simpa using H.symm
    exact hbare (hmove r hfor).1
  have hnontriv : ∃ i, σ.symm i ≠ i := by
    obtain ⟨_, g, hg, b, hd⟩ := hclose
    refine ⟨s, ?_⟩
    have hls : σ (L.getLastD s) = s := pathPerm_last s L
    rw [← hls, Equiv.symm_apply_apply]
    exact Ne.symm (by simpa only [hls] using hd.1)
  exact no_marked_debt_permutation hnn hf hm a ha σ.symm hfix invMoves hnontriv

theorem debt_acyclic {v e f X0 X r F}
    (hn : Nonnegative v) (hf : IsLocalFloor v e f)
    (hm : Maximum v e f X0 X r F) (hbare : ¬ SeedSource v X r) :
    ∀ i, ¬ Relation.TransGen (FreeDebt v X F) i i := by
  intro i h
  cases h with
  | single he =>
    obtain ⟨_, g, hg, a, hd⟩ := he
    exact hd.1 rfl
  | @tail j _ hr he =>
    obtain ⟨hsource, g, hg, a, hd⟩ := he
    obtain ⟨L, hnd, hc, hl⟩ := simple_chain_of_transGen hr hd.1
    exact no_simple_debt_cycle hn hf hm hbare i L hnd hc (by
      rw [hl]
      exact ⟨hsource, g, hg, a, hd⟩)

/-- Whole-path motion followed by physical mark permutation and one actual
free payment. Zero-length debtor rows retain their own omitted physical mate.
That mate dominates whichever free label produced their actual debt. -/
theorem no_mixed_cash_permutation {v e f X0 X r F}
    (hn : Nonnegative v) (hf : IsLocalFloor v e f)
    (hm : Maximum v e f X0 X r F)
    (a : Agent → Good) (ha : ∀ j, a j ∈ X j)
    (σ τ : Equiv.Perm Agent) (u : Agent)
    (hfix : τ (σ.symm r) = σ.symm r) (huPure : u ≠ σ.symm r)
    (hwhole : ∀ i, i ≠ u → τ i = i →
      value v i (X i) ≤ value v i (X (σ i)))
    (hmark : ∀ i, i ≠ u → τ i ≠ i → σ i = i ∧
      ∃ g, g ∈ F ∧ MarkDebt v X g (σ (τ i)) i (a (σ (τ i))))
    {g : Good} (hg : g ∈ F)
    (hcash : MarkDebt v X g (σ (τ u)) u (a (σ (τ u)))) : False := by
  let R : Agent → Finset Good := fun i => X (σ i)
  let m : Agent → Good := fun i => a (σ i)
  have hR := (Frame.ofLocal hm.seed).reindex σ
  have hmem : ∀ i, m i ∈ R i := fun i => ha (σ i)
  obtain ⟨b, hmb, hpair⟩ := pair_repr (R u) (hR.pairs u huPure) (hmem u)
  have hb : b ∈ R u := by simp [hpair]
  have hmate : (R u).erase (m u) = {b} := by simp [hpair, hmb]
  let S := markShift R m τ
  have hS := hR.markShift m hmem τ hfix
  have hSu : S u = insert (m (τ u)) {b} := by
    change insert (m (τ u)) ((R u).erase (m u)) = _
    rw [hmate]
  have hbm : m (τ u) ≠ b := by
    intro h
    have hr : m (τ u) ∈ R u := h.symm ▸ hb
    have hu : τ u = u := hR.inventory.owner_unique (hmem (τ u)) hr
    have he : b ∈ (R u).erase (m u) := by simp [hmate]
    rw [hu] at h
    exact (Finset.mem_erase.mp he).1 h.symm
  have hbS : b ∈ S u := by simp [hSu]
  let Y := swapFree S u b g
  have hY := hS.swapFree huPure hbS hg
  have hYu : Y u = insert g {m (τ u)} := by
    simp only [Y, swapFree, ite_true]
    rw [hSu, Finset.erase_insert_of_ne hbm]
    simp
  have hgt : value v u (X u) < value v u (Y u) := by
    rw [hYu, value_insert]
    · simpa [m, value, add_comm] using hcash.2.2
    · simpa only [Finset.mem_singleton] using
        ((Frame.ofLocal hm.seed).member_ne_free hg (ha (σ (τ u)))).symm
  have hweak : ∀ i, value v i (X i) ≤ value v i (Y i) := by
    intro i
    by_cases hi : i = u
    · subst i
      exact hgt.le
    have hiY : Y i = S i := by simp [Y, swapFree, hi]
    rw [hiY]
    by_cases ht : τ i = i
    · have hSi : S i = R i := by
        change insert (m (τ i)) ((R i).erase (m i)) = R i
        rw [ht, Finset.insert_erase (hmem i)]
      rw [hSi]
      exact hwhole i hi ht
    · obtain ⟨he, g', hg', hd⟩ := hmark i hi ht
      have hir : i ≠ r := by
        intro hh
        subst i
        have hr' : σ.symm r = r := by
          apply σ.injective
          simpa using he.symm
        rw [hr'] at hfix
        exact ht hfix
      have hri : R i = X i := by change X (σ i) = X i; rw [he]
      have hmi : m i = a i := by change a (σ i) = a i; rw [he]
      change value v i (X i) ≤ value v i (insert (m (τ i)) ((R i).erase (m i)))
      rw [value_insert v i (m (τ i)) ((R i).erase (m i))
        (hR.mark_not_mate m hmem i (τ i)), hri, hmi]
      have hmate' := mate_price_le hn hf hm hir (ha i) hg'
      change value v i (X i) ≤ v i (a (σ (τ i))) + value v i ((X i).erase (a i))
      linarith [hd.2.2]
  exact no_strict_pareto hn hf hm hY hweak ⟨u, hgt⟩

theorem no_mixed_two_source_chain {v e f X0 X r F}
    (hnn : Nonnegative v) (hf : IsLocalFloor v e f)
    (hm : Maximum v e f X0 X r F)
    {s t u : Agent} {g₁ g₂ a b : Good}
    (hsr : s ≠ r) (htr : t ≠ r) (hg₁ : g₁ ∈ F) (hg₂ : g₂ ∈ F)
    (hst : MarkDebt v X g₁ s t a) (htu : MarkDebt v X g₂ t u b)
    (L : List Agent) (hn : (s :: L).Nodup)
    (hc : List.IsChain (StrictWholeEnvy v X) (s :: L))
    (hl : L.getLastD s = u) (ht : t ∉ s :: L) : False := by
  classical
  let σ := pathPerm s L
  have hσu : σ u = s := by rw [← hl]; exact pathPerm_last s L
  have hσt : σ t = t := pathPerm_fix_outside s L t ht
  have htu' : t ≠ u := Ne.symm htu.1
  have hs' : t ≠ s := hst.1
  have hmarks : ∀ i : Agent, ∃ c, c ∈ X i :=
    fun i => (Frame.ofLocal hm.seed).nonempty i
  choose c hmem using hmarks
  let m : Agent → Good := fun i => if i = s then a else if i = t then b else c i
  have hms : m s = a := by simp [m]
  have hmt : m t = b := by simp [m, hs']
  have hm' : ∀ i, m i ∈ X i := by
    intro i
    by_cases his : i = s
    · subst i
      simpa only [hms] using hst.2.1
    by_cases hit : i = t
    · subst i
      simpa only [hmt] using htu.2.1
    · simp [m, his, hit, hmem]
  have hbt : σ.symm r ≠ t := by
    intro hh
    have H := congrArg σ hh
    rw [Equiv.apply_symm_apply, hσt] at H
    exact htr H.symm
  have hbu : σ.symm r ≠ u := by
    intro hh
    have H := congrArg σ hh
    rw [Equiv.apply_symm_apply, hσu] at H
    exact hsr H.symm
  apply no_mixed_cash_permutation hnn hf hm m hm' σ (Equiv.swap t u) u
    (Equiv.swap_apply_of_ne_of_ne hbt hbu) hbu.symm
  · intro i hi hswap
    have hit : i ≠ t := by
      intro h
      subst i
      rw [Equiv.swap_apply_left] at hswap
      exact htu.1 hswap
    by_cases hh : i ∈ s :: L
    · exact (pathPerm_strict_before_last v X s L hn hc i hh
        (fun h => hi (h.trans hl))).le
    · change value v i (X i) ≤ value v i (X (pathPerm s L i))
      rw [pathPerm_fix_outside s L i hh]
  · intro i hi hswap
    have hit : i = t := by
      by_contra hh
      exact hswap (Equiv.swap_apply_of_ne_of_ne hh hi)
    subst i
    refine ⟨hσt, g₁, hg₁, ?_⟩
    simpa only [Equiv.swap_apply_left, hσu, hms] using hst
  · exact hg₂
  · simpa only [Equiv.swap_apply_right, hσt, hmt] using htu

theorem debt_path_to_bare {v e f X0 X r F}
    (hn : Nonnegative v) (hf : IsLocalFloor v e f)
    (hm : Maximum v e f X0 X r F) (hbare : ¬ SeedSource v X r)
    (hout : ∀ i, i ≠ r → ∃ j, FreeDebt v X F i j)
    (t : Agent) (ht : t ≠ r) : Relation.TransGen (FreeDebt v X F) t r := by
  let R := fun i j : Agent => Relation.TransGen (FreeDebt v X F) j i
  have : IsTrans Agent R := ⟨fun _ _ _ h₁ h₂ => h₂.trans h₁⟩
  have : Std.Irrefl R := ⟨debt_acyclic hn hf hm hbare⟩
  have hw : WellFounded R := Finite.wellFounded_of_trans_of_irrefl R
  refine hw.induction (C := fun i => i ≠ r →
    Relation.TransGen (FreeDebt v X F) i r) t ?_ ht
  intro i ih hi
  obtain ⟨j, hj⟩ := hout i hi
  by_cases hjr : j = r
  · subst j
    exact Relation.TransGen.single hj
  · exact Relation.TransGen.head hj (ih j (Relation.TransGen.single hj) hjr)

theorem three_sources_advance {v e f X0 X r F}
    (hn : Nonnegative v) (hf : IsLocalFloor v e f)
    (hm : Maximum v e f X0 X r F) (hbare : ¬ SeedSource v X r)
    (hsource : ∀ i, i ≠ r → SeedSource v X i) : Advances v e f X := by
  classical
  by_contra hfail
  obtain ⟨g, hg⟩ := Finset.card_pos.mp (show 0 < F.card by rw [hm.seed.free_card]; omega)
  have hout : ∀ i, i ≠ r → ∃ j, FreeDebt v X F i j := by
    intro i hi
    rcases source_append_or_debt hn hm.seed hi (hsource i hi) hg with hadv | hd
    · exact False.elim (hfail hadv)
    · obtain ⟨j, a, hd⟩ := hd
      exact ⟨j, hsource i hi, g, hg, a, hd⟩
  have hex : ∃ t, StrictWholeEnvy v X t r := by by_contra! h; exact hbare h
  obtain ⟨t, htrEnv⟩ := hex
  have htr : t ≠ r := by intro h; subst t; exact lt_irrefl _ htrEnv
  obtain ⟨L, hnL, hcL, hL⟩ :=
    simple_chain_of_transGen (debt_path_to_bare hn hf hm hbare hout t htr) htr
  let η := pathPerm t L
  let σ := Equiv.swap t r
  let τ := (σ.trans η).symm
  have hσt : σ t = r := Equiv.swap_apply_left t r
  have hτeq : ∀ i, η (σ (τ i)) = i := (σ.trans η).apply_symm_apply
  have hηr : η r = t := by rw [← hL]; exact pathPerm_last t L
  have hτt : τ t = t := by
    apply (σ.trans η).injective
    rw [Equiv.apply_symm_apply]
    change t = η (σ t)
    rw [hσt, hηr]
  have hmarkexists : ∀ j : Agent, ∃ a, a ∈ X j ∧
      (j ∈ t :: L → j ≠ r →
        ∃ g, g ∈ F ∧ MarkDebt v X g j (η j) a) := by
    intro j
    by_cases h : j ∈ t :: L ∧ j ≠ r
    · have hd := pathPerm_relation_before_last (FreeDebt v X F) t L hnL hcL j h.1
        (fun hh => h.2 (hh.trans hL))
      obtain ⟨_, g, hg, a, ha⟩ := hd
      exact ⟨a, ha.2.1, fun _ _ => ⟨g, hg, ha⟩⟩
    · obtain ⟨a, ha⟩ := (Frame.ofLocal hm.seed).nonempty j
      exact ⟨a, ha, fun hj hjr => False.elim (h ⟨hj, hjr⟩)⟩
  choose a ha hmarks using hmarkexists
  have debtAt : ∀ i, i ≠ t → (i = r ∨ τ i ≠ i) →
      ∃ g, g ∈ F ∧ MarkDebt v X g (σ (τ i)) i (a (σ (τ i))) := by
    intro i hit hmoved
    let j := σ (τ i)
    have hηj : η j = i := hτeq i
    have hjr : j ≠ r := by
      intro he
      rw [he, hηr] at hηj
      exact hit hηj.symm
    have hjmem : j ∈ t :: L := by
      by_contra hh
      have hji : j = i := (pathPerm_fix_outside t L j hh).symm.trans hηj
      have hir : i ≠ r := fun he => hjr (hji.trans he)
      have hs : σ i = i := Equiv.swap_apply_of_ne_of_ne hit hir
      have hfixed : τ i = i := σ.injective (hji.trans hs.symm)
      exact (hmoved.resolve_left hir) hfixed
    simpa only [hηj] using hmarks j hjmem hjr
  obtain ⟨g', hg', hcash⟩ := debtAt r htr.symm (Or.inl rfl)
  have hbar : σ.symm r = t := by simp [σ]
  apply no_mixed_cash_permutation hn hf hm a ha σ τ r
    (by simpa [hbar] using hτt) (by simpa [hbar] using htr.symm)
  · intro i hir _
    by_cases hit : i = t
    · subst i
      rw [hσt]
      exact htrEnv.le
    · rw [show σ i = i from Equiv.swap_apply_of_ne_of_ne hit hir]
  · intro i hir hτi
    have hit : i ≠ t := by intro he; subst i; exact hτi hτt
    exact ⟨Equiv.swap_apply_of_ne_of_ne hit hir, debtAt i hit (Or.inr hτi)⟩
  · exact hg'
  · exact hcash

end Pro4AllShared.Seven
