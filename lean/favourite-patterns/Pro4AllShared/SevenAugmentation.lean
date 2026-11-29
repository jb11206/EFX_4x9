import Pro4AllShared.SevenCycles

namespace Pro4AllShared.Seven
open EFXFourThird EFXThirdMethod.Foundation

theorem source_avoided_in_chain
    {v : Valuation} {X : Agent → Finset Good}
    (t s : Agent) (L : List Agent) (ht : SeedSource v X t) (hst : s ≠ t)
    (hc : List.IsChain (StrictWholeEnvy v X) (s :: L)) : t ∉ s :: L := by
  induction L generalizing s with
  | nil => simp [Ne.symm hst]
  | cons b L ih =>
    obtain ⟨hsb, hbc⟩ := List.isChain_cons_cons.mp hc
    have hbt : b ≠ t := by intro h; subst b; exact ht s hsb
    intro hm
    rcases List.mem_cons.mp hm with hh | hh
    · exact hst hh.symm
    · exact ih b hbt hbc hh

theorem strict_first_edge
    {v : Valuation} {X : Agent → Finset Good} {s u : Agent}
    (hsu : s ≠ u) (hReach : Relation.ReflTransGen (StrictWholeEnvy v X) s u)
    (hOnly : ∀ i, StrictWholeEnvy v X s i → i = u) :
    StrictWholeEnvy v X s u := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp hReach with he | hp
  · exact False.elim (hsu he.symm)
  obtain ⟨L, _, hc, hlast⟩ := simple_chain_of_transGen hp hsu
  cases L with
  | nil => exact False.elim (hsu hlast)
  | cons b L =>
    have hs := (List.isChain_cons_cons.mp hc).1
    simpa only [hOnly b hs] using hs

theorem source_chain
    {v : Valuation} {X : Agent → Finset Good} {s u t : Agent}
    (hst : s ≠ t) (hsu : s ≠ u) (hsource : SeedSource v X t)
    (hr : Relation.ReflTransGen (StrictWholeEnvy v X) s u) :
    ∃ L : List Agent, (s :: L).Nodup ∧
      List.IsChain (StrictWholeEnvy v X) (s :: L) ∧ L.getLastD s = u ∧
      t ∉ s :: L := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp hr with he | hp
  · exact False.elim (hsu he.symm)
  obtain ⟨L, hn, hc, hlast⟩ := simple_chain_of_transGen hp hsu
  exact ⟨L, hn, hc, hlast, source_avoided_in_chain t s L hsource hst hc⟩

/-- Two disjoint positive paths consume the two different actual free goods.
Both omitted source mates become the new free labels. -/
theorem no_crossed_two_free {v e f X0 X r F}
    (hn : Nonnegative v) (hf : IsLocalFloor v e f)
    (hm : Maximum v e f X0 X r F)
    {s t u w : Agent} {g₁ g₂ a c : Good}
    (hsr : s ≠ r) (htr : t ≠ r)
    (hst : s ≠ t) (hsu : s ≠ u) (hsw : s ≠ w)
    (htu : t ≠ u) (htw : t ≠ w) (huw : u ≠ w)
    (hg₁ : g₁ ∈ F) (hg₂ : g₂ ∈ F) (hgg : g₁ ≠ g₂)
    (he_u : StrictWholeEnvy v X s u) (he_w : StrictWholeEnvy v X t w)
    (hdw : MarkDebt v X g₁ s w a) (hdu : MarkDebt v X g₂ t u c) : False := by
  obtain ⟨b, hab, hXs⟩ := pair_repr (X s) (hm.seed.pairs s hsr) hdw.2.1
  obtain ⟨d, hcd, hXt⟩ := pair_repr (X t) (hm.seed.pairs t htr) hdu.2.1
  let σ := pathPerm s [u,t,w]
  have hσs : σ s = u := by simp [σ, pathPerm, Equiv.swap_apply_def, hst, hsu, hsw]
  have hσt : σ t = w := by
    simp [σ, pathPerm, Equiv.swap_apply_def, huw.symm, htw.symm, hsw.symm]
  have hσu : σ u = t := by
    simp [σ, pathPerm, Equiv.swap_apply_def, htu, htu.symm, huw, hst.symm]
  have hσw : σ w = s := by simp [σ, pathPerm]
  let R : Agent → Finset Good := fun i => X (σ i)
  have hR := (Frame.ofLocal hm.seed).reindex σ
  have hup : u ≠ σ.symm r := by
    intro h
    have H := congrArg σ h
    rw [Equiv.apply_symm_apply, hσu] at H
    exact htr H
  have hwp : w ≠ σ.symm r := by
    intro h
    have H := congrArg σ h
    rw [Equiv.apply_symm_apply, hσw] at H
    exact hsr H
  have hdR : d ∈ R u := by simp [R, hσu, hXt]
  let Y := swapFree R u d g₂
  have hY := hR.swapFree hup hdR hg₂
  have hg₁Y : g₁ ∈ insert d (F.erase g₂) :=
    Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hgg, hg₁⟩)
  have hbY : b ∈ Y w := by simp [Y, swapFree, huw.symm, R, hσw, hXs]
  let Z := swapFree Y w b g₁
  have hZ := hY.swapFree hwp hbY hg₁Y
  have hZs : Z s = X u := by
    simp [Z, Y, swapFree, hsw, hsu, R, hσs]
  have hZt : Z t = X w := by
    simp [Z, Y, swapFree, htw, htu, R, hσt]
  have hZu : Z u = ({g₂,c} : Finset Good) := by
    ext k <;> simp [Z, Y, swapFree, huw, R, hσu, hXt] <;> aesop
  have hZw : Z w = ({g₁,a} : Finset Good) := by
    ext k <;> simp [Z, Y, swapFree, huw.symm, R, hσw, hXs] <;> aesop
  have hgu : g₂ ≠ c := ((Frame.ofLocal hm.seed).member_ne_free hg₂ hdu.2.1).symm
  have hgw : g₁ ≠ a := ((Frame.ofLocal hm.seed).member_ne_free hg₁ hdw.2.1).symm
  have hgainU : value v u (X u) < value v u (Z u) := by
    rw [hZu]
    simpa [value, hgu, add_comm] using hdu.2.2
  have hgainW : value v w (X w) < value v w (Z w) := by
    rw [hZw]
    simpa [value, hgw, add_comm] using hdw.2.2
  have cover := four_rows_cover s t u w hst hsu hsw htu htw huw
  have hweak : ∀ i, value v i (X i) ≤ value v i (Z i) := by
    intro i
    rcases cover i with h | h | h | h <;> subst i
    · simpa [hZs] using he_u.le
    · simpa [hZt] using he_w.le
    · exact hgainU.le
    · exact hgainW.le
  exact no_strict_pareto hn hf hm hZ hweak ⟨u, hgainU⟩

theorem two_sources_advance {v e f X0 X r F}
    (hn : Nonnegative v) (hf : IsLocalFloor v e f)
    (hm : Maximum v e f X0 X r F) (hbare : ¬ SeedSource v X r)
    {s t : Agent} (hst : s ≠ t)
    (hs : SeedSource v X s) (ht : SeedSource v X t)
    (honly : ∀ i, SeedSource v X i → i = s ∨ i = t) :
    Advances v e f X := by
  classical
  by_contra hfail
  have source_pure (i : Agent) (hi : SeedSource v X i) : i ≠ r := by
    intro h
    exact hbare (h ▸ hi)
  have hsr := source_pure s hs
  have htr := source_pure t ht
  have getDebt : ∀ g, g ∈ F → ∀ i, SeedSource v X i →
      ∃ j a, MarkDebt v X g i j a := by
    intro g hg i hi
    rcases source_append_or_debt hn hm.seed (source_pure i hi) hi hg with hadv | hd
    · exact False.elim (hfail hadv)
    · exact hd
  obtain ⟨g, hg⟩ := Finset.card_pos.mp (show 0 < F.card by rw [hm.seed.free_card]; omega)
  obtain ⟨w, a, hdw⟩ := getDebt g hg s hs
  obtain ⟨u, c, hdu⟩ := getDebt g hg t ht
  have hrw : Relation.ReflTransGen (StrictWholeEnvy v X) t w := by
    obtain ⟨i, hi, hr⟩ := some_source_reaches hn hf hm w
    rcases honly i hi with hh | hh
    · subst i
      exact False.elim (no_debt_along_reach hn hf hm hsr hg hdw hr)
    · subst i
      exact hr
  have hru : Relation.ReflTransGen (StrictWholeEnvy v X) s u := by
    obtain ⟨i, hi, hr⟩ := some_source_reaches hn hf hm u
    rcases honly i hi with hh | hh
    · subst i
      exact hr
    · subst i
      exact False.elim (no_debt_along_reach hn hf hm htr hg hdu hr)
  by_cases hwt : w = t
  · subst w
    by_cases hus : u = s
    · subst u
      exact debt_acyclic hn hf hm hbare s (Relation.TransGen.tail
        (Relation.TransGen.single ⟨hs, g, hg, a, hdw⟩) ⟨ht, g, hg, c, hdu⟩)
    · obtain ⟨L, hnd, hc, hl, hno⟩ := source_chain hst (Ne.symm hus) ht hru
      exact no_mixed_two_source_chain hn hf hm hsr htr hg hg hdw hdu L hnd hc hl hno
  by_cases hus : u = s
  · subst u
    obtain ⟨L, hnd, hc, hl, hno⟩ := source_chain hst.symm (Ne.symm hwt) hs hrw
    exact no_mixed_two_source_chain hn hf hm htr hsr hg hg hdu hdw L hnd hc hl hno
  have huw : u ≠ w := by
    intro h
    rw [h] at hru
    exact no_debt_along_reach hn hf hm hsr hg hdw hru
  have cover := four_rows_cover s t u w hst (Ne.symm hus) hdw.1.symm hdu.1.symm
    (Ne.symm hwt) huw
  have he_u : StrictWholeEnvy v X s u := by
    apply strict_first_edge (Ne.symm hus) hru
    intro i hi
    rcases cover i with h | h | h | h
    · subst i
      exact False.elim (lt_irrefl _ hi)
    · subst i
      exact False.elim (ht s hi)
    · exact h
    · subst i
      exact False.elim (no_debt_along_edge hn hf hm hsr hg hdw hi)
  have he_w : StrictWholeEnvy v X t w := by
    apply strict_first_edge (Ne.symm hwt) hrw
    intro i hi
    rcases cover i with h | h | h | h
    · subst i
      exact False.elim (hs t hi)
    · subst i
      exact False.elim (lt_irrefl _ hi)
    · subst i
      exact False.elim (no_debt_along_edge hn hf hm htr hg hdu hi)
    · exact h
  have hrest : (F.erase g).card = 1 := by
    rw [Finset.card_erase_of_mem hg, hm.seed.free_card]
  obtain ⟨g', hg'⟩ := Finset.card_pos.mp (show 0 < (F.erase g).card by omega)
  have hgg : g' ≠ g := (Finset.mem_erase.mp hg').1
  have hg'F : g' ∈ F := (Finset.mem_erase.mp hg').2
  obtain ⟨z, b, hdz⟩ := getDebt g' hg'F s hs
  rcases cover z with hz | hz | hz | hz
  · subst z
    exact hdz.1 rfl
  · subst z
    obtain ⟨L, hnd, hc, hl, hno⟩ := source_chain hst (Ne.symm hus) ht hru
    exact no_mixed_two_source_chain hn hf hm hsr htr hg'F hg
      hdz hdu L hnd hc hl hno
  · subst z
    exact no_debt_along_edge hn hf hm hsr hg'F hdz he_u
  · subst z
    exact no_crossed_two_free hn hf hm hsr htr hst (Ne.symm hus) hdw.1.symm
      hdu.1.symm (Ne.symm hwt) huw hg'F hg hgg he_u he_w hdz hdu

theorem maximum_advances {v e f X0 X r F}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e) (hf : IsLocalFloor v e f)
    (hm : Maximum v e f X0 X r F) : Advances v e f X := by
  classical
  by_cases hbare : SeedSource v X r
  · exact Or.inl (local_seven_bare_source_complete hn he hm.seed hbare)
  by_cases hone : ∃! s, SeedSource v X s
  · obtain ⟨s, hs, hu⟩ := hone
    have hsr : s ≠ r := by intro h; exact hbare (h ▸ hs)
    obtain ⟨g, hg⟩ := Finset.card_pos.mp (show 0 < F.card by rw [hm.seed.free_card]; omega)
    rcases source_append_or_debt hn hm.seed hsr hs hg with hadv | hd
    · exact hadv
    · obtain ⟨i, a, hdi⟩ := hd
      obtain ⟨t, ht, hr⟩ := some_source_reaches hn hf hm i
      have hts : t = s := hu t ht
      subst t
      exact False.elim (no_debt_along_reach hn hf hm hsr hg hdi hr)
  by_cases hthree : ∀ i, i ≠ r → SeedSource v X i
  · exact three_sources_advance hn hf hm hbare hthree
  obtain ⟨s, hs, _⟩ := some_source_reaches hn hf hm r
  have hex : ∃ t, SeedSource v X t ∧ s ≠ t := by
    by_contra! h
    exact hone ⟨s, hs, fun t ht => (h t ht).symm⟩
  obtain ⟨t, ht, hst⟩ := hex
  have hex' : ∃ k, k ≠ r ∧ ¬ SeedSource v X k := by
    by_contra! h
    exact hthree h
  obtain ⟨k, hkr, hk⟩ := hex'
  have different (a b : Agent) (ha : SeedSource v X a) (hb : ¬ SeedSource v X b) :
      a ≠ b := by intro h; exact hb (h ▸ ha)
  have cover := four_rows_cover s t r k hst (different s r hs hbare)
    (different s k hs hk) (different t r ht hbare) (different t k ht hk) hkr.symm
  apply two_sources_advance hn hf hm hbare hst hs ht
  intro i hi
  rcases cover i with h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact False.elim (hbare (h ▸ hi))
  · exact False.elim (hk (h ▸ hi))

end Pro4AllShared.Seven

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

/-- The entire seven-to-eight augmentation of the pinned all-shared local
route. Every seed receipt is retained unless a complete allocation is returned.
The two-positive-path obstruction uses both distinct actual free goods. -/
theorem seven_augmentation : SevenAugmentation := by
  intro v e f X0 r0 F0 hn he hf h0
  obtain ⟨X, r, F, hm⟩ := Seven.exists_maximum h0
  rcases Seven.maximum_advances hn he hf hm with hfull | ⟨Y, s, t, x, h8, hmono⟩
  · exact Or.inl hfull
  · exact Or.inr ⟨Y, s, t, x, h8, fun i => (hm.above i).trans (hmono i)⟩

end Pro4AllShared
