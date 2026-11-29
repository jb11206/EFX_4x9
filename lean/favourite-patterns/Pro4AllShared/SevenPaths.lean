import Pro4AllShared.SevenCore

namespace Pro4AllShared.Seven
open EFXFourThird EFXThirdMethod.Foundation

theorem no_whole_envy_permutation {v e f X0 X r F}
    (hn : Nonnegative v) (hf : IsLocalFloor v e f)
    (hm : Maximum v e f X0 X r F) (σ : Equiv.Perm Agent)
    (hmove : ∀ i, σ i ≠ i → StrictWholeEnvy v X i (σ i))
    (hne : ∃ i, σ i ≠ i) : False := by
  have hweak : ∀ i, value v i (X i) ≤ value v i (X (σ i)) := by
    intro i
    by_cases hi : σ i = i
    · rw [hi]
    · exact (hmove i hi).le
  obtain ⟨i, hi⟩ := hne
  exact no_strict_pareto hn hf hm ((Frame.ofLocal hm.seed).reindex σ)
    hweak ⟨i, hmove i hi⟩

theorem no_debt_along_paid_permutation {v e f X0 X r F}
    (hn : Nonnegative v) (hf : IsLocalFloor v e f)
    (hm : Maximum v e f X0 X r F)
    {s i : Agent} {g a : Good} (hsr : s ≠ r) (hg : g ∈ F)
    (hd : MarkDebt v X g s i a)
    (σ : Equiv.Perm Agent) (hreturn : σ i = s)
    (hpath : ∀ j, j ≠ i → value v j (X j) ≤ value v j (X (σ j))) : False := by
  obtain ⟨b, hab, hpair⟩ := pair_repr (X s) (hm.seed.pairs s hsr) hd.2.1
  let R : Agent → Finset Good := fun j => X (σ j)
  have hR := (Frame.ofLocal hm.seed).reindex σ
  have hiPure : i ≠ σ.symm r := by
    intro hh
    have hsr' : s = r := by
      rw [← hreturn, hh, Equiv.apply_symm_apply]
    exact hsr hsr'
  have hbR : b ∈ R i := by simp [R, hreturn, hpair]
  let Y := swapFree R i b g
  have hY := hR.swapFree hiPure hbR hg
  have hYi : Y i = ({g,a} : Finset Good) := by
    ext d
    simp [Y, swapFree, R, hreturn, hpair]
    aesop
  have hag : a ≠ g := (Frame.ofLocal hm.seed).member_ne_free hg hd.2.1
  have hgain : value v i (X i) < value v i (Y i) := by
    rw [hYi]
    simpa [value, hag.symm, add_comm] using hd.2.2
  have hweak : ∀ j, value v j (X j) ≤ value v j (Y j) := by
    intro j
    by_cases hji : j = i
    · subst j
      exact hgain.le
    · simpa [Y, swapFree, hji, R] using hpath j hji
  exact no_strict_pareto hn hf hm hY hweak ⟨i, hgain⟩

theorem no_debt_along_simple_chain {v e f X0 X r F}
    (hnn : Nonnegative v) (hf : IsLocalFloor v e f)
    (hm : Maximum v e f X0 X r F)
    {s i : Agent} {g a : Good} (hsr : s ≠ r) (hg : g ∈ F)
    (hd : MarkDebt v X g s i a)
    (L : List Agent) (hn : (s :: L).Nodup)
    (hc : List.IsChain (StrictWholeEnvy v X) (s :: L))
    (hterminal : L.getLastD s = i) : False := by
  apply no_debt_along_paid_permutation hnn hf hm hsr hg hd (pathPerm s L)
  · rw [← hterminal, pathPerm_last]
  · intro j hj
    by_cases hmem : j ∈ s :: L
    · exact (pathPerm_strict_before_last v X s L hn hc j hmem
        (fun h => hj (h.trans hterminal))).le
    · rw [pathPerm_fix_outside s L j hmem]

theorem no_debt_along_reach {v e f X0 X r F}
    (hn : Nonnegative v) (hf : IsLocalFloor v e f)
    (hm : Maximum v e f X0 X r F)
    {s i : Agent} {g a : Good} (hsr : s ≠ r) (hg : g ∈ F)
    (hd : MarkDebt v X g s i a) :
    ¬ Relation.ReflTransGen (StrictWholeEnvy v X) s i := by
  intro hr
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp hr with heq | hpath
  · exact hd.1 heq
  · obtain ⟨L, hnd, hc, hl⟩ := simple_chain_of_transGen hpath (Ne.symm hd.1)
    exact no_debt_along_simple_chain hn hf hm hsr hg hd L hnd hc hl

theorem no_debt_along_edge {v e f X0 X r F}
    (hn : Nonnegative v) (hf : IsLocalFloor v e f)
    (hm : Maximum v e f X0 X r F)
    {s i : Agent} {g a : Good} (hsr : s ≠ r) (hg : g ∈ F)
    (hd : MarkDebt v X g s i a) (he : StrictWholeEnvy v X s i) : False :=
  no_debt_along_reach hn hf hm hsr hg hd
    (Relation.ReflTransGen.single he)

theorem no_simple_whole_envy_cycle {v e f X0 X r F}
    (hnn : Nonnegative v) (hf : IsLocalFloor v e f)
    (hm : Maximum v e f X0 X r F)
    (s : Agent) (L : List Agent) (hn : (s :: L).Nodup)
    (hc : List.IsChain (StrictWholeEnvy v X) (s :: L))
    (hclose : StrictWholeEnvy v X (L.getLastD s) s) : False := by
  have hlast : L.getLastD s ≠ s := by
    intro h
    rw [h] at hclose
    exact lt_irrefl _ hclose
  apply no_whole_envy_permutation hnn hf hm (pathPerm s L)
  · intro i hi
    by_cases hilast : i = L.getLastD s
    · subst i
      rw [pathPerm_last]
      exact hclose
    · have hmem : i ∈ s :: L := by
        by_contra hh
        exact hi (pathPerm_fix_outside s L i hh)
      exact pathPerm_strict_before_last v X s L hn hc i hmem hilast
  · refine ⟨L.getLastD s, ?_⟩
    rw [pathPerm_last]
    exact Ne.symm hlast

theorem envy_acyclic {v e f X0 X r F}
    (hn : Nonnegative v) (hf : IsLocalFloor v e f)
    (hm : Maximum v e f X0 X r F) :
    ∀ i, ¬ Relation.TransGen (StrictWholeEnvy v X) i i := by
  intro i h
  cases h with
  | single he => exact lt_irrefl _ he
  | @tail j _ hr he =>
    have hij : i ≠ j := by intro h; subst j; exact lt_irrefl _ he
    obtain ⟨L, hnd, hc, hl⟩ := simple_chain_of_transGen hr hij
    exact no_simple_whole_envy_cycle hn hf hm i L hnd hc (by simpa only [hl] using he)

theorem some_source_reaches {v e f X0 X r F}
    (hn : Nonnegative v) (hf : IsLocalFloor v e f)
    (hm : Maximum v e f X0 X r F) (i : Agent) :
    ∃ s, SeedSource v X s ∧ Relation.ReflTransGen (StrictWholeEnvy v X) s i := by
  classical
  let E := StrictWholeEnvy v X
  let R := Relation.TransGen E
  have : IsTrans Agent R := ⟨fun _ _ _ h1 h2 => h1.trans h2⟩
  have : Std.Irrefl R := ⟨envy_acyclic hn hf hm⟩
  have hw : WellFounded R := Finite.wellFounded_of_trans_of_irrefl R
  refine hw.induction (C := fun i => ∃ s, SeedSource v X s ∧
    Relation.ReflTransGen E s i) i ?_
  intro j ih
  by_cases hs : SeedSource v X j
  · exact ⟨j, hs, Relation.ReflTransGen.refl⟩
  · have hex : ∃ k, E k j := by by_contra! h; exact hs h
    obtain ⟨k, hk⟩ := hex
    obtain ⟨s, hs, hr⟩ := ih k (Relation.TransGen.single hk)
    exact ⟨s, hs, Relation.ReflTransGen.tail hr hk⟩

def Advances (v : Valuation) (e : Good) (f : Agent → ℝ)
    (X : Agent → Finset Good) : Prop :=
  HasCompleteEFX v ∨ ∃ Y s t x, LocalEight v e f Y s t x ∧
    ∀ i, value v i (X i) ≤ value v i (Y i)

theorem source_append_or_debt {v e f X r F}
    (hn : Nonnegative v) (h7 : LocalSeven v e f X r F)
    {s : Agent} (hsr : s ≠ r) (hs : SeedSource v X s)
    {g : Good} (hg : g ∈ F) :
    Advances v e f X ∨ ∃ i a, MarkDebt v X g s i a := by
  classical
  by_cases hd : ∃ i a, MarkDebt v X g s i a
  · exact Or.inr hd
  left
  right
  have hgfree : g ∉ X s := h7.inventory.free g hg s
  have hE : LiteralEFX v (appendFree X s g) := by
    apply source_append_literalEFX hn h7.efx hgfree hs
    intro i his a ha
    have hc : ((X s).erase a).card = 1 := by
      rw [Finset.card_erase_of_mem ha, h7.pairs s hsr]
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hc
    have hbm : b ∈ (X s).erase a := by simp [hb]
    have hbX : b ∈ X s := Finset.mem_of_mem_erase hbm
    have hbg : b ≠ g := (Frame.ofLocal h7).member_ne_free hg hbX
    have hpay : v i b + v i g ≤ value v i (X i) := by
      by_contra! hgt
      exact hd ⟨i, b, his, hbX, hgt⟩
    simpa [hb, value, hbg.symm, add_comm] using hpay
  have hInv := h7.inventory.append s hg
  have hcard : (F.erase g).card = 1 := by
    rw [Finset.card_erase_of_mem hg, h7.free_card]
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
  have hInv' : PartialInventory (appendFree X s g) {x} := by simpa [hx] using hInv
  have hbare : appendFree X s g r = {e} := by
    simpa [appendFree, hsr.symm] using h7.bare
  have hsize : ∀ i, i ≠ r →
      (appendFree X s g i).card = if i = s then 3 else 2 := by
    intro i hir
    by_cases his : i = s
    · subst i
      simp [appendFree, Finset.card_insert_of_notMem hgfree, h7.pairs s hsr]
    · simpa [appendFree, his] using h7.pairs i hir
  have hmono := append_receipt_mono (X := X) (r := s) (x := g) hn hgfree
  exact ⟨appendFree X s g, r, s, x,
    ⟨hInv', hbare, hsr, hsize, fun i => (h7.floor i).trans (hmono i), hE⟩, hmono⟩

end Pro4AllShared.Seven
