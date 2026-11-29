import EFXFourThird.MixedPaths

/-! The two simultaneous strict paths in four-paired-floors-complete.md. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem four_rows_cover (s t u w : Agent)
    (hst : s ≠ t) (hsu : s ≠ u) (hsw : s ≠ w)
    (htu : t ≠ u) (htw : t ≠ w) (huw : u ≠ w) :
    ∀ i : Agent, i = s ∨ i = t ∨ i = u ∨ i = w := by
  let R : Finset Agent := {s,t,u,w}
  have hcard : R.card = Fintype.card Agent := by
    unfold R
    simp [Finset.card_insert_of_notMem, hst, hsu, hsw, htu, htw, huw]
  have h := Finset.eq_univ_of_card R hcard
  intro i
  have hi : i ∈ R := h ▸ Finset.mem_univ i
  simpa [R] using hi

private theorem map_pair_inventory
    {v w : Valuation} {p : Agent → Good} {P : Agent → Finset Good} {g : Good}
    (hs : PairSeed v p P g) (σ : Equiv.Perm Agent) (τ : Equiv.Perm Good)
    (hfloor : ∀ i, w i (p i) ≤ value w i ((P (σ i)).map τ.toEmbedding)) :
    PairSeed w p (fun i => (P (σ i)).map τ.toEmbedding) (τ g) := by
  constructor
  · intro i
    simp [hs.size]
  · intro i
    simpa using hs.free (σ i)
  · intro a ha
    obtain ⟨j, hj, hjuniq⟩ := hs.otherOwned (τ.symm a) (by
      intro h
      exact ha (by rw [← h, Equiv.apply_symm_apply]))
    have he : ∀ i, a ∈ (P (σ i)).map τ.toEmbedding ↔ τ.symm a ∈ P (σ i) := by
      intro i
      rw [← Equiv.apply_symm_apply τ a]
      exact Finset.mem_map_equiv
    refine ⟨σ.symm j, (he _).2 (by simpa using hj), ?_⟩
    intro i hi
    apply σ.injective
    simpa using hjuniq (σ i) ((he i).1 hi)
  · exact hfloor

private theorem two_repr (S : Finset Good) (hS : S.card = 2)
    {a : Good} (ha : a ∈ S) : ∃ b, a ≠ b ∧ S = {a,b} := by
  obtain ⟨b, hb, hsingle⟩ := unique_mate hS ha
  exact ⟨b, hb, hsingle⟩
where
  unique_mate {S : Finset Good} {a : Good} (hSize : S.card = 2)
      (ha : a ∈ S) : ∃ b, a ≠ b ∧ S = {a,b} := by
    have hc : (S.erase a).card = 1 := by rw [Finset.card_erase_of_mem ha, hSize]
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hc
    have hbe : b ∈ S.erase a := by rw [hb]; exact Finset.mem_singleton_self b
    exact ⟨b, (Finset.mem_erase.mp hbe).1.symm, by rw [← hb, Finset.insert_erase ha]⟩

private theorem old_pair_value (v : Valuation) (i : Agent)
    {a b : Good} (hab : a ≠ b) :
    value v i ({a,b} : Finset Good) = v i a + v i b := by
  simp [value, hab]

/-- Pinned crossed-path transfer, oriented toward priority u or t. -/
theorem no_crossed_paths_priority
    {v : Valuation} {p : Agent → Good} {P : Agent → Finset Good}
    {g a c : Good} {ρ s t u w : Agent}
    (hm : PriorityMaximal v p ρ P g) (hn : Nonnegative v)
    (hp : ∀ i, Favorite v i (p i))
    (hst : s ≠ t) (hsu : s ≠ u) (hsw : s ≠ w)
    (htu : t ≠ u) (htw : t ≠ w) (huw : u ≠ w)
    (hsSource : SeedSource v P s)
    (hsuE : StrictWholeEnvy v P s u) (htwE : StrictWholeEnvy v P t w)
    (hswD : MarkDebt v P g s w a) (htuD : MarkDebt v P g t u c)
    (hpriority : ρ = u ∨ ρ = t) : False := by
  classical
  obtain ⟨b, hab, hPs⟩ := two_repr (P s) (hm.seed.size s) hswD.2.1
  obtain ⟨d, hcd, hPt⟩ := two_repr (P t) (hm.seed.size t) htuD.2.1
  have hcP : c ∈ P t := htuD.2.1
  have hdP : d ∈ P t := by simp [hPt]
  have howner : ∀ {i j x y}, i ≠ j → x ∈ P i → y ∈ P j → x ≠ y := by
    intro i j x y hij hx hy he
    exact hij (hm.seed.owner_unique hx (he.symm ▸ hy))
  have hwprice : ∀ x ∈ P w, v w x < v w a := by
    intro x hx
    obtain ⟨y, hxy, hQ⟩ := two_repr (P w) (hm.seed.size w) hx
    have hyP : y ∈ P w := by simp [hQ]
    have hfree := free_price_le_own_atom hm hyP
    have hdebt := hswD.2.2
    rw [hQ, old_pair_value v w hxy] at hdebt
    linarith
  have hglt : v w g < v w a := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hm.seed.size w]; decide)
    exact (free_price_le_own_atom hm hx).trans_lt (hwprice x hx)
  have hblt : v w b < v w a := by
    have hpay := le_of_not_gt (hsSource w)
    change value v w (P s) ≤ value v w (P w) at hpay
    rw [hPs, old_pair_value v w hab] at hpay
    have hmixed := hswD.2.2
    linarith
  have htprice : ∀ x ∈ P t, v w x < v w a := by
    intro x hx
    have hpay : v w x + v w g ≤ value v w (P w) := by
      by_contra! hlt
      exact no_debt_along_edge hm ⟨htw.symm, hx, hlt⟩ htwE
    linarith [hswD.2.2]
  have hbest : p w = a ∨ p w ∈ P u := by
    by_cases he : p w = a
    · exact Or.inl he
    right
    have hpg : p w ≠ g := by
      intro hh
      have hl := hp w a
      rw [hh] at hl
      exact (not_lt_of_ge hl) hglt
    obtain ⟨j, hj, _⟩ := hm.seed.otherOwned (p w) hpg
    rcases four_rows_cover s t u w hst hsu hsw htu htw huw j with hj' | hj' | hj' | hj'
    · subst j
      have gen := hp w a
      rw [hPs, Finset.mem_insert, Finset.mem_singleton] at hj
      rw [hj.resolve_left he] at gen
      exact False.elim ((not_lt_of_ge gen) hblt)
    · subst j
      exact False.elim ((not_lt_of_ge (hp w a)) (htprice _ hj))
    · rwa [hj'] at hj
    · subst j
      exact False.elim ((not_lt_of_ge (hp w a)) (hwprice _ hj))
  have hImproveU : value v u (P u) < value v u ({c,g} : Finset Good) := by
    rw [old_pair_value v u (hm.seed.member_ne_free hcP)]
    exact htuD.2.2
  have hImproveT : value v t (P t) < value v t (P w) := htwE
  have finish (Q : Agent → Finset Good) (g' : Good)
      (hnew : PairSeed v p Q g') (hQ_u : Q u = {c,g}) (hQ_t : Q t = P w) : False := by
    have htStrict : value v ρ (P ρ) < value v ρ (Q ρ) := by
      rcases hpriority with h | h
      · subst ρ
        simpa [hQ_u] using hImproveU
      · subst ρ
        simpa [hQ_t] using hImproveT
    exact (not_lt_of_ge (hm.priority Q g' hnew)) htStrict
  have hOpp : ∀ {i : Agent} {x y : Good}, x ≠ y → p i = x →
      v i (p i) ≤ value v i ({x,y} : Finset Good) := by
    intro i x y hxy he
    rw [he, old_pair_value v i hxy]
    linarith [hn i y]
  have hcover := four_rows_cover s t u w hst hsu hsw htu htw huw
  rcases hbest with hbest | hbest
  · let σ := pathPerm s [u,t,w]
    let τ := Equiv.swap d g
    let Q : Agent → Finset Good := fun i => (P (σ i)).map τ.toEmbedding
    have hσs : σ s = u := by simp [σ, pathPerm, Equiv.swap_apply_def, hst, hsu, hsw]
    have hσt : σ t = w := by simp [σ, pathPerm, Equiv.swap_apply_def, huw.symm, htw.symm, hsw.symm]
    have hσu : σ u = t := by simp [σ, pathPerm, Equiv.swap_apply_def, htu, htu.symm, huw, hst.symm]
    have hσw : σ w = s := by simp [σ, pathPerm]
    have stable (j : Agent) (hjt : j ≠ t) : (P j).map τ.toEmbedding = P j := by
      ext x
      refine ⟨?_, ?_⟩
      · rintro hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
        have hd : y ≠ d := howner hjt hy hdP
        simpa [τ, Equiv.swap_apply_of_ne_of_ne hd (hm.seed.member_ne_free hy)] using hy
      · intro hx
        exact Finset.mem_map.mpr ⟨x, hx, Equiv.swap_apply_of_ne_of_ne (howner hjt hx hdP)
          (hm.seed.member_ne_free hx)⟩
    have hQs : Q s = P u := by unfold Q; rw [hσs]; exact stable u htu.symm
    have hQt : Q t = P w := by unfold Q; rw [hσt]; exact stable w htw.symm
    have hQu : Q u = {c,g} := by
      unfold Q
      rw [hσu, hPt]
      simp [τ, Finset.map_insert, Equiv.swap_apply_of_ne_of_ne hcd (hm.seed.member_ne_free hcP)]
    have hQw : Q w = P s := by unfold Q; rw [hσw]; exact stable s hst
    have hn' : ∀ i, v i (p i) ≤ value v i (Q i) := by
      intro i
      rcases hcover i with h | h | h | h <;> subst i
      · rw [hQs]; exact (hm.seed.native s).trans hsuE.le
      · rw [hQt]; exact (hm.seed.native t).trans hImproveT.le
      · rw [hQu]; exact (hm.seed.native u).trans hImproveU.le
      · rw [hQw, hPs]; exact hOpp hab hbest
    exact finish Q (τ g) (map_pair_inventory hm.seed σ τ hn') hQu hQt
  · obtain ⟨l, hel, hPu⟩ := two_repr (P u) (hm.seed.size u) hbest
    have hlP : l ∈ P u := by simp [hPu]
    let σ := pathPerm t [w,u]
    let τ := (Equiv.swap d l).trans (Equiv.swap l g)
    let Q : Agent → Finset Good := fun i => (P (σ i)).map τ.toEmbedding
    have hσs : σ s = s := by simp [σ, pathPerm, Equiv.swap_apply_def, hst, hsu, hsw]
    have hσt : σ t = w := by simp [σ, pathPerm, Equiv.swap_apply_def, htu, htw]
    have hσu : σ u = t := by simp [σ, pathPerm]
    have hσw : σ w = u := by simp [σ, pathPerm, Equiv.swap_apply_def, huw, htu.symm]
    have stable (j : Agent) (hjt : j ≠ t) (hju : j ≠ u) :
        (P j).map τ.toEmbedding = P j := by
      have hfix (x : Good) (hx : x ∈ P j) : τ x = x := by
        simp [τ, Equiv.swap_apply_of_ne_of_ne (howner hjt hx hdP) (howner hju hx hlP),
          Equiv.swap_apply_of_ne_of_ne (howner hju hx hlP) (hm.seed.member_ne_free hx)]
      ext x
      refine ⟨?_, fun hx => Finset.mem_map.mpr ⟨x, hx, hfix x hx⟩⟩
      rintro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      simpa only [Equiv.toEmbedding_apply, hfix y hy] using hy
    have hQs : Q s = P s := by unfold Q; rw [hσs]; exact stable s hst hsu
    have hQt : Q t = P w := by unfold Q; rw [hσt]; exact stable w htw.symm huw.symm
    have hQu : Q u = {c,g} := by
      unfold Q
      rw [hσu, hPt]
      have hcl := howner htu hcP hlP
      simp [τ, Finset.map_insert, Equiv.swap_apply_def, hcd, hcl, hm.seed.member_ne_free hcP]
    have hQw : Q w = {p w,d} := by
      unfold Q
      rw [hσw, hPu]
      have hpd := howner htu.symm hbest hdP
      have hdl := howner htu hdP hlP
      simp [τ, Finset.map_insert, Equiv.swap_apply_def, hpd, hel, hdl,
        hm.seed.member_ne_free hbest, hm.seed.member_ne_free hdP]
    have hn' : ∀ i, v i (p i) ≤ value v i (Q i) := by
      intro i
      rcases hcover i with h | h | h | h <;> subst i
      · rw [hQs]; exact hm.seed.native s
      · rw [hQt]; exact (hm.seed.native t).trans hImproveT.le
      · rw [hQu]; exact (hm.seed.native u).trans hImproveU.le
      · rw [hQw]; exact hOpp (howner htu.symm hbest hdP) rfl
    exact finish Q (τ g) (map_pair_inventory hm.seed σ τ hn') hQu hQt

end EFXFourThird
