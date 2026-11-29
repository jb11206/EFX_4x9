import Pro4AllShared.EightMovesSafe

/-! Pair-source zero/one-positive circuits keep the original triple intact.
Each zero terminal uses its own omitted physical atom, whose price is at
least the price of x. The single positive terminal uses x itself. -/

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

structure EightFrame (e : Good) (X : Agent → Finset Good)
    (r t : Agent) (x : Good) : Prop where
  inventory : PartialInventory X {x}
  bare : X r = {e}
  triple_ne : t ≠ r
  sizes : ∀ i, i ≠ r → (X i).card = if i = t then 3 else 2

def EightFrame.ofLocal {v e f X r t x} (h : LocalEight v e f X r t x) :
    EightFrame e X r t x := ⟨h.inventory, h.bare, h.triple_ne, h.sizes⟩

theorem EightFrame.nonempty {e X r t x} (h : EightFrame e X r t x) (i : Agent) :
    (X i).Nonempty := by
  by_cases hir : i = r
  · subst i
    simp [h.bare]
  · apply Finset.card_pos.mp
    rw [h.sizes i hir]
    split <;> omega

theorem EightFrame.reindex {e X r t x} (h : EightFrame e X r t x)
    (σ : Equiv.Perm Agent) :
    EightFrame e (fun i => X (σ i)) (σ.symm r) (σ.symm t) x := by
  refine ⟨h.inventory.reindex σ, by simpa using h.bare, ?_, ?_⟩
  · exact fun hh => h.triple_ne (σ.symm.injective hh)
  · intro i hir
    have hir' : σ i ≠ r := by
      intro hh
      exact hir (by simpa using congrArg σ.symm hh)
    have hit : σ i = t ↔ i = σ.symm t := by
      constructor
      · intro hh
        simpa using congrArg σ.symm hh
      · intro hh
        simp [hh]
    simpa [hit] using h.sizes (σ i) hir'

theorem PartialInventory.mark_not_mate
    {X : Agent → Finset Good} {F : Finset Good} (h : PartialInventory X F)
    (a : Agent → Good) (ha : ∀ i, a i ∈ X i) (i j : Agent) :
    a j ∉ (X i).erase (a i) := by
  intro hm
  have hji : j = i := h.owner_unique (ha j) (Finset.mem_of_mem_erase hm)
  subst j
  exact (Finset.mem_erase.mp hm).1 rfl

theorem PartialInventory.markShift
    {X : Agent → Finset Good} {F : Finset Good} (h : PartialInventory X F)
    (a : Agent → Good) (ha : ∀ i, a i ∈ X i) (σ : Equiv.Perm Agent) :
    PartialInventory (EFXFourThird.markShift X a σ) F := by
  classical
  have haInj : Function.Injective a := by
    intro i j hh
    exact h.owner_unique (ha i) (hh.symm ▸ ha j)
  constructor
  · intro g hg i hi
    rcases Finset.mem_insert.mp hi with hh | hm
    · exact h.free g hg (σ i) (hh.symm ▸ ha (σ i))
    · exact h.free g hg i (Finset.mem_of_mem_erase hm)
  · intro z hz
    by_cases hmark : ∃ j, z = a j
    · obtain ⟨j, rfl⟩ := hmark
      refine ⟨σ.symm j, by simp [EFXFourThird.markShift], ?_⟩
      intro i hi
      have he : a j = a (σ i) :=
        (Finset.mem_insert.mp hi).resolve_right (h.mark_not_mate a ha i j)
      apply σ.injective
      simpa using (haInj he).symm
    · have hnot : ∀ i, z ≠ a i := fun i he => hmark ⟨i, he⟩
      have hmem : ∀ i, z ∈ EFXFourThird.markShift X a σ i ↔ z ∈ X i := by
        intro i
        constructor
        · intro hm
          exact Finset.mem_of_mem_erase
            ((Finset.mem_insert.mp hm).resolve_left (hnot (σ i)))
        · intro hi
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hnot i, hi⟩)
      obtain ⟨i, hi, hu⟩ := h.owned z hz
      exact ⟨i, (hmem i).mpr hi, fun j hj => hu j ((hmem j).mp hj)⟩

theorem EightFrame.markShift {e X r t x} (h : EightFrame e X r t x)
    (a : Agent → Good) (ha : ∀ i, a i ∈ X i)
    (σ : Equiv.Perm Agent) (hfix : σ r = r) :
    EightFrame e (EFXFourThird.markShift X a σ) r t x := by
  refine ⟨h.inventory.markShift a ha σ, ?_, h.triple_ne, ?_⟩
  · change insert (a (σ r)) ((X r).erase (a r)) = {e}
    rw [hfix, Finset.insert_erase (ha r), h.bare]
  · intro i hir
    unfold EFXFourThird.markShift
    rw [Finset.card_insert_of_notMem (h.inventory.mark_not_mate a ha i (σ i)),
      Finset.card_erase_of_mem (ha i), h.sizes i hir]
    split <;> omega

theorem EightFrame.swapFree {e X r t x} (h : EightFrame e X r t x)
    {i : Agent} (hir : i ≠ r) {a : Good} (ha : a ∈ X i) :
    EightFrame e (EFXFourThird.swapFree X i a x) r t a := by
  have hx : x ∉ (X i).erase a := by
    intro hh
    exact h.inventory.free x (Finset.mem_singleton_self x) i
      (Finset.mem_of_mem_erase hh)
  refine ⟨h.inventory.swapFree ha, ?_, h.triple_ne, ?_⟩
  · simpa [EFXFourThird.swapFree, Ne.symm hir] using h.bare
  · intro j hjr
    by_cases hji : j = i
    · subst j
      simp only [EFXFourThird.swapFree, ite_true]
      rw [Finset.card_insert_of_notMem hx, Finset.card_erase_of_mem ha, h.sizes i hir]
      split <;> omega
    · simpa [EFXFourThird.swapFree, hji] using h.sizes j hjr

theorem EightFrame.toLocalKeepsTriple
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X Y : Agent → Finset Good} {r t s u : Agent} {x y : Good}
    (h : EightFrame e Y s u y) (hn : Nonnegative v) (hf : IsLocalFloor v e f)
    (h8 : LocalEight v e f X r t x) (hT : Y u = X t)
    (hmono : ∀ i, value v i (X i) ≤ value v i (Y i)) :
    LocalEight v e f Y s u y := by
  refine ⟨h.inventory, h.bare, h.triple_ne, h.sizes,
    fun i => (h8.floor i).trans (hmono i), ?_⟩
  intro i j a ha
  by_cases hjs : j = s
  · subst j
    have hae : a = e := by simpa [h.bare] using ha
    subst a
    simpa [h.bare, value] using value_nonnegative v hn i (Y i)
  by_cases hju : j = u
  · subst j
    rw [hT] at ha ⊢
    exact (h8.efx i t a ha).trans (hmono i)
  · have hc : (Y j).card ≤ 2 := by simp [h.sizes j hjs, hju]
    exact (pure_pair_head_le_local hn hf i (Y j)
      (pure_of_bare_inventory h.inventory h.bare hjs) hc a ha).trans
      ((h8.floor i).trans (hmono i))

theorem EightMaximum.pair_free_price_le_mate
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t i : Agent} {x a : Good}
    (hn : Nonnegative v) (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x)
    (hir : i ≠ r) (hit : i ≠ t) (ha : a ∈ X i) :
    v i x ≤ value v i ((X i).erase a) := by
  have hcard : (X i).card = 2 := by simpa [hit] using hm.state.sizes i hir
  obtain ⟨b, hab, hpair⟩ := Seven.pair_repr (X i) hcard ha
  have hb : b ∈ X i := by simp [hpair]
  simpa [hpair, hab, value] using hm.pair_free_price_le_atom hn hf hir hit hb

/-- General physical realization of a pair-only debt circuit with one
actual cash terminal and zero-length terminals using their own refunds. -/
theorem EightMaximum.no_pair_cash_permutation
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t : Agent} {x : Good}
    (hn : Nonnegative v) (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x)
    (a : Agent → Good) (ha : ∀ j, a j ∈ X j)
    (σ τ : Equiv.Perm Agent) (u : Agent)
    (hfixR : τ (σ.symm r) = σ.symm r)
    (hfixT : τ (σ.symm t) = σ.symm t)
    (huR : u ≠ σ.symm r) (huT : u ≠ σ.symm t)
    (hwhole : ∀ i, i ≠ u → τ i = i → σ i ≠ i → StrictWholeEnvy v X i (σ i))
    (hmark : ∀ i, i ≠ u → τ i ≠ i → σ i = i ∧
      MarkDebt v X x (σ (τ i)) i (a (σ (τ i))))
    (hcash : MarkDebt v X x (σ (τ u)) u (a (σ (τ u)))) : False := by
  classical
  let R : Agent → Finset Good := fun i => X (σ i)
  let m : Agent → Good := fun i => a (σ i)
  have hR := (EightFrame.ofLocal hm.state).reindex σ
  have hmem : ∀ i, m i ∈ R i := fun i => ha (σ i)
  have hRucard : (R u).card = 2 := by simpa [huT] using hR.sizes u huR
  obtain ⟨b, hmb, hpair⟩ := Seven.pair_repr (R u) hRucard (hmem u)
  have hmate : (R u).erase (m u) = {b} := by simp [hpair, hmb]
  let S := markShift R m τ
  have hS := hR.markShift m hmem τ hfixR
  have hSu : S u = insert (m (τ u)) {b} := by
    change insert (m (τ u)) ((R u).erase (m u)) = _
    rw [hmate]
  have hbm : m (τ u) ≠ b := by
    intro hh
    have hb : b ∈ R u := by simp [hpair]
    have hr : m (τ u) ∈ R u := hh.symm ▸ hb
    have he : τ u = u := hR.inventory.owner_unique (hmem (τ u)) hr
    have hb' : b ∈ (R u).erase (m u) := by simp [hmate]
    rw [he] at hh
    exact (Finset.mem_erase.mp hb').1 hh.symm
  have hbS : b ∈ S u := by simp [hSu]
  let Y := swapFree S u b x
  have hY := hS.swapFree huR hbS
  have hYu : Y u = insert x {m (τ u)} := by
    simp only [Y, swapFree, ite_true]
    rw [hSu, Finset.erase_insert_of_ne hbm]
    simp
  have hcashGain : value v u (X u) < value v u (Y u) := by
    rw [hYu, value_insert]
    · simpa [m, value, add_comm] using hcash.2.2
    · intro hh
      have he : x = a (σ (τ u)) := Finset.mem_singleton.mp hh
      exact hm.state.inventory.free x (Finset.mem_singleton_self x) (σ (τ u))
        (he.symm ▸ ha (σ (τ u)))
  have hmarkGain : ∀ i, i ≠ u → τ i ≠ i →
      value v i (X i) < value v i (Y i) := by
    intro i hi ht
    obtain ⟨he, hd⟩ := hmark i hi ht
    have hir : i ≠ r := by
      intro hh
      subst i
      have hr' : σ.symm r = r := by
        apply σ.injective
        simpa using he.symm
      rw [hr'] at hfixR
      exact ht hfixR
    have hit : i ≠ t := by
      intro hh
      subst i
      have ht' : σ.symm t = t := by
        apply σ.injective
        simpa using he.symm
      rw [ht'] at hfixT
      exact ht hfixT
    have hri : R i = X i := by change X (σ i) = X i; rw [he]
    have hmi : m i = a i := by change a (σ i) = a i; rw [he]
    have hYi : Y i = S i := by simp [Y, swapFree, hi]
    rw [hYi]
    change value v i (X i) < value v i (insert (m (τ i)) ((R i).erase (m i)))
    rw [value_insert v i (m (τ i)) ((R i).erase (m i))
      (hR.inventory.mark_not_mate m hmem i (τ i)), hri, hmi]
    have hmate' := hm.pair_free_price_le_mate hn hf hir hit (ha i)
    change value v i (X i) < v i (a (σ (τ i))) + value v i ((X i).erase (a i))
    linarith [hd.2.2]
  have hsame : ∀ i, i ≠ u → τ i = i → Y i = X (σ i) := by
    intro i hi ht
    change swapFree S u b x i = X (σ i)
    simp only [swapFree, if_neg hi]
    change insert (m (τ i)) ((R i).erase (m i)) = R i
    rw [ht, Finset.insert_erase (hmem i)]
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
  have hT : Y (σ.symm t) = X t := by
    rw [hsame (σ.symm t) (Ne.symm huT) hfixT]
    simp
  have hLocal := hY.toLocalKeepsTriple hn hf hm.state hT hmono
  have hsize : WeakMovePreservesSize v X Y := by
    intro i heq
    have hi : i ≠ u := by intro hh; subst i; exact (ne_of_lt hcashGain) heq
    have ht : τ i = i := by
      by_contra ht
      exact (ne_of_lt (hmarkGain i hi ht)) heq
    have hs : σ i = i := by
      by_contra hs
      have hlt : value v i (X i) < value v i (Y i) := by
        rw [hsame i hi ht]
        exact hwhole i hi ht hs
      exact (ne_of_lt hlt) heq
    rw [hsame i hi ht, hs]
  exact hm.no_strict_receipt_improvement hLocal hmono hsize ⟨u, hcashGain⟩

theorem source_not_mem_strict_chain
    {v : Valuation} {X : Agent → Finset Good} {q s : Agent}
    (hq : SeedSource v X q) (hqs : q ≠ s)
    (L : List Agent) (hc : List.IsChain (StrictWholeEnvy v X) (s :: L)) :
    q ∉ s :: L := by
  induction L generalizing s with
  | nil => simpa using hqs
  | cons b L ih =>
    obtain ⟨hsb, htail⟩ := List.isChain_cons_cons.mp hc
    have hqb : q ≠ b := by intro hh; subst b; exact hq s hsb
    intro hmem
    rcases List.mem_cons.mp hmem with hhere | hlater
    · exact hqs hhere
    · exact ih hqb htail hlater

theorem EightMaximum.no_mixed_two_pair_source_chain
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t s q u : Agent} {x a b : Good}
    (hnn : Nonnegative v) (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x)
    (hsr : s ≠ r) (hst : s ≠ t) (hqr : q ≠ r) (hqt : q ≠ t)
    (hsq : MarkDebt v X x s q a) (hqu : MarkDebt v X x q u b)
    (L : List Agent) (hn : (s :: L).Nodup)
    (hc : List.IsChain (StrictWholeEnvy v X) (s :: L))
    (hl : L.getLastD s = u) (hq : q ∉ s :: L) : False := by
  classical
  let σ := pathPerm s L
  have hσu : σ u = s := by rw [← hl]; exact pathPerm_last s L
  have hσq : σ q = q := pathPerm_fix_outside s L q hq
  have hqu' : q ≠ u := Ne.symm hqu.1
  have hqs : q ≠ s := hsq.1
  have hmarks : ∀ i : Agent, ∃ c, c ∈ X i :=
    fun i => (EightFrame.ofLocal hm.state).nonempty i
  choose c hmem using hmarks
  let m : Agent → Good := fun i => if i = s then a else if i = q then b else c i
  have hms : m s = a := by simp [m]
  have hmq : m q = b := by simp [m, hqs]
  have hm' : ∀ i, m i ∈ X i := by
    intro i
    by_cases his : i = s
    · subst i
      simpa only [hms] using hsq.2.1
    by_cases hiq : i = q
    · subst i
      simpa only [hmq] using hqu.2.1
    · simp [m, his, hiq, hmem]
  have hbarq : σ.symm r ≠ q := by
    intro hh
    have H := congrArg σ hh
    rw [Equiv.apply_symm_apply, hσq] at H
    exact hqr H.symm
  have hbaru : σ.symm r ≠ u := by
    intro hh
    have H := congrArg σ hh
    rw [Equiv.apply_symm_apply, hσu] at H
    exact hsr H.symm
  have htriq : σ.symm t ≠ q := by
    intro hh
    have H := congrArg σ hh
    rw [Equiv.apply_symm_apply, hσq] at H
    exact hqt H.symm
  have htriu : σ.symm t ≠ u := by
    intro hh
    have H := congrArg σ hh
    rw [Equiv.apply_symm_apply, hσu] at H
    exact hst H.symm
  apply hm.no_pair_cash_permutation hnn hf m hm' σ (Equiv.swap q u) u
    (Equiv.swap_apply_of_ne_of_ne hbarq hbaru)
    (Equiv.swap_apply_of_ne_of_ne htriq htriu) hbaru.symm htriu.symm
  · intro i hi _ hmove
    have hmem' : i ∈ s :: L := by
      by_contra hh
      exact hmove (pathPerm_fix_outside s L i hh)
    exact pathPerm_strict_before_last v X s L hn hc i hmem'
      (fun h => hi (h.trans hl))
  · intro i hi hswap
    have hiq : i = q := by
      by_contra hh
      exact hswap (Equiv.swap_apply_of_ne_of_ne hh hi)
    subst i
    refine ⟨hσq, ?_⟩
    simpa only [Equiv.swap_apply_left, hσu, hms] using hsq
  · simpa only [Equiv.swap_apply_right, hσq, hmq] using hqu

/-- In a pair-only source circuit, a zero-length debtor followed by any
return path is impossible. The old triple stays an actual unchanged packet. -/
theorem EightMaximum.no_mixed_two_pair_source_reach
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t s q u : Agent} {x a b : Good}
    (hn : Nonnegative v) (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x)
    (hsr : s ≠ r) (hst : s ≠ t) (hqr : q ≠ r) (hqt : q ≠ t)
    (hq : SeedSource v X q)
    (hsq : MarkDebt v X x s q a) (hqu : MarkDebt v X x q u b)
    (hr : Relation.ReflTransGen (StrictWholeEnvy v X) s u) : False := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp hr with heq | hpath
  · subst u
    exact hm.no_mixed_two_pair_source_chain hn hf hsr hst hqr hqt hsq hqu []
      (by simp) (by simp) rfl (by simpa using hsq.1)
  · have hsu : s ≠ u := by intro hh; subst u; exact hm.envy_acyclic s hpath
    obtain ⟨L, hnd, hc, hl⟩ := simple_chain_of_transGen hpath hsu
    exact hm.no_mixed_two_pair_source_chain hn hf hsr hst hqr hqt hsq hqu
      L hnd hc hl (source_not_mem_strict_chain hq hsq.1 L hc)

end Pro4AllShared
