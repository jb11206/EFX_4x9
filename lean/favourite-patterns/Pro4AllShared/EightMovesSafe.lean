import Pro4AllShared.EightGraph

/-! Literal globally safe triple crops and source-path insertion.
No price-positive deletion convention is used. -/

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

theorem PartialInventory.swapFree
    {X : Agent → Finset Good} {i : Agent} {a x : Good}
    (hX : PartialInventory X {x}) (ha : a ∈ X i) :
    PartialInventory (EFXFourThird.swapFree X i a x) {a} := by
  classical
  have hx : ∀ j, x ∉ X j := fun j => hX.free x (Finset.mem_singleton_self x) j
  have hax : a ≠ x := by intro h; subst a; exact hx i ha
  constructor
  · intro g hg j
    have hga : g = a := Finset.mem_singleton.mp hg
    subst g
    by_cases hji : j = i
    · subst j
      simp [EFXFourThird.swapFree, hax]
    · intro hj
      have hj' : a ∈ X j := by simpa [EFXFourThird.swapFree, hji] using hj
      exact hji (hX.owner_unique hj' ha)
  · intro g hg
    have hga : g ≠ a := by simpa using hg
    by_cases hgx : g = x
    · subst g
      refine ⟨i, by simp [EFXFourThird.swapFree], ?_⟩
      intro j hj
      by_contra hji
      exact hx j (by simpa [EFXFourThird.swapFree, hji] using hj)
    · have hmem : ∀ j, g ∈ EFXFourThird.swapFree X i a x j ↔ g ∈ X j := by
        intro j
        by_cases hji : j = i
        · subst j
          simp [EFXFourThird.swapFree, hgx, hga]
        · simp [EFXFourThird.swapFree, hji]
      obtain ⟨j, hj, hu⟩ := hX.owned g (by simpa using hgx)
      exact ⟨j, (hmem j).mpr hj, fun k hk => hu k ((hmem k).mp hk)⟩

/-- A literal three-good replacement of the old triple keeps the local
eight shape when all its heads are bought at the old receipts. -/
theorem local_eight_safe_triple_swap
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t i : Agent} {x a : Good}
    (h8 : LocalEight v e f X r t x) (ha : a ∈ X t)
    (σ : Equiv.Perm Agent) (hreturn : σ i = t)
    (hmono : ∀ j, value v j (X j) ≤ value v j (swapFree (fun k => X (σ k)) i a x j))
    (hbills : ∀ j b, b ∈ insert x ((X t).erase a) →
      value v j ((insert x ((X t).erase a)).erase b) ≤ value v j (X j)) :
    LocalEight v e f (swapFree (fun k => X (σ k)) i a x) (σ.symm r) i a := by
  classical
  let R : Agent → Finset Good := fun j => X (σ j)
  let Y := swapFree R i a x
  have hiR : a ∈ R i := by simpa [R, hreturn] using ha
  have hInv : PartialInventory Y {a} := (h8.inventory.reindex σ).swapFree hiR
  have hir : i ≠ σ.symm r := by
    intro h
    exact h8.triple_ne (by rw [← hreturn, h, Equiv.apply_symm_apply])
  have hx : x ∉ (X t).erase a := by
    intro hh
    exact h8.inventory.free x (Finset.mem_singleton_self x) t
      (Finset.mem_of_mem_erase hh)
  have hbare : Y (σ.symm r) = {e} := by
    simpa [Y, swapFree, Ne.symm hir, R] using h8.bare
  have hsize : ∀ j, j ≠ σ.symm r → (Y j).card = if j = i then 3 else 2 := by
    intro j hjr
    by_cases hji : j = i
    · subst j
      simp only [Y, swapFree, ite_true, R, hreturn]
      rw [Finset.card_insert_of_notMem hx, Finset.card_erase_of_mem ha,
        h8.sizes t h8.triple_ne]
      simp
    · have hjr' : σ j ≠ r := by
        intro h
        exact hjr (by simpa using congrArg σ.symm h)
      have hjt : σ j ≠ t := by
        intro h
        exact hji (σ.injective (h.trans hreturn.symm))
      simpa [Y, swapFree, hji, R, hjt] using h8.sizes (σ j) hjr'
  refine ⟨hInv, hbare, hir, hsize, fun j => (h8.floor j).trans (hmono j), ?_⟩
  intro j k b hb
  by_cases hki : k = i
  · subst k
    have hY : Y i = insert x ((X t).erase a) := by simp [Y, swapFree, R, hreturn]
    change b ∈ Y i at hb
    change value v j ((Y i).erase b) ≤ value v j (Y j)
    rw [hY] at hb ⊢
    exact (hbills j b hb).trans (hmono j)
  · have hY : Y k = X (σ k) := by simp [Y, swapFree, hki, R]
    change b ∈ Y k at hb
    change value v j ((Y k).erase b) ≤ value v j (Y j)
    rw [hY] at hb ⊢
    exact (h8.efx j (σ k) b hb).trans (hmono j)

theorem EightMaximum.no_safe_triple_crop_permutation
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t i : Agent} {x a : Good}
    (hm : EightMaximum v e f X r t x) (ha : a ∈ X t)
    (σ : Equiv.Perm Agent) (hreturn : σ i = t) (hti : t ≠ i)
    (hpath : ∀ j, j ≠ i → σ j ≠ j → StrictWholeEnvy v X j (σ j))
    (hgain : value v i (X i) ≤ value v i (insert x ((X t).erase a)))
    (hbills : ∀ j b, b ∈ insert x ((X t).erase a) →
      value v j ((insert x ((X t).erase a)).erase b) ≤ value v j (X j)) : False := by
  classical
  let Y := swapFree (fun j => X (σ j)) i a x
  have hYi : Y i = insert x ((X t).erase a) := by simp [Y, swapFree, hreturn]
  have hmono : ∀ j, value v j (X j) ≤ value v j (Y j) := by
    intro j
    by_cases hji : j = i
    · subst j
      simpa [hYi] using hgain
    · by_cases hfix : σ j = j
      · simp [Y, swapFree, hji, hfix]
      · simpa [Y, swapFree, hji] using (hpath j hji hfix).le
  have hY := local_eight_safe_triple_swap hm.state ha σ hreturn hmono hbills
  have hsize : WeakMovePreservesSize v X Y := by
    intro j heq
    by_cases hji : j = i
    · subst j
      have hnew : (Y i).card = 3 := by simpa using hY.sizes i hY.triple_ne
      rw [hnew]
      by_cases hir : i = r
      · subst i
        simp [hm.state.bare]
      · rw [hm.state.sizes i hir]
        split <;> omega
    · have hfix : σ j = j := by
        by_contra hfix
        have hlt : value v j (X j) < value v j (Y j) := by
          simpa [Y, swapFree, hji, StrictWholeEnvy] using hpath j hji hfix
        exact (ne_of_lt hlt) heq
      simp [Y, swapFree, hji, hfix]
  have htMove : σ t ≠ t := by
    intro hfix
    exact hti (σ.injective (hfix.trans hreturn.symm))
  have htGain : value v t (X t) < value v t (Y t) := by
    simpa [Y, swapFree, hti, StrictWholeEnvy] using hpath t hti htMove
  exact hm.no_strict_receipt_improvement hY hmono hsize ⟨t, htGain⟩

/-- A globally safe actual T-erasure plus x costs strictly less than the
old receipt at any different row strictly reachable from T. -/
theorem EightMaximum.safe_triple_crop_lt_of_reach
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t i : Agent} {x a : Good}
    (hm : EightMaximum v e f X r t x) (ha : a ∈ X t)
    (hbills : ∀ j b, b ∈ insert x ((X t).erase a) →
      value v j ((insert x ((X t).erase a)).erase b) ≤ value v j (X j))
    (hr : Relation.TransGen (StrictWholeEnvy v X) t i) :
    value v i (insert x ((X t).erase a)) < value v i (X i) := by
  by_contra! hgain
  have hti : t ≠ i := by intro h; subst i; exact hm.envy_acyclic t hr
  obtain ⟨L, hnd, hc, hl⟩ := simple_chain_of_transGen hr hti
  apply hm.no_safe_triple_crop_permutation ha (pathPerm t L)
    (by rw [← hl, pathPerm_last]) hti ?_ hgain hbills
  intro j hj hmove
  have hmem : j ∈ t :: L := by
    by_contra hnot
    exact hmove (pathPerm_fix_outside t L j hnot)
  exact pathPerm_strict_before_last v X t L hnd hc j hmem
    (fun h => hj (h.trans hl))

/-- The own safe substitution supplies the physical refund inequality. -/
theorem EightMaximum.triple_free_price_le_atom_of_safe
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t : Agent} {x a : Good}
    (hm : EightMaximum v e f X r t x) (ha : a ∈ X t)
    (hbills : ∀ j b, b ∈ insert x ((X t).erase a) →
      value v j ((insert x ((X t).erase a)).erase b) ≤ value v j (X j)) :
    v t x ≤ v t a := by
  by_contra! hgt
  let Y := swapFree X t a x
  have hx : x ∉ (X t).erase a := by
    intro hh
    exact hm.state.inventory.free x (Finset.mem_singleton_self x) t
      (Finset.mem_of_mem_erase hh)
  have htGain : value v t (X t) < value v t (Y t) := by
    simp only [Y, swapFree, ite_true]
    rw [value_insert v t x ((X t).erase a) hx]
    have hv := value_erase v t a (X t) ha
    linarith
  have hmono : ∀ j, value v j (X j) ≤ value v j (Y j) := by
    intro j
    by_cases hj : j = t
    · subst j
      exact htGain.le
    · simp [Y, swapFree, hj]
  have hY := local_eight_safe_triple_swap hm.state ha (Equiv.refl Agent) rfl hmono hbills
  have hsize : WeakMovePreservesSize v X Y := by
    intro j _
    by_cases hj : j = t
    · subst j
      have hcX : (X t).card = 3 := by simpa using hm.state.sizes t hm.state.triple_ne
      have hcY : (Y t).card = 3 := by simpa using hY.sizes t hY.triple_ne
      simp [hcX, hcY]
    · simp [Y, swapFree, hj]
  exact hm.no_strict_receipt_improvement hY hmono hsize ⟨t, htGain⟩

/-- All actual heads of a cropped triple are either an old T head or a
literal T-mark-plus-x pair. This checks the zero-price deletion cases too. -/
theorem triple_crop_heads_paid_of_mixed
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t : Agent} {x a : Good}
    (h8 : LocalEight v e f X r t x) (ha : a ∈ X t)
    (hmixed : ∀ i c, c ∈ X t → v i c + v i x ≤ value v i (X i)) :
    ∀ i b, b ∈ insert x ((X t).erase a) →
      value v i ((insert x ((X t).erase a)).erase b) ≤ value v i (X i) := by
  classical
  intro i b hb
  have hx : x ∉ (X t).erase a := by
    intro hh
    exact h8.inventory.free x (Finset.mem_singleton_self x) t
      (Finset.mem_of_mem_erase hh)
  by_cases hbx : b = x
  · subst b
    rw [Finset.erase_insert hx]
    exact h8.efx i t a ha
  · have hb' : b ∈ (X t).erase a := (Finset.mem_insert.mp hb).resolve_left hbx
    have hc : (((X t).erase a).erase b).card = 1 := by
      rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha,
        h8.sizes t h8.triple_ne]
      simp
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hc
    have hcMem : c ∈ ((X t).erase a).erase b := by simp [hc]
    have hcT : c ∈ X t := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hcMem)
    have hcx : c ≠ x := by
      intro h
      subst c
      exact h8.inventory.free x (Finset.mem_singleton_self x) t hcT
    rw [Finset.erase_insert_of_ne (Ne.symm hbx), hc]
    simpa [value, hcx.symm, add_comm] using hmixed i c hcT

/-- Strict graph sources guard the old whole packet, so only the actual
marked pair invoices can block insertion at a pure-pair source. -/
theorem EightMaximum.pair_source_append_or_debt
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t s : Agent} {x : Good}
    (hn : Nonnegative v) (hm : EightMaximum v e f X r t x)
    (hsr : s ≠ r) (hst : s ≠ t) (hs : SeedSource v X s) :
    HasCompleteEFX v ∨ ∃ i a, MarkDebt v X x s i a := by
  classical
  by_cases hd : ∃ i a, MarkDebt v X x s i a
  · exact Or.inr hd
  left
  refine ⟨appendFree X s x, partial_append_complete hm.state.inventory s, ?_⟩
  apply source_append_literalEFX hn hm.state.efx
    (hm.state.inventory.free x (Finset.mem_singleton_self x) s) hs
  intro i his a ha
  have hcard : (X s).card = 2 := by simpa [hst] using hm.state.sizes s hsr
  have hc : ((X s).erase a).card = 1 := by rw [Finset.card_erase_of_mem ha, hcard]
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hc
  have hbMem : b ∈ (X s).erase a := by simp [hb]
  have hbS := Finset.mem_of_mem_erase hbMem
  have hbx : b ≠ x := by
    intro h
    subst b
    exact hm.state.inventory.free x (Finset.mem_singleton_self x) s hbS
  have hpay : v i b + v i x ≤ value v i (X i) := by
    by_contra! hgt
    exact hd ⟨i, b, his, hbS, hgt⟩
  simpa [hb, value, hbx.symm, add_comm] using hpay

theorem EightMaximum.pair_unique_source_complete
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t s : Agent} {x : Good}
    (hn : Nonnegative v) (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x)
    (hsr : s ≠ r) (hst : s ≠ t) (hs : SeedSource v X s)
    (huniq : ∀ j, SeedSource v X j → j = s) : HasCompleteEFX v := by
  rcases hm.pair_source_append_or_debt hn hsr hst hs with hfull | ⟨i, a, hd⟩
  · exact hfull
  · obtain ⟨j, hj, hr⟩ := hm.some_source_reaches i
    have hjs := huniq j hj
    subst j
    exact False.elim (hm.no_pair_debt_along_reach hn hf hsr hst hd hr)

theorem EightMaximum.triple_unique_source_complete
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t : Agent} {x : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e)
    (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x) (hs : SeedSource v X t)
    (huniq : ∀ j, SeedSource v X j → j = t) : HasCompleteEFX v := by
  classical
  by_contra hNo
  have hreach : ∀ i, Relation.ReflTransGen (StrictWholeEnvy v X) t i := by
    intro i
    obtain ⟨j, hj, hr⟩ := hm.some_source_reaches i
    simpa only [huniq j hj] using hr
  have hmixed : ∀ i a, a ∈ X t → v i a + v i x ≤ value v i (X i) :=
    fun i a ha => hm.triple_cone_mixed_paid hn he hf hNo (hreach i) ha
  apply hNo
  refine ⟨appendFree X t x, partial_append_complete hm.state.inventory t, ?_⟩
  apply source_append_literalEFX hn hm.state.efx
    (hm.state.inventory.free x (Finset.mem_singleton_self x) t) hs
  intro i hit a ha
  have htrans : Relation.TransGen (StrictWholeEnvy v X) t i := by
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp (hreach i) with heq | hp
    · exact False.elim (hit heq)
    · exact hp
  exact (hm.safe_triple_crop_lt_of_reach ha
    (triple_crop_heads_paid_of_mixed hm.state ha hmixed) htrans).le

/-- Every unique-source maximum completes, whatever physical packet the
unique source owns. -/
theorem EightMaximum.unique_source_complete
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t : Agent} {x : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e)
    (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x)
    (huniq : ∃! s, SeedSource v X s) : HasCompleteEFX v := by
  obtain ⟨s, hs, hu⟩ := huniq
  by_cases hsr : s = r
  · subst s
    exact local_eight_bare_source_complete hn he hm.state hs
  by_cases hst : s = t
  · subst s
    exact hm.triple_unique_source_complete hn he hf hs hu
  · exact hm.pair_unique_source_complete hn hf hsr hst hs hu

end Pro4AllShared
