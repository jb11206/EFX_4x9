import Pro4AllShared.EightGraphPairs

/-! The selected pair-source owner cannot be unsafe for a T mark plus x.
The actual T-source path is shrunk to seven and the proved revival is used.
This supplies the chosen-P-owner safety used by both unsafe cash crossings. -/

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

/-- Pure geometry of shrinking the distinguished triple to an actual
marked pair with x. All other non-bare rows become literal pairs. -/
theorem EightFrame.cropTriple_to_seven
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t : Agent} {x a : Good}
    (hn : Nonnegative v) (hf : IsLocalFloor v e f)
    (h : EightFrame e X r t x) (ha : a ∈ X t)
    (hfloor : ∀ i, f i ≤ value v i (takeMarkWithFree X t a x i)) :
    LocalSeven v e f (takeMarkWithFree X t a x) r ((X t).erase a) := by
  classical
  have hInv := h.inventory.takeMarkWithFree ha
  have hfree : ((X t).erase a).card = 2 := by
    rw [Finset.card_erase_of_mem ha, h.sizes t h.triple_ne]
    simp
  have hax : a ≠ x := by
    intro hh
    exact h.inventory.free x (Finset.mem_singleton_self x) t (hh ▸ ha)
  have hbare : takeMarkWithFree X t a x r = {e} := by
    simpa [takeMarkWithFree, h.triple_ne.symm] using h.bare
  have hpair : ∀ i, i ≠ r → (takeMarkWithFree X t a x i).card = 2 := by
    intro i hir
    by_cases hit : i = t
    · subst i
      simp [takeMarkWithFree, hax]
    · simpa [takeMarkWithFree, hit] using h.sizes i hir
  exact local_seven_of_pairs hn hf hInv hfree hbare hpair hfloor

theorem EightMaximum.complete_of_selected_pair_owner_unsafe_permutation
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B K : Agent} {x p m : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e)
    (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x)
    (hBr : B ≠ r) (hBt : B ≠ t)
    (hd : MarkDebt v X x B K p) (hmT : m ∈ X t)
    (hunsafe : value v B (X B) < v B m + v B x)
    (σ : Equiv.Perm Agent) (hσK : σ K = t) (hσB : σ B = B)
    (hpath : ∀ j, j ≠ K → σ j ≠ j → StrictWholeEnvy v X j (σ j)) :
    HasCompleteEFX v := by
  classical
  have hKB : K ≠ B := hd.1
  have hp : p ∈ X B := hd.2.1
  have hmarks : ∀ i : Agent, ∃ a, a ∈ X i :=
    fun i => (EightFrame.ofLocal hm.state).nonempty i
  choose c hc using hmarks
  let a : Agent → Good := fun i => if i = t then m else if i = B then p else c i
  have hat : a t = m := by simp [a]
  have haB : a B = p := by simp [a, hBt]
  have ha : ∀ i, a i ∈ X i := by
    intro i
    by_cases hit : i = t
    · subst i
      simpa only [hat] using hmT
    by_cases hiB : i = B
    · subst i
      simpa only [haB] using hp
    · simp [a, hit, hiB, hc]
  let R : Agent → Finset Good := fun i => X (σ i)
  let M : Agent → Good := fun i => a (σ i)
  let τ := Equiv.swap B K
  have hR := (EightFrame.ofLocal hm.state).reindex σ
  have hM : ∀ i, M i ∈ R i := fun i => ha (σ i)
  have hRK : R K = X t := by simp [R, hσK]
  have hRB : R B = X B := by simp [R, hσB]
  have hMK : M K = m := by simp [M, hσK, hat]
  have hMB : M B = p := by simp [M, hσB, haB]
  have hbareB : σ.symm r ≠ B := by
    intro hh
    have hEq := congrArg σ hh
    rw [Equiv.apply_symm_apply, hσB] at hEq
    exact hBr hEq.symm
  have hbareK : σ.symm r ≠ K := by
    intro hh
    have hEq := congrArg σ hh
    rw [Equiv.apply_symm_apply, hσK] at hEq
    exact hm.state.triple_ne hEq.symm
  have hfix : τ (σ.symm r) = σ.symm r :=
    Equiv.swap_apply_of_ne_of_ne hbareB hbareK
  have htri : σ.symm t = K := by rw [← hσK]; simp
  let S := markShift R M τ
  have hS : EightFrame e S (σ.symm r) K x := by
    simpa only [htri] using hR.markShift M hM τ hfix
  have hSB : S B = insert m ((X B).erase p) := by
    change insert (M (τ B)) ((R B).erase (M B)) = _
    rw [show τ B = K from Equiv.swap_apply_left B K, hMK, hRB, hMB]
  have hSK : S K = insert p ((X t).erase m) := by
    change insert (M (τ K)) ((R K).erase (M K)) = _
    rw [show τ K = B from Equiv.swap_apply_right B K, hMB, hRK, hMK]
  have hpS : p ∈ S K := by simp [hSK]
  let Y := takeMarkWithFree S K p x
  have hYK : Y K = {p,x} := by simp [Y, takeMarkWithFree]
  have hYB : Y B = insert m ((X B).erase p) := by
    simpa [Y, takeMarkWithFree, Ne.symm hKB] using hSB
  have hOther : ∀ j, j ≠ B → j ≠ K → Y j = X (σ j) := by
    intro j hjB hjK
    change takeMarkWithFree S K p x j = X (σ j)
    simp only [takeMarkWithFree, if_neg hjK]
    change insert (M (τ j)) ((R j).erase (M j)) = R j
    rw [show τ j = j from Equiv.swap_apply_of_ne_of_ne hjB hjK,
      Finset.insert_erase (hM j)]
  have hpx : p ≠ x := by simpa using hm.state.inventory.not_free_of_mem hp
  have hKGain : value v K (X K) < value v K (Y K) := by
    rw [hYK]
    simpa [value, hpx] using hd.2.2
  have hmNot : m ∉ (X B).erase p := by
    intro hh
    exact hBt (hm.state.inventory.owner_unique (Finset.mem_of_mem_erase hh) hmT)
  have hBGain : value v B (X B) < value v B (Y B) := by
    rw [hYB, value_insert v B m ((X B).erase p) hmNot]
    have hmate := hm.pair_free_price_le_mate hn hf hBr hBt hp
    linarith
  have hmono : ∀ j, value v j (X j) ≤ value v j (Y j) := by
    intro j
    by_cases hjK : j = K
    · subst j
      exact hKGain.le
    by_cases hjB : j = B
    · subst j
      exact hBGain.le
    rw [hOther j hjB hjK]
    by_cases hfix : σ j = j
    · rw [hfix]
    · exact (hpath j hjK hfix).le
  have h7 := hS.cropTriple_to_seven hn hf hpS
    (fun j => (hm.state.floor j).trans (hmono j))
  have htGain : value v t (X t) < value v t (Y t) := by
    by_cases htK : t = K
    · simpa only [htK] using hKGain
    · rw [hOther t hBt.symm htK]
      have htMove : σ t ≠ t := by
        intro hh
        exact htK (σ.injective (hh.trans hσK.symm))
      exact hpath t htK htMove
  exact hm.complete_of_monotone_seven hn he hf h7 hmono htGain

/-- The immediate unsafe chosen-P-owner payoff in the pinned chapter 3.
The T path may have length zero. The two omitted physical T labels are
the exact two frees in the intermediate seven-state. -/
theorem EightMaximum.complete_of_selected_pair_owner_unsafe
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B K : Agent} {x p m : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e)
    (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x)
    (hBr : B ≠ r) (hBt : B ≠ t) (hB : SeedSource v X B)
    (hd : MarkDebt v X x B K p)
    (hr : Relation.ReflTransGen (StrictWholeEnvy v X) t K)
    (hmT : m ∈ X t) (hunsafe : value v B (X B) < v B m + v B x) :
    HasCompleteEFX v := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp hr with heq | hpath
  · subst K
    apply hm.complete_of_selected_pair_owner_unsafe_permutation hn he hf hBr hBt
      hd hmT hunsafe (Equiv.refl Agent) rfl rfl
    intro j _ hj
    exact False.elim (hj rfl)
  · have htK : t ≠ K := by intro hh; subst K; exact hm.envy_acyclic t hpath
    obtain ⟨L, hnd, hc, hl⟩ := simple_chain_of_transGen hpath htK
    have hBmem := source_not_mem_strict_chain hB hBt L hc
    apply hm.complete_of_selected_pair_owner_unsafe_permutation hn he hf hBr hBt
      hd hmT hunsafe (pathPerm t L)
      (by rw [← hl, pathPerm_last]) (pathPerm_fix_outside t L B hBmem)
    intro j hj hmove
    have hmem : j ∈ t :: L := by
      by_contra hnot
      exact hmove (pathPerm_fix_outside t L j hnot)
    exact pathPerm_strict_before_last v X t L hnd hc j hmem
      (fun h => hj (h.trans hl))

theorem EightMaximum.selected_pair_owner_triple_mixed_paid
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B K : Agent} {x p m : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e)
    (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x) (hNo : ¬ HasCompleteEFX v)
    (hBr : B ≠ r) (hBt : B ≠ t) (hB : SeedSource v X B)
    (hd : MarkDebt v X x B K p)
    (hr : Relation.ReflTransGen (StrictWholeEnvy v X) t K) (hmT : m ∈ X t) :
    v B m + v B x ≤ value v B (X B) := by
  by_contra! hunsafe
  exact hNo (hm.complete_of_selected_pair_owner_unsafe hn he hf hBr hBt hB hd hr hmT hunsafe)

/-- In every unresolved nonunique T-source state, some actual marked pair
debt from a pure source is reached from T. With three sources, denying this
would force a pair-only zero/one-positive circuit through the sole other row. -/
theorem EightMaximum.exists_selected_pair_source_debt
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t : Agent} {x : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e)
    (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x) (hNo : ¬ HasCompleteEFX v)
    (hT : SeedSource v X t) :
    ∃ B K p, B ≠ r ∧ B ≠ t ∧ SeedSource v X B ∧
      MarkDebt v X x B K p ∧ Relation.ReflTransGen (StrictWholeEnvy v X) t K := by
  classical
  by_contra hnone
  have hbare : ¬ SeedSource v X r :=
    fun hr => hNo (local_eight_bare_source_complete hn he hm.state hr)
  have hnoreach {B K : Agent} {p : Good}
      (hBr : B ≠ r) (hBt : B ≠ t) (hB : SeedSource v X B)
      (hd : MarkDebt v X x B K p) :
      ¬ Relation.ReflTransGen (StrictWholeEnvy v X) t K := by
    intro hp
    exact hnone ⟨B, K, p, hBr, hBt, hB, hd, hp⟩
  have hother : ∃ B, SeedSource v X B ∧ B ≠ t := by
    by_contra! hu
    exact hNo (hm.triple_unique_source_complete hn he hf hT hu)
  obtain ⟨B, hB, hBt⟩ := hother
  have hBr : B ≠ r := by intro hh; subst B; exact hbare hB
  have debtor (S : Agent) (hSr : S ≠ r) (hSt : S ≠ t) (hS : SeedSource v X S) :
      ∃ K p, MarkDebt v X x S K p := by
    rcases hm.pair_source_append_or_debt hn hSr hSt hS with hfull | hd
    · exact False.elim (hNo hfull)
    · exact hd
  obtain ⟨K, p, hBK⟩ := debtor B hBr hBt hB
  obtain ⟨D, hD, hDK⟩ := hm.some_source_reaches K
  have hDB : D ≠ B := by
    intro hh
    subst D
    exact hm.no_pair_debt_along_reach hn hf hBr hBt hBK hDK
  have hDt : D ≠ t := by
    intro hh
    subst D
    exact hnoreach hBr hBt hB hBK hDK
  have hDr : D ≠ r := by intro hh; subst D; exact hbare hD
  have hroles := four_agent_roles_exhaust B D r t hDB.symm hBr hBt hDr hDt
    hm.state.triple_ne.symm
  obtain ⟨L, q, hDL⟩ := debtor D hDr hDt hD
  have hBL : Relation.ReflTransGen (StrictWholeEnvy v X) B L := by
    obtain ⟨S, hS, hSL⟩ := hm.some_source_reaches L
    rcases hroles S with hh | hh | hh | hh
    · simpa only [hh] using hSL
    · subst S
      exact False.elim (hm.no_pair_debt_along_reach hn hf hDr hDt hDL hSL)
    · subst S
      exact False.elim (hbare hS)
    · subst S
      exact False.elim (hnoreach hDr hDt hD hDL hSL)
  have hKD : K ≠ D := by
    intro hh
    subst K
    exact hm.no_mixed_two_pair_source_reach hn hf hBr hBt hDr hDt hD hBK hDL hBL
  have hLB : L ≠ B := by
    intro hh
    subst L
    exact hm.no_mixed_two_pair_source_reach hn hf hDr hDt hBr hBt hB hDL hBK hDK
  have hKt : K ≠ t := by
    intro hh
    subst K
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hDK with heq | hp
    · exact hDt heq.symm
    · exact seedSource_no_transGen hT D hp
  have hLt : L ≠ t := by
    intro hh
    subst L
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hBL with heq | hp
    · exact hBt heq.symm
    · exact seedSource_no_transGen hT B hp
  have hKr : K = r := by
    rcases hroles K with hh | hh | hh | hh
    · exact False.elim (hBK.1 hh)
    · exact False.elim (hKD hh)
    · exact hh
    · exact False.elim (hKt hh)
  have hLr : L = r := by
    rcases hroles L with hh | hh | hh | hh
    · exact False.elim (hLB hh)
    · exact False.elim (hDL.1 hh)
    · exact hh
    · exact False.elim (hLt hh)
  subst K
  subst L
  exact hm.no_pair_debt_along_reach hn hf hBr hBt hBK hBL

end Pro4AllShared
