import Pro4AllShared.EightMovesPairs

/-! Physical source circuits whose actual T crop receives the free good.
The other terminals retain their own omitted atoms.  Consequently the
only new triple is literally T.erase m with x inserted, and global
mixed-head payment buys every physical deletion, including zero atoms. -/

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

/-- Move erased fragments while keeping each destination's own marked
physical atom.  This is a reindex followed by the inverse mark shift. -/
def fragmentShift (X : Agent → Finset Good) (a : Agent → Good)
    (σ : Equiv.Perm Agent) (i : Agent) : Finset Good :=
  insert (a i) ((X (σ i)).erase (a (σ i)))

theorem fragmentShift_eq_markShift (X : Agent → Finset Good)
    (a : Agent → Good) (σ : Equiv.Perm Agent) :
    fragmentShift X a σ =
      markShift (fun i => X (σ i)) (fun i => a (σ i)) σ.symm := by
  funext i
  simp [fragmentShift, markShift]

theorem EightFrame.fragmentShift {e X r t x} (h : EightFrame e X r t x)
    (a : Agent → Good) (ha : ∀ i, a i ∈ X i)
    (σ : Equiv.Perm Agent) (hfix : σ r = r) :
    EightFrame e (fragmentShift X a σ) r (σ.symm t) x := by
  have hr : σ.symm r = r := by
    apply σ.injective
    simpa using hfix.symm
  have hh := (h.reindex σ).markShift (fun i => a (σ i))
    (fun i => ha (σ i)) σ.symm (by simp only [hr])
  rw [← fragmentShift_eq_markShift] at hh
  simpa only [hr] using hh

/-- A mixed-safe actual crop and two permutation layers realize the
zero terminals without adding any unaudited refund to the triple. -/
theorem EightMaximum.no_safe_fragment_cash_permutation
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t : Agent} {x : Good}
    (hn : Nonnegative v) (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x)
    (hmixed : ∀ i b, b ∈ X t → v i b + v i x ≤ value v i (X i))
    (a : Agent → Good) (ha : ∀ i, a i ∈ X i)
    (σ τ : Equiv.Perm Agent) (u : Agent)
    (hreturn : σ (τ u) = t)
    (hfixR : τ (σ.symm r) = σ.symm r)
    (hwhole : ∀ i, i ≠ u → τ i = i → σ i ≠ i →
      StrictWholeEnvy v X i (σ i))
    (hzero : ∀ i, i ≠ u → τ i ≠ i → σ i = i ∧
      value v i (X i) <
        value v i (insert x ((X (σ (τ i))).erase (a (σ (τ i))))))
    (hcash : value v u (X u) < value v u (insert x ((X t).erase (a t)))) :
    False := by
  classical
  let R : Agent → Finset Good := fun i => X (σ i)
  let M : Agent → Good := fun i => a (σ i)
  let S := fragmentShift R M τ
  have hR := (EightFrame.ofLocal hm.state).reindex σ
  have hM : ∀ i, M i ∈ R i := fun i => ha (σ i)
  have htri : τ.symm (σ.symm t) = u := by
    apply τ.injective
    simpa using congrArg σ.symm hreturn.symm
  have hS : EightFrame e S (σ.symm r) u x := by
    simpa only [htri] using hR.fragmentShift M hM τ hfixR
  have huR : u ≠ σ.symm r := hS.triple_ne
  have hMu : M u ∈ S u := by simp [S, fragmentShift]
  let Y := swapFree S u (M u) x
  have hY : EightFrame e Y (σ.symm r) u (M u) := hS.swapFree huR hMu
  have hmarkNot (i : Agent) : M i ∉ (R (τ i)).erase (M (τ i)) :=
    hR.inventory.mark_not_mate M hM (τ i) i
  have hYu : Y u = insert x ((X t).erase (a t)) := by
    simp only [Y, swapFree, ite_true, S, fragmentShift,
      Finset.erase_insert (hmarkNot u)]
    simp only [R, M, hreturn]
  have hcashGain : value v u (X u) < value v u (Y u) := by
    simpa only [hYu] using hcash
  have hrefund : ∀ i, i ≠ r → v i x ≤ v i (a i) := by
    intro i hir
    by_cases hit : i = t
    · subst i
      exact hm.triple_free_price_le_atom_of_safe (ha t)
        (triple_crop_heads_paid_of_mixed hm.state (ha t) hmixed)
    · exact hm.pair_free_price_le_atom hn hf hir hit (ha i)
  have hzeroGain : ∀ i, i ≠ u → τ i ≠ i →
      value v i (X i) < value v i (Y i) := by
    intro i hi hτi
    obtain ⟨hσi, hdebt⟩ := hzero i hi hτi
    have hir : i ≠ r := by
      intro hh
      subst i
      have hr : σ.symm r = r := by
        apply σ.injective
        simpa using hσi.symm
      rw [hr] at hfixR
      exact hτi hfixR
    have hx : x ∉ (X (σ (τ i))).erase (a (σ (τ i))) := by
      intro hh
      exact hm.state.inventory.free x (Finset.mem_singleton_self x)
        (σ (τ i)) (Finset.mem_of_mem_erase hh)
    rw [value_insert v i x _ hx] at hdebt
    have hYi : Y i = insert (a i)
        ((X (σ (τ i))).erase (a (σ (τ i)))) := by
      simp [Y, swapFree, hi, S, fragmentShift, R, M, hσi]
    rw [hYi, value_insert]
    · linarith [hrefund i hir]
    · simpa only [M, R, hσi] using hmarkNot i
  have hsame : ∀ i, i ≠ u → τ i = i → Y i = X (σ i) := by
    intro i hi hτi
    simp only [Y, swapFree, if_neg hi, S, fragmentShift, hτi]
    exact Finset.insert_erase (hM i)
  have hmono : ∀ i, value v i (X i) ≤ value v i (Y i) := by
    intro i
    by_cases hi : i = u
    · subst i
      exact hcashGain.le
    by_cases hτi : τ i = i
    · rw [hsame i hi hτi]
      by_cases hσi : σ i = i
      · rw [hσi]
      · exact (hwhole i hi hτi hσi).le
    · exact (hzeroGain i hi hτi).le
  have hLocal : LocalEight v e f Y (σ.symm r) u (M u) := by
    refine ⟨hY.inventory, hY.bare, hY.triple_ne, hY.sizes,
      fun i => (hm.state.floor i).trans (hmono i), ?_⟩
    intro i j b hb
    by_cases hju : j = u
    · subst j
      rw [hYu] at hb ⊢
      exact (triple_crop_heads_paid_of_mixed hm.state (ha t) hmixed i b hb).trans
        (hmono i)
    by_cases hjr : j = σ.symm r
    · subst j
      have hbe : b = e := by simpa [hY.bare] using hb
      subst b
      simpa [hY.bare, value] using value_nonnegative v hn i (Y i)
    · have hc : (Y j).card ≤ 2 := by simp [hY.sizes j hjr, hju]
      exact (pure_pair_head_le_local hn hf i (Y j)
        (pure_of_bare_inventory hY.inventory hY.bare hjr) hc b hb).trans
        ((hm.state.floor i).trans (hmono i))
  have hsize : WeakMovePreservesSize v X Y := by
    intro i heq
    have hi : i ≠ u := by intro hh; subst i; exact (ne_of_lt hcashGain) heq
    have hτi : τ i = i := by
      by_contra hh
      exact (ne_of_lt (hzeroGain i hi hh)) heq
    have hσi : σ i = i := by
      by_contra hh
      have hg : value v i (X i) < value v i (Y i) := by
        rw [hsame i hi hτi]
        exact hwhole i hi hτi hh
      exact (ne_of_lt hg) heq
    rw [hsame i hi hτi, hσi]
  exact hm.no_strict_receipt_improvement hLocal hmono hsize ⟨u, hcashGain⟩

/-- Two-source circuit with an actual T crop at the cash terminal.
The whole-packet path from the pair source may be empty. -/
theorem EightMaximum.no_safe_two_source_crop_permutation
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B K : Agent} {x p m : Good}
    (hn : Nonnegative v) (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x)
    (hBr : B ≠ r) (hBt : B ≠ t)
    (hmixed : ∀ i a, a ∈ X t → v i a + v i x ≤ value v i (X i))
    (hmT : m ∈ X t)
    (hcrop : value v K (X K) < value v K (insert x ((X t).erase m)))
    (hBT : MarkDebt v X x B t p)
    (σ : Equiv.Perm Agent) (hσK : σ K = B) (hσt : σ t = t)
    (hpath : ∀ i, i ≠ K → σ i ≠ i → StrictWholeEnvy v X i (σ i)) : False := by
  classical
  have hKt : K ≠ t := by intro hh; subst K; exact hBt (hσK.symm.trans hσt)
  have hBc : (X B).card = 2 := by simpa [hBt] using hm.state.sizes B hBr
  obtain ⟨q, hpq, hP⟩ := Seven.pair_repr (X B) hBc hBT.2.1
  have hq : q ∈ X B := by simp [hP]
  have hmate : (X B).erase q = {p} := by
    ext a <;> simp [hP, hpq] <;> aesop
  choose c hc using fun i => (EightFrame.ofLocal hm.state).nonempty i
  let a : Agent → Good := fun i => if i = t then m else if i = B then q else c i
  have hat : a t = m := by simp [a]
  have haB : a B = q := by simp [a, hBt]
  have ha : ∀ i, a i ∈ X i := by
    intro i
    by_cases hit : i = t
    · subst i
      simpa only [hat] using hmT
    by_cases hiB : i = B
    · subst i
      simpa only [haB] using hq
    · simp [a, hit, hiB, hc]
  have hbarT : σ.symm r ≠ t := by
    intro hh
    have H := congrArg σ hh
    rw [Equiv.apply_symm_apply, hσt] at H
    exact hm.state.triple_ne H.symm
  have hbarK : σ.symm r ≠ K := by
    intro hh
    have H := congrArg σ hh
    rw [Equiv.apply_symm_apply, hσK] at H
    exact hBr H.symm
  apply hm.no_safe_fragment_cash_permutation hn hf hmixed a ha σ (Equiv.swap t K) K
    (by rw [Equiv.swap_apply_right, hσt])
    (Equiv.swap_apply_of_ne_of_ne hbarT hbarK)
  · intro i hi _ hmove
    exact hpath i hi hmove
  · intro i hi hswap
    have hit : i = t := by
      by_contra hh
      exact hswap (Equiv.swap_apply_of_ne_of_ne hh hi)
    subst i
    refine ⟨hσt, ?_⟩
    rw [Equiv.swap_apply_left, hσK, haB, hmate]
    have hpx : p ≠ x := by simpa using hm.state.inventory.not_free_of_mem hBT.2.1
    simpa [value, hpx.symm, add_comm] using hBT.2.2
  · simpa only [hat] using hcrop

theorem EightMaximum.no_safe_two_source_crop_reach
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B K : Agent} {x p m : Good}
    (hn : Nonnegative v) (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x)
    (hT : SeedSource v X t) (hBr : B ≠ r) (hBt : B ≠ t)
    (hmixed : ∀ i a, a ∈ X t → v i a + v i x ≤ value v i (X i))
    (hmT : m ∈ X t)
    (hcrop : value v K (X K) < value v K (insert x ((X t).erase m)))
    (hBT : MarkDebt v X x B t p)
    (hr : Relation.ReflTransGen (StrictWholeEnvy v X) B K) : False := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp hr with heq | hp
  · subst K
    apply hm.no_safe_two_source_crop_permutation hn hf hBr hBt hmixed hmT hcrop hBT
      (Equiv.refl Agent) rfl rfl
    intro i _ hi
    exact False.elim (hi rfl)
  · have hBK : B ≠ K := by intro hh; subst K; exact hm.envy_acyclic B hp
    obtain ⟨L, hnd, hc, hl⟩ := simple_chain_of_transGen hp hBK
    have htL := source_not_mem_strict_chain hT hBt.symm L hc
    apply hm.no_safe_two_source_crop_permutation hn hf hBr hBt hmixed hmT hcrop hBT
      (pathPerm B L) (by rw [← hl, pathPerm_last]) (pathPerm_fix_outside B L t htL)
    intro i hi hmove
    have hiL : i ∈ B :: L := by
      by_contra hh
      exact hmove (pathPerm_fix_outside B L i hh)
    exact pathPerm_strict_before_last v X B L hnd hc i hiL
      (fun hh => hi (hh.trans hl))

/-- Three-source circuit with the T crop at the unique cash terminal.
The two zero terminals retain their own omitted physical atoms. -/
theorem EightMaximum.no_safe_three_source_crop_permutation
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B D K : Agent} {x p q m : Good}
    (hn : Nonnegative v) (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x)
    (hBr : B ≠ r) (hBt : B ≠ t) (hDr : D ≠ r) (hDt : D ≠ t) (hBD : B ≠ D)
    (hmixed : ∀ i a, a ∈ X t → v i a + v i x ≤ value v i (X i))
    (hmT : m ∈ X t)
    (hcrop : value v K (X K) < value v K (insert x ((X t).erase m)))
    (hDB : MarkDebt v X x D B q) (hBT : MarkDebt v X x B t p)
    (σ : Equiv.Perm Agent) (hσK : σ K = D) (hσt : σ t = t) (hσB : σ B = B)
    (hpath : ∀ i, i ≠ K → σ i ≠ i → StrictWholeEnvy v X i (σ i)) : False := by
  classical
  have hKt : K ≠ t := by intro hh; subst K; exact hDt (hσK.symm.trans hσt)
  have hKB : K ≠ B := by intro hh; subst K; exact hBD (hσB.symm.trans hσK)
  have hBc : (X B).card = 2 := by simpa [hBt] using hm.state.sizes B hBr
  have hDc : (X D).card = 2 := by simpa [hDt] using hm.state.sizes D hDr
  obtain ⟨b, hpb, hP⟩ := Seven.pair_repr (X B) hBc hBT.2.1
  obtain ⟨d, hqd, hQ⟩ := Seven.pair_repr (X D) hDc hDB.2.1
  have hb : b ∈ X B := by simp [hP]
  have hd : d ∈ X D := by simp [hQ]
  have hPmate : (X B).erase b = {p} := by
    ext a <;> simp [hP, hpb] <;> aesop
  have hQmate : (X D).erase d = {q} := by
    ext a <;> simp [hQ, hqd] <;> aesop
  choose c hc using fun i => (EightFrame.ofLocal hm.state).nonempty i
  let a : Agent → Good := fun i =>
    if i = t then m else if i = B then b else if i = D then d else c i
  have hat : a t = m := by simp [a]
  have haB : a B = b := by simp [a, hBt]
  have haD : a D = d := by simp [a, hDt, hBD.symm]
  have ha : ∀ i, a i ∈ X i := by
    intro i
    by_cases hit : i = t
    · subst i
      simpa only [hat] using hmT
    by_cases hiB : i = B
    · subst i
      simpa only [haB] using hb
    by_cases hiD : i = D
    · subst i
      simpa only [haD] using hd
    · simp [a, hit, hiB, hiD, hc]
  let τ : Equiv.Perm Agent := (Equiv.swap t K).trans (Equiv.swap B K)
  have hτt : τ t = B := by
    change (Equiv.swap B K) ((Equiv.swap t K) t) = B
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
  have hτB : τ B = K := by
    change (Equiv.swap B K) ((Equiv.swap t K) B) = K
    rw [Equiv.swap_apply_of_ne_of_ne hBt hKB.symm, Equiv.swap_apply_left]
  have hτK : τ K = t := by
    change (Equiv.swap B K) ((Equiv.swap t K) K) = t
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hBt.symm hKt.symm]
  have hτfix : ∀ i, i ≠ t → i ≠ B → i ≠ K → τ i = i := by
    intro i hit hiB hiK
    change (Equiv.swap B K) ((Equiv.swap t K) i) = i
    rw [Equiv.swap_apply_of_ne_of_ne hit hiK,
      Equiv.swap_apply_of_ne_of_ne hiB hiK]
  have hbarT : σ.symm r ≠ t := by
    intro hh
    have H := congrArg σ hh
    rw [Equiv.apply_symm_apply, hσt] at H
    exact hm.state.triple_ne H.symm
  have hbarB : σ.symm r ≠ B := by
    intro hh
    have H := congrArg σ hh
    rw [Equiv.apply_symm_apply, hσB] at H
    exact hBr H.symm
  have hbarK : σ.symm r ≠ K := by
    intro hh
    have H := congrArg σ hh
    rw [Equiv.apply_symm_apply, hσK] at H
    exact hDr H.symm
  apply hm.no_safe_fragment_cash_permutation hn hf hmixed a ha σ τ K
    (by rw [hτK, hσt]) (hτfix _ hbarT hbarB hbarK)
  · intro i hi _ hmove
    exact hpath i hi hmove
  · intro i hi hτi
    have hcases : i = t ∨ i = B := by
      by_contra! hbad
      exact hτi (hτfix i hbad.1 hbad.2 hi)
    rcases hcases with hh | hh
    · subst i
      refine ⟨hσt, ?_⟩
      rw [hτt, hσB, haB, hPmate]
      have hpx : p ≠ x := by simpa using hm.state.inventory.not_free_of_mem hBT.2.1
      simpa [value, hpx.symm, add_comm] using hBT.2.2
    · subst i
      refine ⟨hσB, ?_⟩
      rw [hτB, hσK, haD, hQmate]
      have hqx : q ≠ x := by simpa using hm.state.inventory.not_free_of_mem hDB.2.1
      simpa [value, hqx.symm, add_comm] using hDB.2.2
  · simpa only [hat] using hcrop

theorem EightMaximum.no_safe_three_source_crop_reach
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B D K : Agent} {x p q m : Good}
    (hn : Nonnegative v) (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x)
    (hBr : B ≠ r) (hBt : B ≠ t) (hDr : D ≠ r) (hDt : D ≠ t) (hBD : B ≠ D)
    (hT : SeedSource v X t) (hB : SeedSource v X B)
    (hmixed : ∀ i a, a ∈ X t → v i a + v i x ≤ value v i (X i))
    (hmT : m ∈ X t)
    (hcrop : value v K (X K) < value v K (insert x ((X t).erase m)))
    (hDB : MarkDebt v X x D B q) (hBT : MarkDebt v X x B t p)
    (hr : Relation.ReflTransGen (StrictWholeEnvy v X) D K) : False := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp hr with heq | hp
  · subst K
    apply hm.no_safe_three_source_crop_permutation hn hf hBr hBt hDr hDt hBD
      hmixed hmT hcrop hDB hBT (Equiv.refl Agent) rfl rfl rfl
    intro i _ hi
    exact False.elim (hi rfl)
  · have hDK : D ≠ K := by intro hh; subst K; exact hm.envy_acyclic D hp
    obtain ⟨L, hnd, hc, hl⟩ := simple_chain_of_transGen hp hDK
    have htL := source_not_mem_strict_chain hT hDt.symm L hc
    have hBL := source_not_mem_strict_chain hB hBD L hc
    apply hm.no_safe_three_source_crop_permutation hn hf hBr hBt hDr hDt hBD
      hmixed hmT hcrop hDB hBT (pathPerm D L)
      (by rw [← hl, pathPerm_last]) (pathPerm_fix_outside D L t htL)
      (pathPerm_fix_outside D L B hBL)
    intro i hi hmove
    have hiL : i ∈ D :: L := by
      by_contra hh
      exact hmove (pathPerm_fix_outside D L i hh)
    exact pathPerm_strict_before_last v X D L hnd hc i hiL
      (fun hh => hi (hh.trans hl))

end Pro4AllShared
