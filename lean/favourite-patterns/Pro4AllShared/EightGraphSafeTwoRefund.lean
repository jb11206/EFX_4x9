import Pro4AllShared.EightMovesSafeCircuits
import Pro4AllShared.EightGraphSafeOne

/-!
# Physical two-vertex zero/one circuit: exact refund-head reduction

This theorem is scoped to the actual refund heads being paid at the moved
receipts. It does not assert that hypothesis from global mixed-x safety.
-/
namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

theorem EightMaximum.no_safe_two_zero_one_of_refund_heads
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B K : Agent} {x p q m : Good}
    (hn : Nonnegative v) (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x)
    (hBr : B ≠ r) (hBt : B ≠ t)
    (hPB : X B = {p,q}) (hpq : p ≠ q)
    (hmT : m ∈ X t)
    (hcrop : value v B (X B) < value v B (insert x ((X t).erase m)))
    (hpair : MarkDebt v X x B K p)
    (σ : Equiv.Perm Agent) (hσK : σ K = t) (hσB : σ B = B)
    (hpath : ∀ i, i ≠ K → σ i ≠ i → StrictWholeEnvy v X i (σ i))
    (hrefund : ∀ i, i ≠ B → HeadBound v i (insert q ((X t).erase m))
      (if i = K then value v i ({p,x} : Finset Good) else value v i (X (σ i)))) :
    False := by
  classical
  have hKB : K ≠ B := hpair.1
  have hBK : B ≠ K := hKB.symm
  have hqB : q ∈ X B := by simp [hPB]
  have hmate : (X B).erase q = {p} := by
    ext a <;> simp [hPB, hpq] <;> aesop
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
      simpa only [haB] using hqB
    · simp [a, hit, hiB, hc]
  let R : Agent → Finset Good := fun i => X (σ i)
  let M : Agent → Good := fun i => a (σ i)
  let τ : Equiv.Perm Agent := Equiv.swap B K
  have hτB : τ B = K := Equiv.swap_apply_left B K
  have hτK : τ K = B := Equiv.swap_apply_right B K
  have hτB' : τ.symm K = B := by
    apply τ.injective
    simpa using hτB.symm
  have hσ' : σ.symm t = K := by
    apply σ.injective
    simpa using hσK.symm
  have hsrB : σ.symm r ≠ B := by
    intro hh
    have H := congrArg σ hh
    rw [Equiv.apply_symm_apply, hσB] at H
    exact hBr H.symm
  have hsrK : σ.symm r ≠ K := by
    intro hh
    have H := congrArg σ hh
    rw [Equiv.apply_symm_apply, hσK] at H
    exact hm.state.triple_ne H.symm
  have hfix : τ (σ.symm r) = σ.symm r :=
    Equiv.swap_apply_of_ne_of_ne hsrB hsrK
  let Z : Agent → Finset Good := fragmentShift R M τ
  have hR := (EightFrame.ofLocal hm.state).reindex σ
  have hM : ∀ i, M i ∈ R i := fun i => ha (σ i)
  have hZ : EightFrame e Z (σ.symm r) B x := by
    simpa only [hσ', hτB'] using hR.fragmentShift M hM τ hfix
  have hMK : M K ∈ Z K := by simp [Z, fragmentShift]
  let Y := swapFree Z K (M K) x
  have hY : EightFrame e Y (σ.symm r) B (M K) := hZ.swapFree hsrK.symm hMK
  have hmarkNot (i : Agent) : M i ∉ (R (τ i)).erase (M (τ i)) :=
    hR.inventory.mark_not_mate M hM (τ i) i
  have hYB : Y B = insert q ((X t).erase m) := by
    simp only [Y, swapFree, if_neg hBK, Z, fragmentShift, hτB, R, M, hσB, hσK, haB, hat]
  have hYK : Y K = ({p,x} : Finset Good) := by
    simp only [Y, swapFree, if_pos rfl, Z, fragmentShift]
    rw [Finset.erase_insert (hmarkNot K)]
    ext a <;> simp [R, M, hτK, hσB, haB, hmate] <;> aesop
  have hYother (i : Agent) (hiB : i ≠ B) (hiK : i ≠ K) :
      Y i = X (σ i) := by
    have hτi : τ i = i := Equiv.swap_apply_of_ne_of_ne hiB hiK
    simp only [Y, swapFree, if_neg hiK, Z, fragmentShift, hτi]
    exact Finset.insert_erase (hM i)
  have hqnot : q ∉ (X t).erase m := by
    intro hh
    exact hBt (hm.state.inventory.owner_unique hqB (Finset.mem_of_mem_erase hh))
  have hxnot : x ∉ (X t).erase m := by
    intro hh
    exact hm.state.inventory.free x (Finset.mem_singleton_self x) t
      (Finset.mem_of_mem_erase hh)
  have hgainB : value v B (X B) < value v B (Y B) := by
    rw [hYB, value_insert v B q _ hqnot]
    rw [value_insert v B x _ hxnot] at hcrop
    have hqprice := hm.pair_free_price_le_atom hn hf hBr hBt hqB
    linarith
  have hgainK : value v K (X K) < value v K (Y K) := by
    have hpx : p ≠ x := by simpa using hm.state.inventory.not_free_of_mem hpair.2.1
    rw [hYK]
    simpa [value, hpx, hpx.symm, add_comm] using hpair.2.2
  have hmono (i : Agent) : value v i (X i) ≤ value v i (Y i) := by
    by_cases hiB : i = B
    · subst i; exact hgainB.le
    by_cases hiK : i = K
    · subst i; exact hgainK.le
    rw [hYother i hiB hiK]
    by_cases hiσ : σ i = i
    · rw [hiσ]
    · exact (hpath i hiK hiσ).le
  have hloc : LocalEight v e f Y (σ.symm r) B (M K) := by
    refine ⟨hY.inventory, hY.bare, hY.triple_ne, hY.sizes,
      fun i => (hm.state.floor i).trans (hmono i), ?_⟩
    intro i j b hb
    by_cases hjB : j = B
    · subst j
      by_cases hiB : i = B
      · subst i
        exact value_erase_le v hn B (Y B) b hb
      have hrec : value v i (Y i) =
          (if i = K then value v i ({p,x} : Finset Good) else value v i (X (σ i))) := by
        by_cases hiK : i = K
        · subst i; simp [hYK]
        · simp [hiK, hYother i hiB hiK]
      rw [hYB] at hb ⊢
      rw [hrec]
      exact hrefund i hiB b hb
    by_cases hjr : j = σ.symm r
    · subst j
      have hbe : b = e := by simpa [hY.bare] using hb
      subst b
      simpa [hY.bare, value] using value_nonnegative v hn i (Y i)
    · have hcj : (Y j).card ≤ 2 := by simp [hY.sizes j hjr, hjB]
      exact (pure_pair_head_le_local hn hf i (Y j)
        (pure_of_bare_inventory hY.inventory hY.bare hjr) hcj b hb).trans
        ((hm.state.floor i).trans (hmono i))
  have hsize : WeakMovePreservesSize v X Y := by
    intro i heq
    have hiB : i ≠ B := by intro hh; subst i; exact (ne_of_lt hgainB) heq
    have hiK : i ≠ K := by intro hh; subst i; exact (ne_of_lt hgainK) heq
    have hiσ : σ i = i := by
      by_contra hh
      have hgain : value v i (X i) < value v i (Y i) := by
        rw [hYother i hiB hiK]
        exact hpath i hiK hh
      exact (ne_of_lt hgain) heq
    rw [hYother i hiB hiK, hiσ]
  exact hm.no_strict_receipt_improvement hloc hmono hsize ⟨B, hgainB⟩

/-- Comparison of the actual refund atom to the actual free atom at the
nonreceiving rows is a sufficient, but not required, head certificate. -/
theorem EightMaximum.no_safe_two_zero_one_of_refund_prices
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B K : Agent} {x p q m : Good}
    (hn : Nonnegative v) (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x)
    (hBr : B ≠ r) (hBt : B ≠ t)
    (hPB : X B = {p,q}) (hpq : p ≠ q) (hB : SeedSource v X B)
    (hmT : m ∈ X t)
    (hcrop : value v B (X B) < value v B (insert x ((X t).erase m)))
    (hpair : MarkDebt v X x B K p)
    (hpath : Relation.TransGen (StrictWholeEnvy v X) t K)
    (hmixed : ∀ i a, a ∈ X t → v i a + v i x ≤ value v i (X i))
    (hprice : ∀ i, i ≠ B → i ≠ K → v i q ≤ v i x) : False := by
  classical
  have htK : t ≠ K := by
    intro hh
    subst K
    exact hm.envy_acyclic t hpath
  obtain ⟨L, hnd, hc, hl⟩ := simple_chain_of_transGen hpath htK
  let σ := pathPerm t L
  have hσK : σ K = t := by rw [← hl]; exact pathPerm_last t L
  have hσB : σ B = B :=
    pathPerm_fix_outside t L B (source_not_mem_strict_chain hB hBt L hc)
  have hpathσ (i : Agent) (hiK : i ≠ K) (hmove : σ i ≠ i) :
      StrictWholeEnvy v X i (σ i) := by
    have hiL : i ∈ t :: L := by
      by_contra hh
      exact hmove (pathPerm_fix_outside t L i hh)
    exact pathPerm_strict_before_last v X t L hnd hc i hiL
      (fun hh => hiK (hh.trans hl))
  have hKprice : v K q ≤ v K x := by
    have hwhole : value v K (X B) ≤ value v K (X K) := le_of_not_gt (hB K)
    rw [hPB] at hwhole
    have hqsum : value v K ({p,q} : Finset Good) = v K p + v K q := by
      simp [value, hpq]
    rw [hqsum] at hwhole
    linarith [hpair.2.2]
  have hqNot : q ∉ (X t).erase m := by
    intro h
    exact hBt (hm.state.inventory.owner_unique (by simp [hPB])
      (Finset.mem_of_mem_erase h))
  have hhead (i : Agent) (hiB : i ≠ B) :
      HeadBound v i (insert q ((X t).erase m)) (value v i (X i)) := by
    intro b hb
    by_cases hbq : b = q
    · subst b
      rw [Finset.erase_insert hqNot]
      exact hm.state.efx i t m hmT
    · have hb' : b ∈ (X t).erase m := (Finset.mem_insert.mp hb).resolve_left hbq
      have hc' : (((X t).erase m).erase b).card = 1 := by
        rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem hmT,
          hm.state.sizes t hm.state.triple_ne]
        simp
      obtain ⟨c, hcret⟩ := Finset.card_eq_one.mp hc'
      have hcm : c ∈ ((X t).erase m).erase b := by simp [hcret]
      have hcT : c ∈ X t := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hcm)
      have hcq : c ≠ q := by
        intro h
        subst c
        exact hqNot (Finset.mem_of_mem_erase hcm)
      have hqval : v i q ≤ v i x := by
        by_cases hiK : i = K
        · subst i; exact hKprice
        · exact hprice i hiB hiK
      rw [Finset.erase_insert_of_ne (Ne.symm hbq), hcret]
      have hm' := hmixed i c hcT
      simpa [value, hcq.symm, add_comm] using
        (show v i c + v i q ≤ value v i (X i) by linarith)
  apply hm.no_safe_two_zero_one_of_refund_heads hn hf hBr hBt hPB hpq hmT hcrop hpair
    σ hσK hσB hpathσ
  intro i hi b hb
  apply (hhead i hi b hb).trans
  by_cases hiK : i = K
  · subst i
    have hpx : p ≠ x := by simpa using hm.state.inventory.not_free_of_mem hpair.2.1
    simp only [if_pos rfl]
    exact (by simpa [value, hpx, hpx.symm, add_comm] using hpair.2.2 :
      value v K (X K) < value v K ({p,x} : Finset Good)).le
  · simp only [if_neg hiK]
    by_cases hh : σ i = i
    · rw [hh]
    · exact (hpathσ i hiK hh).le

#print axioms EightMaximum.no_safe_two_zero_one_of_refund_heads
#print axioms EightMaximum.no_safe_two_zero_one_of_refund_prices

end Pro4AllShared
