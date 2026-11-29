import Pro4AllShared.EightGraphSafeTwoRefund
import Pro4AllShared.EightGraphSafeTwoNewBareTransport

/-!
# The exact two-vertex path residual: one actual head at the Q holder

The zero terminal's physical refund can only block the path move if a
literal paid comparison fails at the receiver of the old outside pair.
A veto at the new bare row has an independent seven-state recut. This
reduces the missing case; it does not assert the outside-pair refund theorem.
-/
namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

private theorem one_refund_pair_value (v : Valuation) (i : Agent) {a b : Good}
    (h : a ≠ b) : value v i ({a,b} : Finset Good) = v i a + v i b := by
  simp [value, h]

theorem EightMaximum.complete_safe_two_of_q_holder_refund
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B K : Agent} {x p q m : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e)
    (hf : IsLocalFloor v e f) (hm : EightMaximum v e f X r t x)
    (hBr : B ≠ r) (hBt : B ≠ t)
    (hPB : X B = {p,q}) (hpq : p ≠ q) (hB : SeedSource v X B)
    (hmT : m ∈ X t)
    (hcrop : value v B (X B) < value v B (insert x ((X t).erase m)))
    (hpair : MarkDebt v X x B K p)
    (hpath : Relation.TransGen (StrictWholeEnvy v X) t K)
    (hmixed : ∀ i a, a ∈ X t → v i a + v i x ≤ value v i (X i))
    (finish :
      ∀ (σ : Equiv.Perm Agent), σ K = t → σ B = B →
      (∀ i, i ≠ K → σ i ≠ i → StrictWholeEnvy v X i (σ i)) →
      ∀ (i : Agent), i ≠ B → i ≠ K → i ≠ σ.symm r →
      ∀ a ∈ (X t).erase m,
        value v i (X (σ i)) < v i q + v i a → HasCompleteEFX v) :
    HasCompleteEFX v := by
  classical
  by_contra hNo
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
  have hq : q ∈ X B := by simp [hPB]
  have hqNot : q ∉ (X t).erase m := by
    intro h
    exact hBt (hm.state.inventory.owner_unique hq (Finset.mem_of_mem_erase h))
  have hKprice : v K q ≤ v K x := by
    have hwhole : value v K (X B) ≤ value v K (X K) := le_of_not_gt (hB K)
    rw [hPB, one_refund_pair_value v K hpq] at hwhole
    linarith [hpair.2.2]
  have hpx : p ≠ x := by simpa using hm.state.inventory.not_free_of_mem hpair.2.1
  have hKgain : value v K (X K) < value v K ({p,x} : Finset Good) := by
    rw [one_refund_pair_value v K hpx]
    exact hpair.2.2
  let u (i : Agent) :=
    if i = K then value v i ({p,x} : Finset Good) else value v i (X (σ i))
  have hmono (i : Agent) : value v i (X i) ≤ u i := by
    by_cases hiK : i = K
    · subst i; simpa [u] using hKgain.le
    · simp only [u, if_neg hiK]
      by_cases ho : σ i = i
      · rw [ho]
      · exact (hpathσ i hiK ho).le
  apply hm.no_safe_two_zero_one_of_refund_heads hn hf hBr hBt hPB hpq hmT
    hcrop hpair σ hσK hσB hpathσ
  intro i hiB b hb
  change value v i ((insert q ((X t).erase m)).erase b) ≤ u i
  by_cases hbq : b = q
  · subst b
    rw [Finset.erase_insert hqNot]
    exact (hm.state.efx i t m hmT).trans (hmono i)
  have hb' : b ∈ (X t).erase m := (Finset.mem_insert.mp hb).resolve_left hbq
  have hc' : (((X t).erase m).erase b).card = 1 := by
    rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem hmT,
      hm.state.sizes t hm.state.triple_ne]
    simp
  obtain ⟨a,hA⟩ := Finset.card_eq_one.mp hc'
  have ha' : a ∈ ((X t).erase m).erase b := by simp [hA]
  have ha : a ∈ (X t).erase m := Finset.mem_of_mem_erase ha'
  have haq : a ≠ q := by
    intro hh
    subst a
    exact hqNot ha
  rw [Finset.erase_insert_of_ne (Ne.symm hbq), hA, one_refund_pair_value v i (Ne.symm haq)]
  by_cases hiK : i = K
  · subst i
    exact (show v K q + v K a ≤ value v K (X K) by
      linarith [hmixed K a (Finset.mem_of_mem_erase ha)]).trans (hmono K)
  by_contra! hdebt
  have hdebt' : value v i (X (σ i)) < v i q + v i a := by
    simpa only [u, if_neg hiK] using hdebt
  by_cases hiE : i = σ.symm r
  · subst i
    have hprice : v (σ.symm r) e < value v (σ.symm r) ({q,a} : Finset Good) := by
      rw [one_refund_pair_value v (σ.symm r) (Ne.symm haq)]
      simpa [hm.state.bare, value] using hdebt'
    exact hNo (hm.complete_of_safe_two_new_bare_charge hn he hf hBr hBt htK.symm
      hpair hq hpq (Finset.mem_of_mem_erase ha) σ hσK hσB hpathσ hprice)
  exact hNo (finish σ hσK hσB hpathσ i hiB hiK hiE a ha hdebt')

#print axioms EightMaximum.complete_safe_two_of_q_holder_refund

end Pro4AllShared
