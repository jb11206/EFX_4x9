import Pro4AllShared.EightGraphSafeTwoNewBare
import Pro4AllShared.EightMovesSafeCircuits

/-! Original physical labels for the new bare-row actual refund charge.
The strict whole path gives either a previously deficient bare recipient
or a strict rotated old-pair receipt at the fourth row. -/
namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

private theorem remaining_fourth (a b c : Agent) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ d, a ≠ d ∧ b ≠ d ∧ c ≠ d := by
  classical
  let S : Finset Agent := {a,b,c}
  let T := (Finset.univ : Finset Agent) \ S
  have hcS : S.card = 3 := by simp [S, Finset.card_insert_of_notMem, hab, hac, hbc]
  have hcT : T.card = 1 := by
    unfold T
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), hcS]
    decide
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hcT
  have hT : d ∈ T := by rw [hd]; exact Finset.mem_singleton_self d
  have hnS := (Finset.mem_sdiff.mp hT).2
  refine ⟨d, ?_, ?_, ?_⟩
  · intro hh; exact hnS (by simp [S, ← hh])
  · intro hh; exact hnS (by simp [S, ← hh])
  · intro hh; exact hnS (by simp [S, ← hh])

theorem EightMaximum.complete_of_safe_two_new_bare_charge
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B K : Agent} {x p q a : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e)
    (hf : IsLocalFloor v e f) (hm : EightMaximum v e f X r t x)
    (hBr : B ≠ r) (hBt : B ≠ t) (hKt : K ≠ t)
    (hpair : MarkDebt v X x B K p)
    (hq : q ∈ X B) (hpq : p ≠ q) (ha : a ∈ X t)
    (σ : Equiv.Perm Agent) (hσK : σ K = t) (hσB : σ B = B)
    (hpath : ∀ i, i ≠ K → σ i ≠ i → StrictWholeEnvy v X i (σ i))
    (hcharge : v (σ.symm r) e < value v (σ.symm r) ({q,a} : Finset Good)) :
    HasCompleteEFX v := by
  classical
  let E := σ.symm r
  have hσE : σ E = r := σ.apply_symm_apply r
  have hBE : B ≠ E := by
    intro hh
    have hh' := congrArg σ hh
    rw [hσB, hσE] at hh'
    exact hBr hh'
  have hBK : B ≠ K := hpair.1.symm
  have hEK : E ≠ K := by
    intro hh
    have hh' := congrArg σ hh
    rw [hσE, hσK] at hh'
    exact hm.state.triple_ne hh'.symm
  obtain ⟨W,hBW,hEW,hKW⟩ := remaining_fourth B E K hBE hBK hEK
  let Q := X (σ W)
  let Z := fourRoleAllocation B E K ({e} : Finset Good) {q,a} {p,x} Q
  have hZB : Z B = {e} := by simp [Z, fourRoleAllocation]
  have hZE : Z E = {q,a} := by simp [Z, fourRoleAllocation, hBE.symm]
  have hZK : Z K = {p,x} := by simp [Z, fourRoleAllocation, hBK.symm, hEK.symm]
  have hZW : Z W = Q := by
    simp [Z, fourRoleAllocation, hBW.symm, hEW.symm, hKW.symm]
  have hQe : σ W ≠ r := by
    intro hh
    exact hEW ((σ.injective (hσE.trans hh.symm)))
  have hQT : σ W ≠ t := by
    intro hh
    exact hKW ((σ.injective (hσK.trans hh.symm)))
  have hQB : σ W ≠ B := by
    intro hh
    exact hBW ((σ.injective (hσB.trans hh.symm)))
  have heOwned : e ∈ X r := by simp [hm.state.bare]
  have hp := hpair.2.1
  have hx (i : Agent) : x ∉ X i := hm.state.inventory.free x (Finset.mem_singleton_self x) i
  have hqe : q ≠ e := by
    intro h
    exact hBr (hm.state.inventory.owner_unique hq (h.symm ▸ heOwned))
  have hae : a ≠ e := by
    intro h
    exact hm.state.triple_ne (hm.state.inventory.owner_unique ha (h.symm ▸ heOwned))
  have hpe : p ≠ e := by
    intro h
    exact hBr (hm.state.inventory.owner_unique hp (h.symm ▸ heOwned))
  have hxe : x ≠ e := by
    intro h
    exact hx r (h.symm ▸ heOwned)
  have hqa : q ≠ a := by
    intro h
    exact hBt (hm.state.inventory.owner_unique hq (h.symm ▸ ha))
  have hpa : p ≠ a := by
    intro h
    exact hBt (hm.state.inventory.owner_unique hp (h.symm ▸ ha))
  have hpx : p ≠ x := by
    intro h
    exact hx B (h ▸ hp)
  have hqx : q ≠ x := by
    intro h
    exact hx B (h ▸ hq)
  have hax : a ≠ x := by
    intro h
    exact hx t (h ▸ ha)
  have heQ : e ∉ Q := fun h => hQe (hm.state.inventory.owner_unique h heOwned)
  have hpQ : p ∉ Q := fun h => hQB (hm.state.inventory.owner_unique h hp)
  have hqQ : q ∉ Q := fun h => hQB (hm.state.inventory.owner_unique h hq)
  have haQ : a ∉ Q := fun h => hQT (hm.state.inventory.owner_unique h ha)
  have hxQ : x ∉ Q := hx (σ W)
  have hdis : ∀ i j, i ≠ j → Disjoint (Z i) (Z j) := by
    apply fourRoleAllocation_disjoint hBE hBK hBW hEK hEW hKW
    · simp [Ne.symm hqe, Ne.symm hae]
    · simp [Ne.symm hpe, Ne.symm hxe]
    · simpa using heQ
    · simp [Finset.disjoint_left, hpq.symm, hqx, hpa.symm, hax]
    · simp [hqQ, haQ]
    · simp [hpQ, hxQ]
  have cover := four_rows_cover B E K W hBE hBK hBW hEK hEW hKW
  have hsz : ∀ i, i ≠ B → (Z i).card = 2 := by
    intro i hi
    rcases cover i with hh | hh | hh | hh
    · exact False.elim (hi hh)
    · subst i; simp [hZE, hqa]
    · subst i; simp [hZK, hpx]
    · subst i
      rw [hZW]
      simpa [Q, hQT] using hm.state.sizes (σ W) hQe
  have gB : value v B (Z B) = v B e := by simp [hZB, value]
  have gE : v E e < value v E (Z E) := by
    rw [hZE]
    exact hcharge
  have gK : value v K (X K) < value v K (Z K) := by
    rw [hZK]
    simpa [value, hpx, hpx.symm, add_comm] using hpair.2.2
  have gW : value v W (X W) ≤ value v W (Z W) := by
    rw [hZW]
    by_cases hs : σ W = W
    · simp [Q, hs]
    · exact (hpath W hKW.symm hs).le
  have hfloor : ∀ i, f i ≤ value v i (Z i) := by
    intro i
    rcases cover i with hh | hh | hh | hh
    · subst i; rw [gB]; exact localFloor_below_common he hf B
    · subst i; exact (localFloor_below_common he hf E).trans gE.le
    · subst i; exact (hm.state.floor K).trans gK.le
    · subst i; exact (hm.state.floor W).trans gW
  have h7 := seven_of_disjoint_pair_floors hn hf hdis hZB hsz hfloor
  have hmCl : ∀ i, min (value v i (X i)) (v i e) ≤
      min (value v i (Z i)) (v i e) := by
    intro i
    rcases cover i with hh | hh | hh | hh
    · subst i; rw [gB, min_self]; exact min_le_right _ _
    · subst i; rw [min_eq_right gE.le]; exact min_le_right _ _
    · subst i; exact min_le_min gK.le le_rfl
    · subst i; exact min_le_min gW le_rfl
  by_cases hgain : ∃ i, min (value v i (X i)) (v i e) <
      min (value v i (Z i)) (v i e)
  · exact hm.complete_of_clipped_seven hn he hf h7 hmCl hgain
  have hEr : E = r := by
    by_contra hh
    have ht : value v E (X E) < v E e := by
      simpa [StrictWholeEnvy, hσE, hm.state.bare, value] using
        hpath E hEK (by rw [hσE]; exact Ne.symm hh)
    apply hgain
    exact ⟨E, by rw [min_eq_left ht.le, min_eq_right gE.le]; exact ht⟩
  have hWt : W = t := by
    have htE : t ≠ E := by rw [hEr]; exact hm.state.triple_ne
    rcases cover t with hh | hh | hh | hh
    · exact False.elim (hBt hh.symm)
    · exact False.elim (htE hh)
    · exact False.elim (hKt hh.symm)
    · exact hh.symm
  have gW' : value v W (X W) < value v W (Z W) := by
    have hmoved : σ W ≠ W := by
      intro hh
      apply hKW
      apply σ.injective
      rw [hσK, hh, hWt]
    rw [hZW]
    exact hpath W hKW.symm hmoved
  have not_gain (i : Agent) (hpay : value v i (X i) < value v i (Z i)) :
      v i e ≤ value v i (Z i) := by
    by_contra! hbelow
    exact hgain ⟨i, (min_le_left _ _).trans_lt
      (by simpa only [min_eq_left hbelow.le] using hpay)⟩
  apply all_e_seven_complete hn he h7
  intro i
  rcases cover i with hh | hh | hh | hh
  · subst i; exact gB.ge
  · subst i; exact gE.le
  · subst i; exact not_gain K gK
  · subst i; exact not_gain W gW'

#print axioms EightMaximum.complete_of_safe_two_new_bare_charge

end Pro4AllShared
