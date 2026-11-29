import Pro211HigherCap.CommonNoFundedTariffs

/-!
# Complete common-maximum no-funded higher-cap branch

This ports the corrected common-maxima no-funded route at hand-proof
commit 21ec19824fc1bc2f7b8c2d1597c4aaee30ecfc24. Every C-paid-three,
paid-four-without-paid-three, and no-paid-four case is discharged. The
old C-wide-poverty and two-outside-atom D-surplus restrictions are absent.
There is no unfinished endpoint parameter in this module or its new
common-no-funded dependencies. Source remains unchecked until replayed
with Lean 4.36.0 and the pinned Mathlib revision.
-/

namespace Pro211HigherCap
open EFXFourThird EFXThirdMethod.Foundation

theorem nf_paid_three_veto_route
    {v : Valuation} {x y z p q a t e : Good}
    (h : NoFundedData v x y z p q a) (W : Finset Good)
    (stock : ScalarStock (nfF x y z a) W ({t,e} : Finset Good))
    (te : t ≠ e) (wc : W.card = 3) (paid : v 2 y ≤ value v 2 W)
    (maximal : ∀ Q : Finset Good, Q ⊆ nfF x y z a → Q.card = 3 → value v 2 Q ≤ value v 2 W)
    (threshold : ∀ u ∈ ({t,e} : Finset Good), v 2 y + v 2 u ≤ value v 2 W)
    (aGuard : ∀ u ∈ ({t,e} : Finset Good), v 0 y + v 0 u ≤ v 0 x)
    (veto : value v 3 (nfK z a) < v 3 y + v 3 t) : HasCompleteEFX v := by
  by_cases under : value v 2 W < value v 2 (nfK z a)
  · exact nf_paid_three_below_K h W stock te wc paid maximal veto under
  · exact nf_paid_three_above_K h W stock te wc paid threshold aGuard veto (le_of_not_gt under)

theorem nf_paid_three_complete
    {v : Valuation} {x y z p q a t e : Good}
    (h : NoFundedData v x y z p q a) (W : Finset Good)
    (stock : ScalarStock (nfF x y z a) W ({t,e} : Finset Good))
    (te : t ≠ e) (wc : W.card = 3) (paid : v 2 y ≤ value v 2 W)
    (maximal : ∀ Q : Finset Good, Q ⊆ nfF x y z a → Q.card = 3 → value v 2 Q ≤ value v 2 W) :
    HasCompleteEFX v := by
  classical
  rcases nf_paid_three_A_entrance h W stock te wc paid with done | aGuard
  · exact done
  obtain ⟨m,n,eqPair,mn,cmax⟩ := nf_order_pair v 2 t e te
  have stockMN : ScalarStock (nfF x y z a) W ({m,n} : Finset Good) := by
    simpa only [eqPair] using stock
  have nO : n ∈ ({t,e} : Finset Good) := by rw [eqPair]; simp
  by_cases under : value v 2 W < v 2 y + v 2 m
  · exact nf_paid_three_first_fork h W stockMN mn wc paid (cmax n nO) under
  have threshold : ∀ u ∈ ({t,e} : Finset Good), v 2 y + v 2 u ≤ value v 2 W := by
    intro u hu
    exact (add_le_add_right (cmax u hu) (v 2 y)).trans (le_of_not_gt under)
  by_cases dGuard : ∀ u ∈ ({t,e} : Finset Good),
      v 3 y + v 3 u ≤ value v 3 (nfK z a)
  · exact nf_paid_three_no_D_veto h W stock te wc paid threshold aGuard dGuard
  · push Not at dGuard
    obtain ⟨u,hu,veto⟩ := dGuard
    rcases Finset.mem_insert.mp hu with he | he
    · subst u
      exact nf_paid_three_veto_route h W stock te wc paid maximal threshold aGuard veto
    · have ue : u = e := Finset.mem_singleton.mp he
      subst u
      have swapped : ScalarStock (nfF x y z a) W ({e,t} : Finset Good) := by
        simpa only [Finset.pair_comm e t] using stock
      have threshold' : ∀ u ∈ ({e,t} : Finset Good), v 2 y + v 2 u ≤ value v 2 W := by
        simpa only [Finset.pair_comm e t] using threshold
      have aGuard' : ∀ u ∈ ({e,t} : Finset Good), v 0 y + v 0 u ≤ v 0 x := by
        simpa only [Finset.pair_comm e t] using aGuard
      exact nf_paid_three_veto_route h W swapped te.symm wc paid maximal threshold' aGuard' veto

theorem no_funded_data_complete
    {v : Valuation} {x y z p q a : Good}
    (h : NoFundedData v x y z p q a) : HasCompleteEFX v := by
  classical
  let F := nfF x y z a
  by_cases paidThree : ∃ T : Finset Good, T ⊆ F ∧ T.card = 3 ∧ v 2 y ≤ value v 2 T
  · obtain ⟨T,ts,tc,tPaid⟩ := paidThree
    let candidates := F.powersetCard 3
    have tMem : T ∈ candidates := Finset.mem_powersetCard.mpr ⟨ts,tc⟩
    obtain ⟨W,hm,hmx⟩ := Finset.exists_max_image candidates (value v 2) ⟨T,tMem⟩
    have ws : W ⊆ F := (Finset.mem_powersetCard.mp hm).1
    have wc : W.card = 3 := (Finset.mem_powersetCard.mp hm).2
    have wPaid : v 2 y ≤ value v 2 W := tPaid.trans (hmx T tMem)
    have maximal : ∀ Q : Finset Good, Q ⊆ F → Q.card = 3 → value v 2 Q ≤ value v 2 W := by
      intro Q qs qc
      exact hmx Q (Finset.mem_powersetCard.mpr ⟨qs,qc⟩)
    have rest : (F \ W).card = 2 := by
      rw [Finset.card_sdiff_of_subset ws,h.f_card,wc]
    obtain ⟨t,e,te,he⟩ := Finset.card_eq_two.mp rest
    have stock : ScalarStock F W ({t,e} : Finset Good) := by
      simpa only [he] using nf_remainder_stock F W ws
    exact nf_paid_three_complete h W stock te wc wPaid maximal
  · apply nf_no_paid_triple_complete h
    intro T ts tc
    by_contra! paid
    exact paidThree ⟨T,ts,tc,paid⟩

/-- Exact discharged common_no_funded interface. The corrected theorem
covers a C-paid triple equal to all three outside labels, with both
omissions native. No C-wide-poverty or extra D-surplus premise is used. -/
theorem common_no_funded_complete
    {v : Valuation} {x y z p q a : Good}
    (h : HigherCapNative v x y z p q)
    (_noHall : NoShiftedHall v x y z)
    (ha : a ∈ higherOutside x y z p q)
    (aMaxC : ∀ s ∈ higherOutside x y z p q, v 2 s ≤ v 2 a)
    (aMaxD : ∀ s ∈ higherOutside x y z p q, v 3 s ≤ v 3 a)
    (weak : higherDelta v z p q < v 3 a)
    (small : higherGamma v y z < v 2 a)
    (unfunded : ∀ d ∈ (higherOutside x y z p q).erase a,
      higherDelta v z p q + v 3 d < v 3 a) : HasCompleteEFX v :=
  no_funded_data_complete ⟨h,ha,aMaxC,aMaxD,weak,small,unfunded⟩

end Pro211HigherCap
