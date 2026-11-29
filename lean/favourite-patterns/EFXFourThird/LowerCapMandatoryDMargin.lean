import EFXFourThird.LowerCapMandatorySharedPaid

/-! The exact D margin test of the strong-B three-mandatory proof:
if the largest remaining R coupon could pay G from z, it is legal,
and either C's old G-floor or D's true G-floor forces a prior exit. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem pure_equal_card_exchange_bound
    {v : Valuation} (i : Agent) (G H : Finset Good) (eqcard : G.card = H.card)
    (p : ℝ)
    (high : ∀ a ∈ G \ H, p ≤ v i a)
    (low : ∀ a ∈ H \ G, v i a ≤ p) : value v i H ≤ value v i G := by
  have hc : (H \ G).card = (G \ H).card := by
    have ch : (H \ G).card + (H ∩ G).card = H.card := Finset.card_sdiff_add_card_inter _ _
    have cg : (G \ H).card + (G ∩ H).card = G.card := Finset.card_sdiff_add_card_inter _ _
    rw [Finset.inter_comm G H] at cg
    omega
  have le₁ : (∑ a ∈ H \ G, v i a) ≤ ∑ _a ∈ H \ G, p := Finset.sum_le_sum low
  have le₂ : (∑ _a ∈ G \ H, p) ≤ ∑ a ∈ G \ H, v i a := Finset.sum_le_sum high
  have sumc : (∑ _a ∈ H \ G, p) = ∑ _a ∈ G \ H, p := by simp [hc]
  have he := le₁.trans (sumc.le.trans le₂)
  unfold value
  rw [← Finset.sum_inter_add_sum_sdiff H G,← Finset.sum_inter_add_sum_sdiff G H]
  rw [Finset.inter_comm H G]
  exact add_le_add le_rfl he

set_option maxHeartbeats 2000000 in
theorem lower_cap_mandatory_G_D_strict_margin_or_EFX
    {v : Valuation} {x y z q m n : Good} (ctx : OrientedThreeAnchors v x y z)
    (qL : q ∈ threeTails x y z)
    (qMax : ∀ a ∈ threeTails x y z, v 3 a ≤ v 3 q)
    (hm : m ∈ (threeTails x y z).erase q)
    (hn : n ∈ ((threeTails x y z).erase q).erase m)
    (mMax : ∀ a ∈ (threeTails x y z).erase q, v 3 a ≤ v 3 m)
    (nMax : ∀ a ∈ ((threeTails x y z).erase q).erase m, v 3 a ≤ v 3 n)
    (b3 : ∀ H : Finset Good, H ⊆ threeTails x y z → H.card = 3 → value v 1 H ≤ v 1 y)
    (noHall : ∀ a p, ¬ ShiftedHallPaid v x y z a p)
    (enter : v 2 y ≤ value v 2 ({q,m,n} : Finset Good) ∨
      v 3 z < value v 3 ({q,m,n} : Finset Good)) :
    HasCompleteEFX v ∨
    ∀ a ∈ threeTails x y z \ ({q,m,n} : Finset Good),
      v 3 z + v 3 a < value v 3 ({q,m,n} : Finset Good) := by
  let L := threeTails x y z
  let G : Finset Good := {q,m,n}
  let R := L \ G
  have mL := Finset.mem_of_mem_erase hm
  have nL := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hn)
  have qm := (Finset.mem_erase.mp hm).1.symm
  have qn := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hn)).1.symm
  have mn := (Finset.mem_erase.mp hn).1.symm
  have gc : G.card = 3 := by simp [G,Finset.card_insert_of_notMem,qm,qn,mn]
  have gL : G ⊆ L :=
    Finset.insert_subset qL (Finset.insert_subset mL (Finset.singleton_subset_iff.mpr nL))
  have rc : R.card = 3 := by
    rw [Finset.card_sdiff_of_subset gL,threeTails_card x y z ctx.xy ctx.xz ctx.yz,gc]
  obtain ⟨d,hd,dMax⟩ := Finset.exists_max_image R (v 3) (Finset.card_pos.mp
    (by rw [rc]; decide : 0 < R.card))
  have dL := (Finset.mem_sdiff.mp hd).1
  have dn := (Finset.mem_sdiff.mp hd).2
  by_cases hstrict : v 3 z + v 3 d < value v 3 G
  · right
    intro a ha
    exact (add_le_add le_rfl (dMax a ha)).trans_lt hstrict
  have dLegal : LowerCapLegalPad v x y z d := by
    refine ⟨dL,?_,?_⟩
    · intro H hL hC
      refine (pure_equal_card_exchange_bound 3 G H (gc.trans hC.symm) (v 3 n) ?_ ?_).trans
        (le_of_not_gt hstrict)
      · intro a ha
        have ag := (Finset.mem_sdiff.mp ha).1
        simp only [G,Finset.mem_insert,Finset.mem_singleton] at ag
        rcases ag with he | he | he
        · rw [he]; exact qMax n nL
        · rw [he]; exact mMax n (Finset.mem_of_mem_erase hn)
        · rw [he]
      · intro a ha
        have aL := Finset.mem_of_mem_erase (hL (Finset.mem_sdiff.mp ha).1)
        have an := (Finset.mem_sdiff.mp ha).2
        have aq : a ≠ q := fun he => an (Finset.mem_insert.mpr (Or.inl he))
        have am : a ≠ m := fun he => an (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl he))))
        exact nMax a (Finset.mem_erase.mpr ⟨am,Finset.mem_erase.mpr ⟨aq,aL⟩⟩)
    · have non : (R.erase d).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem hd,rc]; decide)
      obtain ⟨a,ha⟩ := non
      have haR := Finset.mem_of_mem_erase ha
      exact ⟨a,Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ha).1,(Finset.mem_sdiff.mp haR).1⟩,dMax a haR⟩
  rcases enter with ce | de
  · exact (dn (lower_cap_legal_pad_mandatory_at_C ctx dLegal b3 noHall G gL (by rw [gc]; decide) ce)).elim
  rcases lower_cap_legal_five_reduction ctx dLegal b3 noHall with he | he
  · exact Or.inl he
  have ss : G ⊆ L.erase d := by
    intro a ha
    exact Finset.mem_erase.mpr ⟨fun e => dn (e ▸ ha),gL ha⟩
  have lowD : value v 3 (L.erase d) < v 3 z := he.2.2.2.2.2
  exact (not_lt_of_ge ((de.le).trans (value_subset_monotone ctx.nonnegative 3 ss)) lowD).elim

end EFXFourThird
