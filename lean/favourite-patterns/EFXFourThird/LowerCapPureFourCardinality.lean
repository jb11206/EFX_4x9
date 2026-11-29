import EFXFourThird.LowerCapPureFourDFinish

/-! Complete pure-four-or-later original exit, with the finite minimum
used only to choose a true first paid cardinality. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem lower_cap_pure_all_bare
    {v : Valuation} {x y z : Good} (ctx : OrientedThreeAnchors v x y z)
    (cap : ∀ i (T : Finset Good), T ⊆ threeTails x y z →
      value v i T ≤ v i (lowerNativeTariffs x y z i)) :
    HasCompleteEFX v := by
  let L := threeTails x y z
  let X : Agent → Finset Good := ![{x},L,{y},{z}]
  have bank : Complete X := by
    have hc : L.card + (∅ : Finset Good).card + (∅ : Finset Good).card = 6 := by
      simp [L,threeTails_card x y z ctx.xy ctx.xz ctx.yz]
    exact complete_three_anchor_layout ctx.xy ctx.xz ctx.yz L ∅ ∅
      Finset.Subset.rfl (by simp) (by simp) (by simp) (by simp) (by simp) hc
  refine ⟨X,bank,?_⟩
  intro i j g hg
  have bare (f : Good) (hf : g ∈ ({f} : Finset Good)) :
      value v i (({f} : Finset Good).erase g) ≤ value v i (X i) := by
    have he := Finset.mem_singleton.mp hf
    subst g
    simpa [value] using value_nonnegative v ctx.nonnegative i (X i)
  fin_cases j
  · exact bare x hg
  · change g ∈ L at hg
    fin_cases i
    · simpa [X,value,lowerNativeTariffs] using cap 0 (L.erase g) (Finset.erase_subset _ _)
    · exact value_erase_le v ctx.nonnegative 1 L g hg
    · simpa [X,value,lowerNativeTariffs] using cap 2 (L.erase g) (Finset.erase_subset _ _)
    · simpa [X,value,lowerNativeTariffs] using cap 3 (L.erase g) (Finset.erase_subset _ _)
  · exact bare y hg
  · exact bare z hg

set_option maxHeartbeats 3600000 in
theorem lower_cap_pure_four_cardinality_complete
    {v : Valuation} {x y z : Good} (ctx : OrientedThreeAnchors v x y z)
    {G R : Finset Good} (gs : MandatoryGStocks x y z G R)
    (top : ∀ r ∈ R, ∀ g ∈ G, v 3 r ≤ v 3 g)
    (dCap : NativePurePairCap v 3 z (threeTails x y z))
    (gLow : value v 3 G ≤ v 3 z)
    (belowThree : ∀ i (T : Finset Good), T ⊆ threeTails x y z → T.card = 3 →
      value v i T ≤ v i (lowerNativeTariffs x y z i)) :
    HasCompleteEFX v := by
  let L := threeTails x y z
  let Paid (k : ℕ) : Prop := ∃ (i : Agent) (T : Finset Good), T ⊆ L ∧ T.card = k ∧
    v i (lowerNativeTariffs x y z i) < value v i T
  classical
  by_cases full : ∃ k, Paid k
  swap
  · apply lower_cap_pure_all_bare ctx
    intro i T ts
    by_contra! hp
    exact full ⟨T.card,i,T,ts,rfl,hp⟩
  let k := Nat.find full
  have kPay : Paid k := Nat.find_spec full
  have ltCap (i : Agent) (T : Finset Good) (ts : T ⊆ L) (tc : T.card < k) :
      value v i T ≤ v i (lowerNativeTariffs x y z i) := by
    by_contra! cc
    have hi : Paid T.card := ⟨i,T,ts,rfl,cc⟩
    have hj : k ≤ T.card := Nat.find_min' full hi
    omega
  have Lc : L.card = 6 := threeTails_card x y z ctx.xy ctx.xz ctx.yz
  have k4 : 4 ≤ k := by
    by_contra nk
    obtain ⟨i,T,ts,tc,paid⟩ := kPay
    have t3 : T.card ≤ 3 := by omega
    obtain ⟨U,tu,us,uc⟩ := Finset.exists_subsuperset_card_eq ts t3 (by omega : 3 ≤ L.card)
    exact (not_lt_of_ge ((value_subset_monotone ctx.nonnegative i tu).trans (belowThree i U us uc)) paid)
  by_cases nond : ∃ i, i ≠ (3 : Agent) ∧ ∃ U : Finset Good, U ⊆ L ∧ U.card = k ∧
    v i (lowerNativeTariffs x y z i) < value v i U
  · obtain ⟨i,ni,U,us,uc,paid⟩ := nond
    refine lower_cap_pure_four_non_D_winner ctx U us (by omega) i ni paid.le ?_
    intro j nj g hg
    exact ltCap j _ ((Finset.erase_subset _ _).trans us)
      (by rw [Finset.card_erase_of_mem hg,uc]; omega)
  obtain ⟨i,T,ts,tc,paid⟩ := kPay
  have id : i = 3 := by
    by_contra ni
    exact nond ⟨i,ni,T,ts,tc,paid⟩
  subst i
  obtain ⟨U,Z,cut⟩ := pure_four_D_actual_sorted_cut ctx gs top dCap gLow k k4 T ts tc paid
  refine lower_cap_pure_four_only_D_finish ctx k4 cut ?_
  intro i ni W ws wc
  by_cases sm : W.card < k
  · exact ltCap i W ws sm
  have same : W.card = k := by omega
  by_contra! hh
  exact nond ⟨i,ni,W,ws,same,hh⟩

end EFXFourThird
