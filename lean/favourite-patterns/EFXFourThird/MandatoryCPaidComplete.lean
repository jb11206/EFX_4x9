import EFXFourThird.MandatoryChargedAnchors

/-! Exact C-paid-G strong-B conclusion from the mandatory-label note.
Every guard is on the true physical packets: either a charged
y/z pair is spent, or B's scalar/strict-gap anchored exit applies. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem mandatory_paid_C_after_strict_D_margin
    {v : Valuation} {x y z : Good} (ctx : OrientedThreeAnchors v x y z)
    {G R : Finset Good} (gs : MandatoryGStocks x y z G R)
    (gCaps : ∀ i (h : Good), h ∈ G → value v i (G.erase h) ≤ v i z)
    (rBelow : ∀ (i : Agent) (W : Finset Good), W ⊆ R → value v i W ≤ v i z)
    (cPaid : v 2 y ≤ value v 2 G)
    (strict : ∀ t ∈ R, v 3 z + v 3 t < value v 3 G) :
    HasCompleteEFX v := by
  have dMargin : ∀ t ∈ R, v 3 z + v 3 t ≤ value v 3 G := fun t ht => (strict t ht).le
  by_cases yCharge : ∃ t ∈ R, v 0 x < v 0 y + v 0 t ∨ v 1 x < v 1 y + v 1 t
  · obtain ⟨t,ht,pay⟩ := yCharge
    exact mandatory_paid_G_charged_y ctx gs gCaps ht cPaid pay
  by_cases zCharge : ∃ t ∈ R, v 0 x < v 0 z + v 0 t ∨ v 1 x < v 1 z + v 1 t
  · obtain ⟨t,ht,pay⟩ := zCharge
    have df := (le_add_of_nonneg_right (ctx.nonnegative 3 t)).trans (dMargin t ht)
    exact mandatory_paid_G_charged_z ctx gs gCaps ht df pay
  have aY (t : Good) (ht : t ∈ R) : v 0 y + v 0 t ≤ v 0 x := by
    by_contra! p
    exact yCharge ⟨t,ht,Or.inl p⟩
  have aZ (t : Good) (ht : t ∈ R) : v 0 z + v 0 t ≤ v 0 x := by
    by_contra! p
    exact zCharge ⟨t,ht,Or.inl p⟩
  by_cases fb : ∃ T : Finset Good, T ⊆ R ∧ T.card = 2 ∧ v 1 y ≤ v 1 z + value v 1 T
  · exact mandatory_B_fee_scalar_exit ctx gs gCaps rBelow aY aZ dMargin fb
  have gapB (T : Finset Good) (tR : T ⊆ R) (tc : T.card = 2) : v 1 z + value v 1 T < v 1 y := by
    by_contra! p
    exact fb ⟨T,tR,tc,p⟩
  by_cases fc : ∃ T : Finset Good, T ⊆ R ∧ T.card = 2 ∧ v 2 y ≤ v 2 z + value v 2 T
  · exact mandatory_C_fee_at_strict_B_gap ctx gs gCaps rBelow aY aZ dMargin gapB fc
  have gapC (T : Finset Good) (tR : T ⊆ R) (tc : T.card = 2) : v 2 z + value v 2 T < v 2 y := by
    by_contra! p
    exact fc ⟨T,tR,tc,p⟩
  exact mandatory_C_paid_at_two_strict_gaps ctx gs gCaps rBelow aZ gapB gapC cPaid

theorem lower_cap_mandatory_C_paid_G
    {v : Valuation} {x y z q m n : Good} (ctx : OrientedThreeAnchors v x y z)
    (qL : q ∈ threeTails x y z)
    (qMax : ∀ a ∈ threeTails x y z, v 3 a ≤ v 3 q)
    (hm : m ∈ (threeTails x y z).erase q)
    (hn : n ∈ ((threeTails x y z).erase q).erase m)
    (mMax : ∀ a ∈ (threeTails x y z).erase q, v 3 a ≤ v 3 m)
    (nMax : ∀ a ∈ ((threeTails x y z).erase q).erase m, v 3 a ≤ v 3 n)
    (b3 : ∀ H : Finset Good, H ⊆ threeTails x y z → H.card = 3 → value v 1 H ≤ v 1 y)
    (noHall : ∀ a p, ¬ ShiftedHallPaid v x y z a p)
    (below : ∀ (i : Agent) (H : Finset Good), H ⊆ threeTails x y z →
      (q ∉ H ∨ m ∉ H ∨ n ∉ H) → value v i H < v i z)
    (cPaid : v 2 y ≤ value v 2 ({q,m,n} : Finset Good)) :
    HasCompleteEFX v := by
  rcases lower_cap_mandatory_G_D_strict_margin_or_EFX ctx qL qMax hm hn mMax nMax b3 noHall
      (Or.inl cPaid) with h | margin
  · exact h
  have gs := mandatory_G_stocks ctx qL hm hn
  exact mandatory_paid_C_after_strict_D_margin ctx gs
    (mandatory_G_physical_head_caps gs.gSub below)
    (fun i W ws => (mandatory_R_whole_below_z below i W ws).le) cPaid margin

end EFXFourThird
