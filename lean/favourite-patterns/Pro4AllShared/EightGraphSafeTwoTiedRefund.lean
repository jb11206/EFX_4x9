import Pro4AllShared.EightMovesPairs

/-!
# An exactly tied zero-path refund is sufficient

For the two-source safe circuit, a refund matching the original loose
label at its current pair owner can replace that loose label without
changing any of the four objectives. If any rival then actually owes the
new T-mark-plus-free physical pair, this produces the exact entrance
for the independently stated unsafe case.

This is a scoped step, not the entire two-source circuit. In particular
it does not claim that refunds strictly dearer at their owner can swap
at no loss.
-/

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

theorem EightMaximum.of_same_receipts_and_sizes
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X Y : Agent → Finset Good} {r t s u : Agent} {x y : Good}
    (hm : EightMaximum v e f X r t x)
    (hY : LocalEight v e f Y s u y)
    (hv : ∀ i, value v i (Y i) = value v i (X i))
    (hc : ∀ i, (Y i).card = (X i).card) :
    EightMaximum v e f Y s u y := by
  have hF : fundedCount v e Y = fundedCount v e X := by
    unfold fundedCount fundedRows
    simp only [hv]
  have hC : clippedTotal v e Y = clippedTotal v e X := by
    unfold clippedTotal
    simp only [hv]
  have hW : deficientWidth v e Y = deficientWidth v e X := by
    unfold deficientWidth
    simp only [hv, hc]
  have hR : totalReceipt v Y = totalReceipt v X := by
    unfold totalReceipt
    simp only [hv]
  refine ⟨hY, ?_, ?_, ?_, ?_⟩
  · intro Z a b z hZ
    rw [hF]
    exact hm.funded Z a b z hZ
  · intro Z a b z hZ hzF
    rw [hC]
    exact hm.clipped Z a b z hZ (hzF.trans hF)
  · intro Z a b z hZ hzF hzC
    rw [hW]
    exact hm.width Z a b z hZ (hzF.trans hF) (hzC.trans hC)
  · intro Z a b z hZ hzF hzC hzW
    rw [hR]
    exact hm.raw Z a b z hZ (hzF.trans hF) (hzC.trans hC) (hzW.trans hW)

theorem EightMaximum.swap_tied_pair_refund
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B : Agent} {x q : Good}
    (hn : Nonnegative v)
    (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x)
    (hT : SeedSource v X t)
    (hBr : B ≠ r) (hBt : B ≠ t)
    (hq : q ∈ X B) (hprice : v B x = v B q) :
    ∃ Y, EightMaximum v e f Y r t q ∧ SeedSource v Y t ∧
      (∀ i, value v i (Y i) = value v i (X i)) ∧ Y t = X t := by
  classical
  let Y := swapFree X B q x
  have hx : x ∉ (X B).erase q := by
    intro hh
    exact hm.state.inventory.free x (Finset.mem_singleton_self x) B
      (Finset.mem_of_mem_erase hh)
  have hYt : Y t = X t := by simp [Y, swapFree, Ne.symm hBt]
  have hv : ∀ i, value v i (Y i) = value v i (X i) := by
    intro i
    by_cases hi : i = B
    · subst i
      simp only [Y, swapFree, ite_true]
      rw [value_insert v B x ((X B).erase q) hx, hprice]
      have hvErase := value_erase v B q (X B) hq
      linarith
    · simp [Y, swapFree, hi]
  have hsz : ∀ i, (Y i).card = (X i).card := by
    intro i
    by_cases hi : i = B
    · subst i
      simp only [Y, swapFree, ite_true]
      rw [Finset.card_insert_of_notMem hx, Finset.card_erase_of_mem hq]
      have hh := hm.state.sizes B hBr
      simp only [if_neg hBt] at hh
      omega
    · simp [Y, swapFree, hi]
  have frame : EightFrame e Y r t q := (EightFrame.ofLocal hm.state).swapFree hBr hq
  have hY : LocalEight v e f Y r t q :=
    frame.toLocalKeepsTriple hn hf hm.state hYt (fun i => le_of_eq (hv i).symm)
  have hmY := hm.of_same_receipts_and_sizes hY hv hsz
  have hTY : SeedSource v Y t := by
    intro i hi
    apply hT i
    unfold StrictWholeEnvy at *
    rwa [hYt, hv i] at hi
  exact ⟨Y, hmY, hTY, hv, hYt⟩

#print axioms EightMaximum.of_same_receipts_and_sizes
#print axioms EightMaximum.swap_tied_pair_refund

end Pro4AllShared
