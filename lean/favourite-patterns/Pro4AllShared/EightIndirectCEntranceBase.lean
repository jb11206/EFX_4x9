import Pro4AllShared.EightIndirectCStartPrices

set_option maxHeartbeats 0
set_option maxRecDepth 4096

namespace Pro4AllShared.IndirectC
open EFXFourThird EFXThirdMethod.Foundation

/-- Spending a literal paid pair at the old deficient D is legitimate even
when D remains below e. Seven augmentation preserves strict clipped gain. -/
theorem deficient_pair_cap
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (hm : EightMaximum v 0 f old 2 0 8)
    (hd : v 3 6 + v 3 7 < v 3 0) (hNo : ¬ HasCompleteEFX v)
    {B C S : Finset Good}
    (hdis : ∀ i j, i ≠ j →
      Disjoint ((![{0},B,C,S] : Agent → Finset Good) i)
        ((![{0},B,C,S] : Agent → Finset Good) j))
    (hB : B.card = 2) (hC : C.card = 2) (hS : S.card = 2)
    (hBp : v 1 0 ≤ value v 1 B) (hCp : v 2 0 ≤ value v 2 C) :
    value v 3 S ≤ v 3 6 + v 3 7 := by
  classical
  by_contra! hfee
  let Y : Agent → Finset Good := ![{0},B,C,S]
  have hfloor : ∀ i, f i ≤ value v i (Y i) := by
    intro i
    fin_cases i
    · simpa [Y, value] using hf.le_favorite he 0
    · exact (hf.le_favorite he 1).trans (by simpa [Y] using hBp)
    · exact (hf.le_favorite he 2).trans (by simpa [Y] using hCp)
    · have h := hm.state.floor 3
      norm_num [old, value] at h
      simpa [Y] using h.trans hfee.le
  have h7 := seven_of_disjoint_pair_floors hn hf hdis (s := 0) (by rfl)
    (by intro i hi; fin_cases i <;> simp_all [Y, hB, hC, hS]) hfloor
  apply hNo
  apply EightMaximum.complete_of_deficient_seven hn he hf hm h7 (d := 3)
  · simpa [old, value] using hd
  · intro i hi
    fin_cases i
    · simp [Y, value]
    · simpa [Y] using hBp
    · simpa [Y] using hCp
    · exact False.elim (hi rfl)
  · simpa [old, Y, value] using hfee

/-- A real paid triple at D strictly improves its clipped receipt. The
other three rows may relinquish surplus while remaining e-funded. -/
theorem deficient_triple_cap
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (hm : EightMaximum v 0 f old 2 0 8)
    (hd : v 3 6 + v 3 7 < v 3 0)
    {B C S : Finset Good}
    (hdis : ∀ i j, i ≠ j →
      Disjoint ((![{0},B,C,S] : Agent → Finset Good) i)
        ((![{0},B,C,S] : Agent → Finset Good) j))
    (hB : B.card = 2) (hC : C.card = 2) (hS : S.card = 3)
    (hBp : v 1 0 ≤ value v 1 B) (hCp : v 2 0 ≤ value v 2 C)
    (hheads : ∀ i, i ≠ 3 → HeadBound v i S
      (value v i ((![{0},B,C,S] : Agent → Finset Good) i))) :
    value v 3 S ≤ v 3 6 + v 3 7 := by
  classical
  by_contra! hfee
  let Y : Agent → Finset Good := ![{0},B,C,S]
  have hfloor : ∀ i, f i ≤ value v i (Y i) := by
    intro i
    fin_cases i
    · simpa [Y, value] using hf.le_favorite he 0
    · exact (hf.le_favorite he 1).trans (by simpa [Y] using hBp)
    · exact (hf.le_favorite he 2).trans (by simpa [Y] using hCp)
    · have h := hm.state.floor 3
      norm_num [old, value] at h
      simpa [Y] using h.trans hfee.le
  obtain ⟨x, hx⟩ := eight_of_disjoint_triple_heads hn hf hdis
    (r := 0) (t := 3) (by rfl) (by decide)
    (by intro i hi; fin_cases i <;> simp_all [Y, hB, hC, hS]) hfloor hheads
  apply hm.no_deficient_receipt_gain hx (d := 3)
  · simpa [old, value] using hd
  · intro i hi
    fin_cases i
    · simp [Y, value]
    · simpa [Y] using hBp
    · simpa [Y] using hCp
    · exact False.elim (hi rfl)
  · simpa [old, Y, value] using hfee

end Pro4AllShared.IndirectC
