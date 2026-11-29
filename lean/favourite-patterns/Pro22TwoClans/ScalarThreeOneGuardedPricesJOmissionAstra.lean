import Pro22TwoClans.ScalarThreeOneGuardedPricesTHeadAstra

/- Exact literal-deletion replay of the pinned guarded crossed scalar
market; declarations partitioned into modules only to bound local peak
elaboration memory. -/
set_option maxHeartbeats 8000000
set_option maxRecDepth 4000

namespace Pro22TwoClans
open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo

private theorem astraTableRows (i : Agent) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide

private theorem astraTableLows (a : Fin 5) :
    a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by fin_cases a <;> decide

section

variable {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
  {lower : Agent → ℝ} {X : Agent → Finset Good}
variable (h : GuardedCrossPrices w B base low lower X)

include h

theorem GuardedCrossPrices.J_failed_omission_T_cutoff (r : Fin 5)
    (hr : r ∈ ({0,1,2} : Finset (Fin 5)))
    (hfail : price w base low 3 1 {4} < crossedQuadHead w low X 3 r) :
    w 1 (low r) < w 1 (low 3) := by
  by_contra! hbad
  let e : Agent → Agent := ![3,1,2,0]
  let K : Agent → Finset (Fin 5) := ![∅,{r},∅,insert 3 (({0,1,2} : Finset (Fin 5)).erase r)]
  have hd : ∀ i j, i ≠ j → Disjoint (K i) (K j) := by
    fin_cases r <;> simp_all [K] <;> decide
  have hc : (∑ i : Agent, (K i).card) ≤ 4 := by
    fin_cases r <;> simp_all [K,Fin.sum_univ_four]
  apply h.old.no_layout e (by decide) K hd hc
  · apply layout_efx h.old.inventory w h.old.nonnegative h.old.premium e K
    intro i j hij a ha
    have nb0 := h.old.nonnegative i (base 0)
    have nb1 := h.old.nonnegative i (base 1)
    have nb2 := h.old.nonnegative i (base 2)
    have nb3 := h.old.nonnegative i (base 3)
    have nl0 := h.old.nonnegative i (low 0)
    have nl1 := h.old.nonnegative i (low 1)
    have nl2 := h.old.nonnegative i (low 2)
    have nl3 := h.old.nonnegative i (low 3)
    have nl4 := h.old.nonnegative i (low 4)
    have oldC := h.old.source_budget i 0 (Or.inl rfl)
    have oldD := h.old.source_budget i 1 (Or.inr rfl)
    have gainS := h.S_gain
    have gainT := h.T_gain
    have floorTG := h.T_buys_G
    have rawDI := h.D_whole_I
    have hardJ := h.hardD
    have freeT := h.freeT
    have smallS0 := h.smallS 0 (by decide)
    have smallS1 := h.smallS 1 (by decide)
    have smallS2 := h.smallS 2 (by decide)
    have smallJ0 := h.smallJ 0 (by decide)
    have smallJ1 := h.smallJ 1 (by decide)
    have smallJ2 := h.smallJ 2 (by decide)
    have smallT0 := h.smallT 0 (by decide)
    have smallT1 := h.smallT 1 (by decide)
    have smallT2 := h.smallT 2 (by decide)
    have smallI0 := h.smallI 0 (by decide)
    have smallI1 := h.smallI 1 (by decide)
    have smallI2 := h.smallI 2 (by decide)
    fin_cases r
    all_goals
      rcases astraTableRows j with rfl | rfl | rfl | rfl <;> simp [K] at ha
      all_goals
        rcases astraTableLows a with rfl | rfl | rfl | rfl | rfl <;> simp at ha
      all_goals
        rcases astraTableRows i with rfl | rfl | rfl | rfl <;>
          simp (disch := decide) [e,K,price,threeOneTails,crossedQuadHead,h.old.old_price,Finset.erase_insert_of_ne] at * <;> linarith
  · intro i
    have nb0 := h.old.nonnegative i (base 0)
    have nb1 := h.old.nonnegative i (base 1)
    have nb2 := h.old.nonnegative i (base 2)
    have nb3 := h.old.nonnegative i (base 3)
    have nl0 := h.old.nonnegative i (low 0)
    have nl1 := h.old.nonnegative i (low 1)
    have nl2 := h.old.nonnegative i (low 2)
    have nl3 := h.old.nonnegative i (low 3)
    have nl4 := h.old.nonnegative i (low 4)
    have oldC := h.old.source_budget i 0 (Or.inl rfl)
    have oldD := h.old.source_budget i 1 (Or.inr rfl)
    have gainS := h.S_gain
    have gainT := h.T_gain
    have floorTG := h.T_buys_G
    have rawDI := h.D_whole_I
    have hardJ := h.hardD
    have freeT := h.freeT
    have smallS0 := h.smallS 0 (by decide)
    have smallS1 := h.smallS 1 (by decide)
    have smallS2 := h.smallS 2 (by decide)
    have smallJ0 := h.smallJ 0 (by decide)
    have smallJ1 := h.smallJ 1 (by decide)
    have smallJ2 := h.smallJ 2 (by decide)
    have smallT0 := h.smallT 0 (by decide)
    have smallT1 := h.smallT 1 (by decide)
    have smallT2 := h.smallT 2 (by decide)
    have smallI0 := h.smallI 0 (by decide)
    have smallI1 := h.smallI 1 (by decide)
    have smallI2 := h.smallI 2 (by decide)
    fin_cases r <;> fin_cases i <;>
      simp_all [e,K,price,threeOneTails,crossedQuadHead,h.old.old_price] <;> linarith
  · refine ⟨0,?_⟩
    simpa [e,K,price,threeOneTails,h.old.old_price] using h.S_gain



end

end Pro22TwoClans
