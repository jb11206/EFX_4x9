import Pro22TwoClans.ScalarThreeOneHardSolePrices

/-! The two small guards of the hard sole-S disjoint 3+1 manuscript.
The maxima below compare actual packets at their eventual recipients.
                                          -/

set_option maxHeartbeats 12000000
set_option maxRecDepth 4000

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo

private theorem astraHardSoleRows (i : Agent) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide

private theorem astraHardSoleLows (a : Fin 5) :
    a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by fin_cases a <;> decide

structure HardSoleGuards {w : Valuation} {B : Finset Good}
    {base : Agent → Good} {low : Fin 5 → Good} {lower : Agent → ℝ}
    {X : Agent → Finset Good} (h : HardSoleContext w B base low lower X) : Prop where
  S : ∀ a ∈ ({0,1,2} : Finset (Fin 5)),
    price w base low 0 0 {3,a} ≤ price w base low 0 1 {4}
  J : ∀ a ∈ ({0,1,2} : Finset (Fin 5)),
    price w base low 3 0 {3,a} ≤ w 3 (base 3)

section

variable {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
  {lower : Agent → ℝ} {X : Agent → Finset Good}
variable {h : HardSoleContext w B base low lower X} (g : HardSoleGuards h)

include g

theorem HardSoleGuards.plain_J : price w base low 3 0 {3} ≤ value w 3 (X 3) := by
  have hh := (h.old.price_mono 3 0 (show ({3} : Finset (Fin 5)) ⊆ {3,0} by simp)).trans
    (g.J 0 (by decide))
  simpa [h.receipt,threeOneTails,price] using hh

theorem HardSoleGuards.paid (a : Fin 5)
    (ha : a ∈ ({0,1,2} : Finset (Fin 5))) (r : Agent) :
    price w base low r 0 {3,a} ≤
      if r = 0 then price w base low 0 1 {4} else price w base low r r (threeOneTails r) := by
  fin_cases r
  · simpa using g.S a ha
  · simpa [h.receipt] using h.force_small_C g.plain_J 1 (Or.inl rfl) a ha
  · simpa [h.receipt] using h.force_small_C g.plain_J 2 (Or.inr rfl) a ha
  · simpa [threeOneTails,price] using g.J a ha

theorem HardSoleGuards.permute_originals
    (e : Equiv.Perm (Fin 5)) (he3 : e 3 = 3) (he4 : e 4 = 4) :
    HardSoleGuards (h.permute_originals e he3 he4) := by
  constructor
  · have hh := h.permute_small_guard e he3 he4 0 (price w base low 0 1 {4}) g.S
    simpa [price,he4] using hh
  · exact h.permute_small_guard e he3 he4 3 (w 3 (base 3)) g.J


end

end Pro22TwoClans
