import Pro22TwoClans.ScalarThreeOneCrossCollisionPricesAstra

set_option maxHeartbeats 12000000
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
variable (h : CrossCollisionPrices w B base low lower X)

include h

theorem CrossCollisionPrices.spend_plain_free (r : Agent) (hr : r = 1 ∨ r = 2)
    (hbad : w r (base 2) < price w base low r 0 {3,4}) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  let e : Agent → Agent := ![3,if r = 1 then 0 else 2,if r = 2 then 0 else 2,1]
  let K : Agent → Finset (Fin 5) := ![{0},if r = 1 then {3,4} else ∅,
    if r = 2 then {3,4} else ∅,{1,2}]
  apply h.nh.disjoint.finish_layout e
    (by rcases hr with rfl | rfl <;> decide) K
    (by rcases hr with rfl | rfl <;> decide)
    (by rcases hr with rfl | rfl <;> decide)
  intro i j hij a ha
  cross_collision_prices h at i
  rcases hr with rfl | rfl
  all_goals
    rcases astraTableRows j with rfl | rfl | rfl | rfl <;> simp [K] at ha
    all_goals
      rcases astraTableLows a with rfl | rfl | rfl | rfl | rfl <;> simp at ha
    all_goals
      rcases astraTableRows i with rfl | rfl | rfl | rfl <;>
        simp (disch := decide) [e,K,price,threeOneTails,Finset.erase_insert_of_ne] at * <;> linarith

theorem CrossCollisionPrices.complete_G_guard
    (hF : price w base low 1 0 {3,4} ≤ w 1 (base 2))
    (hG : ∀ k : Fin 5, collisionHead w base low 2 k ≤ w 2 (base 3)) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  have hg0 := hG 0
  have hg1 := hG 1
  have hg2 := hG 2
  have hg3 := hG 3
  have hg4 := hG 4
  let e : Agent → Agent := ![0,2,3,1]
  let K : Agent → Finset (Fin 5) := ![{3,0,4},∅,∅,{1,2}]
  apply h.nh.disjoint.finish_layout e (by decide) K (by decide) (by decide)
  intro i j hij a ha
  cross_collision_prices h at i
  rcases astraTableRows j with rfl | rfl | rfl | rfl <;> simp [K] at ha
  all_goals
    rcases astraTableLows a with rfl | rfl | rfl | rfl | rfl <;> simp at ha
  all_goals
    rcases astraTableRows i with rfl | rfl | rfl | rfl <;>
      simp (disch := decide) [e,K,collisionHead,price,threeOneTails,Finset.erase_insert_of_ne] at * <;> linarith

theorem CrossCollisionPrices.spend_D_head
    (r s : Fin 5) (hrs : (r = 1 ∧ s = 2) ∨ (r = 2 ∧ s = 1))
    (hF : price w base low 1 0 {3,4} ≤ w 1 (base 2))
    (hG : w 2 (base 3) < price w base low 2 1 {r})
    (h0 : price w base low 2 0 {3,0} ≤ price w base low 2 1 {r})
    (h1 : price w base low 2 0 {3,4} ≤ price w base low 2 1 {r})
    (h2 : price w base low 2 0 {0,4} ≤ price w base low 2 1 {r}) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  let e : Agent → Agent := ![0,2,1,3]
  let K : Agent → Finset (Fin 5) := ![{3,0,4},∅,{r},{s}]
  apply h.nh.disjoint.finish_layout e (by decide) K
    (by rcases hrs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide)
    (by rcases hrs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide)
  intro i j hij a ha
  cross_collision_prices h at i
  rcases hrs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases astraTableRows j with rfl | rfl | rfl | rfl <;> simp [K] at ha
  all_goals
    rcases astraTableLows a with rfl | rfl | rfl | rfl | rfl <;> simp at ha
  all_goals
    rcases astraTableRows i with rfl | rfl | rfl | rfl <;>
      simp (disch := decide) [e,K,price,threeOneTails,Finset.erase_insert_of_ne] at * <;> linarith

theorem CrossCollisionPrices.spend_C_head
    (a b r : Fin 5)
    (hpart : (a = 3 ∧ b = 0 ∧ r = 4) ∨
      (a = 3 ∧ b = 4 ∧ r = 0) ∨ (a = 0 ∧ b = 4 ∧ r = 3))
    (hG : w 2 (base 3) < price w base low 2 0 {a,b})
    (hD1 : price w base low 2 1 {1} ≤ price w base low 2 0 {a,b})
    (hD2 : price w base low 2 1 {2} ≤ price w base low 2 0 {a,b}) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  let e : Agent → Agent := ![3,2,0,1]
  let K : Agent → Finset (Fin 5) := ![{r},∅,{a,b},{1,2}]
  apply h.nh.disjoint.finish_layout e (by decide) K
    (by rcases hpart with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> decide)
    (by rcases hpart with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> decide)
  intro i j hij k hk
  cross_collision_prices h at i
  rcases hpart with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
    rcases astraTableRows j with rfl | rfl | rfl | rfl <;> simp [K] at hk
  all_goals
    rcases astraTableLows k with rfl | rfl | rfl | rfl | rfl <;> simp at hk
  all_goals
    rcases astraTableRows i with rfl | rfl | rfl | rfl <;>
      simp (disch := decide) [e,K,price,threeOneTails,Finset.erase_insert_of_ne] at * <;> linarith

end

end Pro22TwoClans
