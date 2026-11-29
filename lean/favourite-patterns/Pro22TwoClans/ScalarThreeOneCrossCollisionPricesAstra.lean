import Pro22TwoClans.ScalarThreeOneCrossSmallSetup
import Pro22TwoClans.ScalarThreeOneNoHardBaseAstra

/-! The genuine no-hard final mixed collision.  Two distinct J-paid
D singles exclude every first-depth C quote by physical disjointness.
The remaining C+t+x+free / D+rho+sigma recut and its actual head spends
are proved below.  UNCHECKED pending pinned Lean replay. -/

set_option maxHeartbeats 12000000
set_option maxRecDepth 4000

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo

structure CrossCollisionPrices (w : Valuation) (B : Finset Good)
    (base : Agent → Good) (low : Fin 5 → Good) (lower : Agent → ℝ)
    (X : Agent → Finset Good) : Prop where
  nh : NoHardThreeOneContext w B base low lower X
  front : CrossSmallPrices w B base low lower X
  rank_J : w 3 (low 2) ≤ w 3 (low 1)
  G_quote : price w base low 3 1 {4} < price w base low 3 3 {1}
  D_failure : price w base low 3 3 {1} < price w base low 3 1 {2}

def collisionHead (w : Valuation) (base : Agent → Good) (low : Fin 5 → Good)
    (i : Agent) (k : Fin 5) : ℝ :=
  ![price w base low i 0 {3,0},price w base low i 0 {3,4},
    price w base low i 0 {0,4},price w base low i 1 {1},price w base low i 1 {2}] k

section

variable {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
  {lower : Agent → ℝ} {X : Agent → Finset Good}
variable (h : CrossCollisionPrices w B base low lower X)

include h

theorem CrossCollisionPrices.D_leaf_quote (a : Fin 5) (ha : a = 1 ∨ a = 2) :
    value w 3 (X 3) < price w base low 3 1 {a} := by
  have hq := h.front.J_veto.trans (h.G_quote.trans h.D_failure)
  rcases ha with rfl | rfl
  · have hh := h.rank_J
    simp only [price,Finset.sum_singleton] at hq ⊢
    linarith
  · exact hq

/-- With two distinct strict D-single requests at J, any C+free+one
request on the other source path leaves one D request physically free. -/
theorem CrossCollisionPrices.first_paid (i : Agent) (a : Fin 5)
    (ha : a ∈ ({0,1,2} : Finset (Fin 5))) :
    price w base low i 0 {4,a} ≤ value w i (X i) := by
  by_cases hil : i = 0 ∨ i = 3
  · exact h.nh.first_left i hil a ha
  have hir : i = 1 ∨ i = 2 := by fin_cases i <;> simp_all
  by_contra! hbad
  have ha4 : a ≠ 4 := by fin_cases a <;> simp_all
  by_cases ha1 : a = 1
  · subst a
    have hd := h.nh.disjoint.force_D i hir {4,1} {2} (by decide) (by norm_num) hbad
      (h.nh.disjoint.old.C_first_heads h.nh.free_paid 1 (by decide))
      (h.nh.disjoint.old.simple_heads 1 (Or.inr rfl) 2) 3 (Or.inr rfl)
    exact (not_lt_of_ge hd) (h.D_leaf_quote 2 (Or.inr rfl))
  · have hd := h.nh.disjoint.force_D i hir {4,a} {1}
      (by simp [Ne.symm ha1]) (by simp [Ne.symm ha4]) hbad
      (h.nh.disjoint.old.C_first_heads h.nh.free_paid a ha)
      (h.nh.disjoint.old.simple_heads 1 (Or.inr rfl) 1) 3 (Or.inr rfl)
    exact (not_lt_of_ge hd) (h.D_leaf_quote 1 (Or.inl rfl))

theorem CrossCollisionPrices.J_free_remainders :
    price w base low 3 0 {4,1,2} ≤ value w 3 (X 3) := by
  by_contra! hbad
  have hheads : OldPaidHeads w X (packet base low 0 {4,1,2}) := by
    intro i
    exact h.nh.disjoint.old.three_heads i 0 4 1 2 (by decide) (by decide) (by decide) _
      (value_nonnegative w h.nh.disjoint.old.nonnegative i _)
      (h.first_paid i 1 (by decide)) (h.first_paid i 2 (by decide))
      (h.nh.disjoint.old.source_subpacket i 0 (Or.inl rfl) {1,2} (by simp [threeOneTails]))
  exact h.nh.disjoint.old.no_reachable_C_quote 3 {1,2} (by decide) (by decide)
    (by simpa using hbad) (by simpa using hheads) (h.nh.disjoint.S_reaches 3 (Or.inr rfl))

theorem CrossCollisionPrices.J_plain_free :
    price w base low 3 0 {3,4} ≤ value w 3 (X 3) := by
  have hcap := h.J_free_remainders
  have ht := h.nh.free_gt_pad_at_D_veto 3 h.front.J_veto
  have hv := h.G_quote.trans h.D_failure
  have hn := h.nh.disjoint.old.nonnegative 3 (low 1)
  simp [price] at hcap hv ⊢
  linarith

theorem CrossCollisionPrices.J_big_D :
    value w 3 (X 3) < price w base low 3 1 {1,2} := by
  have hh := h.D_leaf_quote 2 (Or.inr rfl)
  have hn := h.nh.disjoint.old.nonnegative 3 (low 1)
  simp [price] at hh ⊢
  linarith

theorem CrossCollisionPrices.extra_prices (i : Agent) :
    price w base low i 0 {4} ≤ price w base low i i (threeOneTails i) ∧
    price w base low i 0 {4,0} ≤ price w base low i i (threeOneTails i) ∧
    price w base low i 0 {4,1} ≤ price w base low i i (threeOneTails i) ∧
    price w base low i 0 {4,2} ≤ price w base low i i (threeOneTails i) ∧
    (i = 3 → price w base low i 0 {3,4} ≤ price w base low i i (threeOneTails i)) ∧
    (i = 3 → price w base low i i (threeOneTails i) < price w base low i 1 {1,2}) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa [h.nh.disjoint.old.old_price] using h.nh.free_paid i
  · simpa [h.nh.disjoint.old.old_price] using h.first_paid i 0 (by decide)
  · simpa [h.nh.disjoint.old.old_price] using h.first_paid i 1 (by decide)
  · simpa [h.nh.disjoint.old.old_price] using h.first_paid i 2 (by decide)
  · rintro rfl; simpa [h.nh.disjoint.old.old_price] using h.J_plain_free
  · rintro rfl; simpa [h.nh.disjoint.old.old_price] using h.J_big_D

end

macro "cross_collision_prices " h:term " at " i:term : tactic =>
  `(tactic| (cross_small_prices ($h).front at $i;
             rcases ($h).extra_prices $i with ⟨ccCv,ccCv0,ccCv1,ccCv2,ccPvJ,ccBG⟩))

end Pro22TwoClans
