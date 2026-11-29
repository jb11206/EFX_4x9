import Pro4AllShared.EightNonsourceGoodC

/-!
# Original-price indirect sole-unsafe-C normal form

Labels: e=0, m=1, r=2, s=3, p=4, q=5, a=6, b=7, x=8.
The actual old state is A:mrs, B:pq, C:e, D:ab.
The fields below are literal scalar consequences listed in pinned Chapters
8--10. EightIndirectCEntrance derives them from the original graph prices.
There is no completion hypothesis or analytic branch callback. Source is
pending replay with the pinned Lean and Mathlib versions.
-/
set_option maxHeartbeats 0
set_option maxRecDepth 4096

namespace Pro4AllShared.IndirectC
open EFXFourThird EFXThirdMethod.Foundation

macro "indirectC_static_complete" : tactic => `(tactic|
  (apply complete_of_disjoint_cover (by decide)
   intro g
   fin_cases g <;> first
   | exact ⟨0, by decide⟩
   | exact ⟨1, by decide⟩
   | exact ⟨2, by decide⟩
   | exact ⟨3, by decide⟩))


def F : Finset Good := {4,5,7,3}
def U : Finset Good := {6,2}
def V : Finset Good := {1,8}
def Q : Finset Good := {6,7}
def pairBudget (v : Valuation) : Agent → ℝ :=
  ![v 0 0, v 1 6 + v 1 2, v 2 1 + v 2 8, v 3 0]

def PairBound (v : Valuation) (i : Agent) (S : Finset Good) (b : ℝ) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, p ≠ q → v i p + v i q ≤ b

structure StrongPrices (v : Valuation) : Prop where
  a_funded : v 0 0 ≤ v 0 1 + v 0 2 + v 0 3
  a_px : v 0 1 + v 0 2 + v 0 3 < v 0 4 + v 0 8
  a_p : v 0 1 < v 0 4 ∧ v 0 2 < v 0 4 ∧ v 0 3 < v 0 4
  a_refunds : v 0 5 < v 0 8 ∧ v 0 2 < v 0 8 ∧ v 0 3 < v 0 8
  a_x : v 0 8 ≤ v 0 2 + v 0 3
  a_Q : v 0 6 + v 0 7 ≤ v 0 1 + v 0 2 + v 0 3
  a_small : ∀ p ∈ ({4,6} : Finset Good), ∀ q ∈ ({2,3} : Finset Good),
    v 0 p + v 0 q < v 0 0
  b_paid : v 1 0 ≤ v 1 4 + v 1 5
  b_Q : v 1 4 + v 1 5 < v 1 6 + v 1 7
  b_R : v 1 6 + v 1 7 < v 1 4 + v 1 2
  b_a : v 1 4 < v 1 6
  b_p : v 1 1 + v 1 3 < v 1 4
  b_T : v 1 1 + v 1 2 + v 1 3 ≤ v 1 4 + v 1 5
  b_r : v 1 5 < v 1 2 ∧ v 1 3 ≤ v 1 2
  b_b : v 1 7 < v 1 5 ∧ v 1 7 < v 1 3
  b_x : v 1 8 ≤ v 1 4 ∧ v 1 8 ≤ v 1 5
  b_append : v 1 4 + v 1 2 < v 1 6 + v 1 5 ∧
    v 1 4 + v 1 2 < v 1 6 + v 1 3
  b_Tmixed : ∀ g ∈ ({1,2,3} : Finset Good),
    v 1 g + v 1 8 ≤ v 1 4 + v 1 5
  c_paid : v 2 0 < v 2 1 + v 2 8
  c_m : v 2 4 < v 2 1 ∧ v 2 5 < v 2 1 ∧
    v 2 2 ≤ v 2 1 ∧ v 2 3 ≤ v 2 1
  c_rs : v 2 2 + v 2 3 < v 2 8
  c_P : v 2 4 + v 2 5 ≤ v 2 0
  c_Q : v 2 6 + v 2 7 ≤ v 2 0
  c_T : v 2 1 + v 2 2 + v 2 3 ≤ v 2 0
  c_Pmixed : v 2 4 + v 2 8 ≤ v 2 0 ∧ v 2 5 + v 2 8 ≤ v 2 0
  c_noG : ∀ p ∈ ({6,7,5,3} : Finset Good),
    ∀ q ∈ ({6,7,5,3} : Finset Good), p ≠ q → v 2 p + v 2 q < v 2 0
  c_msmall : v 2 1 + v 2 7 < v 2 0 ∧
    v 2 1 + v 2 5 < v 2 0 ∧ v 2 1 + v 2 3 < v 2 0
  d_deficient : v 3 6 + v 3 7 < v 3 0
  d_P : v 3 4 + v 3 5 ≤ v 3 6 + v 3 7
  d_T : v 3 1 + v 3 2 + v 3 3 ≤ v 3 6 + v 3 7
  d_mixed : ∀ g ∈ ({1,2,3,4,5} : Finset Good),
    v 3 g + v 3 8 ≤ v 3 6 + v 3 7
  d_pr : v 3 4 + v 3 2 ≤ v 3 6 + v 3 7
  d_x : v 3 8 ≤ v 3 6 ∧ v 3 8 ≤ v 3 7
  d_refunds : ∀ g ∈ ({2,5,3} : Finset Good),
    v 3 g ≤ v 3 6 ∧ v 3 g ≤ v 3 7
  f_pairs : ∀ i, PairBound v i F (pairBudget v i)
  a_width : HeadBound v 0 F (v 0 0)
  d_width : HeadBound v 3 F (v 3 6 + v 3 7)

/-- The physically least-valued omitted label realizes the largest actual
head. The chosen label belongs to the packet, even if its price is zero. -/
theorem greatest_deletion_of_fee
    {v : Valuation} {i : Agent} {K : Finset Good} {b : ℝ}
    (hfee : ¬ HeadBound v i K b) :
    ∃ t ∈ K, (∀ g ∈ K, v i t ≤ v i g) ∧ b < value v i (K.erase t) := by
  classical
  obtain ⟨a, ha, hp⟩ := NonsourceCross.exists_head_gt_of_not hfee
  obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image K (v i) ⟨a, ha⟩
  refine ⟨t, ht, hmin, ?_⟩
  have hta := hmin a ha
  have hEa := value_erase v i a K ha
  have hEt := value_erase v i t K ht
  linarith

theorem native_eight_of_disjoint_triple
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t : Agent}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e) (hf : IsLocalFloor v e f)
    (hdis : ∀ i j, i ≠ j → Disjoint (X i) (X j))
    (hbare : X r = {e}) (htr : t ≠ r)
    (hsize : ∀ i, i ≠ r → (X i).card = if i = t then 3 else 2)
    (hpay : ∀ i, v i e ≤ value v i (X i))
    (hhead : ∀ i, i ≠ t → HeadBound v i (X t) (value v i (X i))) :
    HasCompleteEFX v := by
  obtain ⟨x, hx⟩ := eight_of_disjoint_triple_heads hn hf hdis hbare htr hsize
    (fun i => (hf.le_favorite he i).trans (hpay i)) hhead
  exact all_e_eight_complete hn he hx hpay

end Pro4AllShared.IndirectC
