import Pro4AllShared.EightUnsafeReverse
import Pro4AllShared.EightMoves
import Pro4AllShared.EightNonsourceGeometry

/-!
# Exact progress tests for direct/indirect unsafe-D cash

The spare guard may receive e while losing raw surplus. The comparison
therefore uses the first two objectives. Every originally deficient row
strictly improves, and every already funded row remains funded.
-/

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

theorem clipped_progress_of_deficient_payments
    {v : Valuation} {e : Good} {X Y : Agent → Finset Good}
    (hkeep : ∀ i, v i e ≤ value v i (X i) → v i e ≤ value v i (Y i))
    (hgain : ∀ i, value v i (X i) < v i e → value v i (X i) < value v i (Y i))
    (hdef : ∃ i, value v i (X i) < v i e) :
    (∀ i, min (value v i (X i)) (v i e) ≤ min (value v i (Y i)) (v i e)) ∧
    ∃ i, min (value v i (X i)) (v i e) < min (value v i (Y i)) (v i e) := by
  constructor
  · intro i
    by_cases hi : v i e ≤ value v i (X i)
    · rw [min_eq_right hi,min_eq_right (hkeep i hi)]
    · have hid := lt_of_not_ge hi
      rw [min_eq_left hid.le]
      exact le_min (hgain i hid).le hid.le
  · obtain ⟨i,hi⟩ := hdef
    refine ⟨i,?_⟩
    rw [min_eq_left hi.le]
    exact lt_min (hgain i hi) hi

theorem EightMaximum.complete_of_strict_deficient_seven
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X Y : Agent → Finset Good} {r t s : Agent} {x : Good} {F : Finset Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e) (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x) (h7 : LocalSeven v e f Y s F)
    (hkeep : ∀ i, v i e ≤ value v i (X i) → v i e ≤ value v i (Y i))
    (hgain : ∀ i, value v i (X i) < v i e → value v i (X i) < value v i (Y i)) :
    HasCompleteEFX v := by
  classical
  by_cases hall : ∀ i, v i e ≤ value v i (X i)
  · exact all_e_eight_complete hn he hm.state hall
  · have hdef : ∃ i, value v i (X i) < v i e := by
      push_neg at hall
      exact hall
    obtain ⟨hmono,hstrict⟩ := clipped_progress_of_deficient_payments hkeep hgain hdef
    exact hm.complete_of_clipped_seven hn he hf h7 hmono hstrict

theorem EightMaximum.complete_of_strict_deficient_eight
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X Y : Agent → Finset Good} {r t s u : Agent} {x y : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e)
    (hm : EightMaximum v e f X r t x) (h8 : LocalEight v e f Y s u y)
    (hkeep : ∀ i, v i e ≤ value v i (X i) → v i e ≤ value v i (Y i))
    (hgain : ∀ i, value v i (X i) < v i e → value v i (X i) < value v i (Y i)) :
    HasCompleteEFX v := by
  classical
  by_cases hall : ∀ i, v i e ≤ value v i (X i)
  · exact all_e_eight_complete hn he hm.state hall
  · have hdef : ∃ i, value v i (X i) < v i e := by
      push_neg at hall
      exact hall
    obtain ⟨hmono,hstrict⟩ := clipped_progress_of_deficient_payments hkeep hgain hdef
    exact False.elim (hm.no_clipped_progress h8 hmono hstrict)

/-- A literal eight with arbitrary native floors and actual outside
triple invoices. No e-funding is required at the two paid cash banks. -/
theorem local_eight_of_triple_bills
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t : Agent} {x : Good}
    (hn : Nonnegative v) (hf : IsLocalFloor v e f)
    (inv : PartialInventory X {x}) (bare : X r = {e})
    (htr : t ≠ r) (sizes : ∀ i, i ≠ r → (X i).card = if i = t then 3 else 2)
    (hfloor : ∀ i, f i ≤ value v i (X i))
    (hcaps : ∀ i, i ≠ t → HeadBound v i (X t) (value v i (X i))) :
    LocalEight v e f X r t x := by
  refine ⟨inv,bare,htr,sizes,hfloor,literalEFX_of_external_heads hn ?_⟩
  intro i j hij
  by_cases hjr : j = r
  · subst j
    rw [bare]
    intro z hz
    have hze : z = e := Finset.mem_singleton.mp hz
    subst z
    simpa using value_nonnegative v hn i (X i)
  by_cases hjt : j = t
  · subst j
    exact hcaps i hij
  · have heX : e ∉ X j := pure_of_bare_inventory inv bare hjr
    have hsz : (X j).card ≤ 2 := by simpa [hjt] using (sizes j hjr).le
    exact headBound_mono_budget (pure_pair_head_le_local hn hf i (X j) heX hsz)
      (hfloor i)

/-- Numerical direct-D cash entrance. The cash payer is B (row 1);
for indirect D the hand proof transports the same numerical inequalities
with C as cash payer and B as verifier. -/
structure DCashPrices (v : Valuation) (X : Agent → Finset Good) : Prop where
  triple_source : ∀ i, value v i {1,2,3} ≤ value v i (X i)
  pair_source : ∀ i, value v i {4,5} ≤ value v i (X i)
  a_pair_debt : value v 0 {1,2,3} < v 0 4 + v 0 8
  b_Q_gain : value v 1 (X 1) < value v 1 {6,7}
  b_cash_debt : value v 1 {6,7} < v 1 4 + v 1 2
  d_unsafe : value v 3 {6,7} < v 3 1 + v 3 8
  a_mixed_paid : ∀ g ∈ ({1,2,3} : Finset Good),
    v 0 g + v 0 8 ≤ value v 0 {1,2,3}
  b_mixed_paid : ∀ g ∈ ({1,2,3} : Finset Good),
    v 1 g + v 1 8 ≤ value v 1 (X 1)
  d_pair_paid : v 3 4 + v 3 8 ≤ value v 3 {6,7}
  c_pair_paid : v 2 4 + v 2 8 ≤ v 2 0
  b_pair_free_paid : v 1 4 + v 1 8 ≤ value v 1 (X 1)
  d_refunds : v 3 8 ≤ v 3 6 ∧ v 3 8 ≤ v 3 7
  b_refund_order : v 1 3 ≤ v 1 2
  a_refunds : v 0 2 < v 0 8 ∧ v 0 3 < v 0 8
  a_Q_cap : value v 0 {6,7} ≤ value v 0 {1,2,3}

structure DCashContext (v : Valuation) (f : Agent → ℝ)
    (X : Agent → Finset Good) (r : Agent) : Prop where
  nonnegative : Nonnegative v
  common : ∀ i, Favorite v i (0 : Good)
  local_floor : IsLocalFloor v 0 f
  maximum : EightMaximum v 0 f X r 0 8
  old_A : X 0 = {1,2,3}
  old_D : X 3 = {6,7}
  verifier_cap : value v 2 (X 2) ≤ v 2 0
  prices : DCashPrices v X


theorem EightMaximum.no_monotone_triple_gain
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X Y : Agent → Finset Good} {r t s u : Agent} {x y : Good}
    (hm : EightMaximum v e f X r t x) (hY : LocalEight v e f Y s u y)
    (hmono : ∀ i, value v i (X i) ≤ value v i (Y i))
    (hgt : value v t (X t) < value v t (Y t)) : False := by
  apply hm.no_strict_receipt_improvement_deficient hY hmono ?_ ⟨t,hgt⟩
  intro i hi hEq
  have hir : i ≠ r := by
    intro h; subst i
    simpa [hm.state.bare,value] using hi
  have hit : i ≠ t := by
    intro h; subst i
    exact (ne_of_lt hgt) hEq
  have his : i ≠ s := by
    intro h; subst i
    have hv : value v s (Y s) = v s e := by simp [hY.bare,value]
    exact (ne_of_lt hi) (hEq.trans hv)
  rw [hm.state.sizes i hir,hY.sizes i his]
  simp only [if_neg hit]
  split <;> omega

namespace DCashContext

variable {v : Valuation} {f : Agent → ℝ} {X : Agent → Finset Good} {r : Agent}

theorem native_progress (ctx : DCashContext v f X r) {Y : Agent → Finset Good}
    (hA : v 0 0 ≤ value v 0 (Y 0)) (hB : value v 1 (X 1) < value v 1 (Y 1))
    (hC : v 2 0 ≤ value v 2 (Y 2)) (hD : value v 3 (X 3) < value v 3 (Y 3)) :
    (∀ i, v i 0 ≤ value v i (X i) → v i 0 ≤ value v i (Y i)) ∧
    (∀ i, value v i (X i) < v i 0 → value v i (X i) < value v i (Y i)) := by
  constructor
  · intro i hi
    fin_cases i
    · exact hA
    · exact hi.trans hB.le
    · exact hC
    · exact hi.trans hD.le
  · intro i hi
    fin_cases i
    · exact hi.trans_le hA
    · exact hB
    · exact hi.trans_le hC
    · exact hD

theorem native_floors (ctx : DCashContext v f X r) {Y : Agent → Finset Good}
    (hA : v 0 0 ≤ value v 0 (Y 0)) (hB : value v 1 (X 1) < value v 1 (Y 1))
    (hC : v 2 0 ≤ value v 2 (Y 2)) (hD : value v 3 (X 3) < value v 3 (Y 3)) :
    ∀ i, f i ≤ value v i (Y i) := by
  intro i
  fin_cases i
  · exact (localFloor_below_common ctx.common ctx.local_floor 0).trans hA
  · exact (ctx.maximum.state.floor 1).trans hB.le
  · exact (localFloor_below_common ctx.common ctx.local_floor 2).trans hC
  · exact (ctx.maximum.state.floor 3).trans hD.le

theorem native_seven (ctx : DCashContext v f X r)
    {Y : Agent → Finset Good} {s : Agent} {F : Finset Good}
    (inv : PartialInventory Y F) (card : F.card = 2)
    (bare : Y s = {0}) (sizes : ∀ i, i ≠ s → (Y i).card = 2)
    (hA : v 0 0 ≤ value v 0 (Y 0)) (hB : value v 1 (X 1) < value v 1 (Y 1))
    (hC : v 2 0 ≤ value v 2 (Y 2)) (hD : value v 3 (X 3) < value v 3 (Y 3)) :
    HasCompleteEFX v := by
  have h7 := local_seven_of_pairs ctx.nonnegative ctx.local_floor inv card bare sizes
    (ctx.native_floors hA hB hC hD)
  obtain ⟨hkeep,hgain⟩ := ctx.native_progress hA hB hC hD
  exact ctx.maximum.complete_of_strict_deficient_seven
    ctx.nonnegative ctx.common ctx.local_floor h7 hkeep hgain

theorem native_eight (ctx : DCashContext v f X r)
    {Y : Agent → Finset Good} {s u : Agent} {y : Good}
    (inv : PartialInventory Y {y}) (bare : Y s = {0})
    (hus : u ≠ s) (sizes : ∀ i, i ≠ s → (Y i).card = if i = u then 3 else 2)
    (hA : v 0 0 ≤ value v 0 (Y 0)) (hB : value v 1 (X 1) < value v 1 (Y 1))
    (hC : v 2 0 ≤ value v 2 (Y 2)) (hD : value v 3 (X 3) < value v 3 (Y 3))
    (heads : ∀ i, i ≠ u → HeadBound v i (Y u) (value v i (Y i))) :
    HasCompleteEFX v := by
  have h8 := local_eight_of_triple_bills ctx.nonnegative ctx.local_floor inv bare hus sizes
    (ctx.native_floors hA hB hC hD) heads
  obtain ⟨hkeep,hgain⟩ := ctx.native_progress hA hB hC hD
  exact ctx.maximum.complete_of_strict_deficient_eight
    ctx.nonnegative ctx.common h8 hkeep hgain

theorem monotone_floors (ctx : DCashContext v f X r) {Y : Agent → Finset Good}
    (hA : value v 0 (X 0) < value v 0 (Y 0))
    (hB : value v 1 (X 1) ≤ value v 1 (Y 1))
    (hC : v 2 0 ≤ value v 2 (Y 2))
    (hD : value v 3 (X 3) ≤ value v 3 (Y 3)) :
    ∀ i, value v i (X i) ≤ value v i (Y i) := by
  intro i
  fin_cases i
  · exact hA.le
  · exact hB
  · exact ctx.verifier_cap.trans hC
  · exact hD

theorem monotone_seven (ctx : DCashContext v f X r)
    {Y : Agent → Finset Good} {s : Agent} {F : Finset Good}
    (inv : PartialInventory Y F) (card : F.card = 2)
    (bare : Y s = {0}) (sizes : ∀ i, i ≠ s → (Y i).card = 2)
    (hA : value v 0 (X 0) < value v 0 (Y 0))
    (hB : value v 1 (X 1) ≤ value v 1 (Y 1))
    (hC : v 2 0 ≤ value v 2 (Y 2))
    (hD : value v 3 (X 3) ≤ value v 3 (Y 3)) : HasCompleteEFX v := by
  have hmono := ctx.monotone_floors hA hB hC hD
  have h7 := local_seven_of_pairs ctx.nonnegative ctx.local_floor inv card bare sizes
    (fun i => (ctx.maximum.state.floor i).trans (hmono i))
  exact ctx.maximum.complete_of_monotone_seven
    ctx.nonnegative ctx.common ctx.local_floor h7 hmono hA

theorem monotone_eight (ctx : DCashContext v f X r)
    {Y : Agent → Finset Good} {s u : Agent} {y : Good}
    (inv : PartialInventory Y {y}) (bare : Y s = {0})
    (hus : u ≠ s) (sizes : ∀ i, i ≠ s → (Y i).card = if i = u then 3 else 2)
    (hA : value v 0 (X 0) < value v 0 (Y 0))
    (hB : value v 1 (X 1) ≤ value v 1 (Y 1))
    (hC : v 2 0 ≤ value v 2 (Y 2))
    (hD : value v 3 (X 3) ≤ value v 3 (Y 3))
    (heads : ∀ i, i ≠ u → HeadBound v i (Y u) (value v i (Y i))) :
    HasCompleteEFX v := by
  have hmono := ctx.monotone_floors hA hB hC hD
  have h8 := local_eight_of_triple_bills ctx.nonnegative ctx.local_floor inv bare hus sizes
    (fun i => (ctx.maximum.state.floor i).trans (hmono i)) heads
  exact False.elim (ctx.maximum.no_monotone_triple_gain h8 hmono hA)


theorem strict_or_funded_floors (ctx : DCashContext v f X r)
    {Y : Agent → Finset Good}
    (hp : ∀ i, value v i (X i) < value v i (Y i) ∨ v i 0 ≤ value v i (Y i)) :
    ∀ i, f i ≤ value v i (Y i) := by
  intro i
  rcases hp i with hg | he
  · exact (ctx.maximum.state.floor i).trans hg.le
  · exact (localFloor_below_common ctx.common ctx.local_floor i).trans he

theorem strict_or_funded_progress (ctx : DCashContext v f X r)
    {Y : Agent → Finset Good}
    (hp : ∀ i, value v i (X i) < value v i (Y i) ∨ v i 0 ≤ value v i (Y i)) :
    (∀ i, v i 0 ≤ value v i (X i) → v i 0 ≤ value v i (Y i)) ∧
    (∀ i, value v i (X i) < v i 0 → value v i (X i) < value v i (Y i)) := by
  constructor
  · intro i hi
    rcases hp i with hg | he
    · exact hi.trans hg.le
    · exact he
  · intro i hi
    rcases hp i with hg | he
    · exact hg
    · exact hi.trans_le he

theorem strict_or_funded_seven (ctx : DCashContext v f X r)
    {Y : Agent → Finset Good} {s : Agent} {F : Finset Good}
    (inv : PartialInventory Y F) (card : F.card = 2)
    (bare : Y s = {0}) (sizes : ∀ i, i ≠ s → (Y i).card = 2)
    (hp : ∀ i, value v i (X i) < value v i (Y i) ∨ v i 0 ≤ value v i (Y i)) :
    HasCompleteEFX v := by
  have h7 := local_seven_of_pairs ctx.nonnegative ctx.local_floor inv card bare sizes
    (ctx.strict_or_funded_floors hp)
  obtain ⟨hk,hg⟩ := ctx.strict_or_funded_progress hp
  exact ctx.maximum.complete_of_strict_deficient_seven
    ctx.nonnegative ctx.common ctx.local_floor h7 hk hg

theorem strict_or_funded_eight (ctx : DCashContext v f X r)
    {Y : Agent → Finset Good} {s u : Agent} {y : Good}
    (inv : PartialInventory Y {y}) (bare : Y s = {0})
    (hus : u ≠ s) (sizes : ∀ i, i ≠ s → (Y i).card = if i = u then 3 else 2)
    (hp : ∀ i, value v i (X i) < value v i (Y i) ∨ v i 0 ≤ value v i (Y i))
    (heads : ∀ i, i ≠ u → HeadBound v i (Y u) (value v i (Y i))) :
    HasCompleteEFX v := by
  have h8 := local_eight_of_triple_bills ctx.nonnegative ctx.local_floor inv bare hus sizes
    (ctx.strict_or_funded_floors hp) heads
  obtain ⟨hk,hg⟩ := ctx.strict_or_funded_progress hp
  exact ctx.maximum.complete_of_strict_deficient_eight ctx.nonnegative ctx.common h8 hk hg

end DCashContext

end Pro4AllShared

