import EFXFourThird.Core

/-!
# Asymmetric local-floor threshold interface and literal bank lemmas

Source: the pinned third-method extension at
21ec19824fc1bc2f7b8c2d1597c4aaee30ecfc24, especially
common-favorite-asymmetric-threshold-master.md and
common-favorite-asymmetric-four-paid-same-row.md.

STATUS: UNCHECKED in the pinned compiler. The asymmetric master below is an
explicit proposition to be supplied to a conditional consumer, not a theorem
proved in this file. The actual proved declarations below its statement are
bank-width, minimality, literal physical-head lemmas, complete high-width
allocations, and a router exposing the exact remaining scalar/crop sectors.
-/

namespace Pro4AllShared

open EFXFourThird EFXThirdMethod.Foundation

/-- The actual seven physical goods outside the two reserve labels. -/
def thresholdResidue (e h : Good) : Finset Good :=
  Finset.univ \ {e, h}

@[simp] theorem mem_thresholdResidue (e h g : Good) :
    g ∈ thresholdResidue e h ↔ g ≠ e ∧ g ≠ h := by
  simp [thresholdResidue]

theorem thresholdResidue_card {e h : Good} (heh : e ≠ h) :
    (thresholdResidue e h).card = 7 := by
  unfold thresholdResidue
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp [heh]

/-- Strict payment is at the row's actual asymmetric floor. -/
def StrictPaid (v : Valuation) (f : Agent → ℝ) (i : Agent)
    (S : Finset Good) : Prop :=
  f i < value v i S

/-- The two sponsors may be equal. This is essential to all minimality tests. -/
def PaidBanks (v : Valuation) (f : Agent → ℝ) (L : Finset Good)
    (i j : Agent) (P Q : Finset Good) : Prop :=
  P ⊆ L ∧ Q ⊆ L ∧ Disjoint P Q ∧
    StrictPaid v f i P ∧ StrictPaid v f j Q

/-- Finite minimum width, across every pair of sponsors including equal ones. -/
def MinimumPaidWidth (v : Valuation) (f : Agent → ℝ)
    (L : Finset Good) (d : ℕ) : Prop :=
  (∃ i j P Q, PaidBanks v f L i j P Q ∧ P.card + Q.card = d) ∧
    ∀ i j P Q, PaidBanks v f L i j P Q → d ≤ P.card + Q.card

/-- Precisely the two omitted sectors of the threshold master are excluded:
a distinct-sponsor minimizing bank system of width four or five. -/
def NoDistinctSmallMinimizer (v : Valuation) (f : Agent → ℝ)
    (L : Finset Good) : Prop :=
  ∀ d, (d = 4 ∨ d = 5) → MinimumPaidWidth v f L d →
    ∀ i j P Q, PaidBanks v f L i j P Q → P.card + Q.card = d → i = j

/-- Original-price asymmetric custody assumptions. The designated outsider may
have a different physical second favourite; its floor need not equal e's price. -/
structure AsymmetricContext (v : Valuation) (e h : Good)
    (o : Agent) (f : Agent → ℝ) : Prop where
  nonnegative : Nonnegative v
  distinct : e ≠ h
  common : ∀ i, Favorite v i e
  floor_below_e : ∀ i, f i ≤ v i e
  atom_bound : ∀ i g, g ≠ e → v i g ≤ f i
  majority : ∀ i, i ≠ o → f i = v i h

/-- Exact temporary obligation from the pinned asymmetric threshold master.
This is a definition of a proposition, not an axiom or an asserted proof.
It covers no disjoint paid banks, minimum width at least six, and the
same-sponsor-only width-four/five cases. -/
def AsymmetricThresholdMaster : Prop :=
  ∀ (v : Valuation) (e h : Good) (o : Agent) (f : Agent → ℝ),
    AsymmetricContext v e h o f →
    NoDistinctSmallMinimizer v f (thresholdResidue e h) → HasCompleteEFX v

theorem asymmetric_threshold_conditional
    (master : AsymmetricThresholdMaster)
    {v : Valuation} {e h : Good} {o : Agent} {f : Agent → ℝ}
    (ctx : AsymmetricContext v e h o f)
    (hsmall : NoDistinctSmallMinimizer v f (thresholdResidue e h)) :
    HasCompleteEFX v :=
  master v e h o f ctx hsmall

theorem threshold_floor_nonnegative
    {v : Valuation} {e h : Good} {o : Agent} {f : Agent → ℝ}
    (ctx : AsymmetricContext v e h o f) (i : Agent) : 0 ≤ f i :=
  (ctx.nonnegative i h).trans (ctx.atom_bound i h ctx.distinct.symm)

theorem paidBanks_swap
    {v : Valuation} {f : Agent → ℝ} {L : Finset Good}
    {i j : Agent} {P Q : Finset Good}
    (hb : PaidBanks v f L i j P Q) : PaidBanks v f L j i Q P :=
  ⟨hb.2.1, hb.1, hb.2.2.1.symm, hb.2.2.2.2, hb.2.2.2.1⟩

/-- Empty packets and singleton packets cannot be strictly paid. -/
theorem strictPaid_card_at_least_two
    {v : Valuation} {f : Agent → ℝ} {L S : Finset Good} {i : Agent}
    (hf : 0 ≤ f i) (hatom : ∀ g ∈ L, v i g ≤ f i)
    (hS : S ⊆ L) (hpaid : StrictPaid v f i S) : 2 ≤ S.card := by
  classical
  by_contra hcard
  have hle : S.card ≤ 1 := by omega
  by_cases hz : S.card = 0
  · have he : S = ∅ := Finset.card_eq_zero.mp hz
    have hp : f i < 0 := by simpa [StrictPaid, he] using hpaid
    exact (not_lt_of_ge hf) hp
  · have hone : S.card = 1 := by omega
    obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hone
    have hm : g ∈ S := by simp [hg]
    have hp : f i < v i g := by simpa [StrictPaid, hg, value] using hpaid
    exact (not_lt_of_ge (hatom g (hS hm))) hp

theorem paidBanks_width_bounds
    {v : Valuation} {e h : Good} {o : Agent} {f : Agent → ℝ}
    (ctx : AsymmetricContext v e h o f)
    {i j : Agent} {P Q : Finset Good}
    (hb : PaidBanks v f (thresholdResidue e h) i j P Q) :
    4 ≤ P.card + Q.card ∧ P.card + Q.card ≤ 7 := by
  have hP := strictPaid_card_at_least_two (threshold_floor_nonnegative ctx i)
    (fun g hg => ctx.atom_bound i g ((mem_thresholdResidue e h g).mp hg).1)
    hb.1 hb.2.2.2.1
  have hQ := strictPaid_card_at_least_two (threshold_floor_nonnegative ctx j)
    (fun g hg => ctx.atom_bound j g ((mem_thresholdResidue e h g).mp hg).1)
    hb.2.1 hb.2.2.2.2
  have hsub : P ∪ Q ⊆ thresholdResidue e h := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hb.1 hx
    · exact hb.2.1 hx
  have hu := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hb.2.2.1,
    thresholdResidue_card ctx.distinct] at hu
  exact ⟨by omega, hu⟩

/-- Finite bank systems have a genuine minimum, with no use of infinity as a
natural number and no restriction to distinct sponsors. -/
theorem exists_minimumPaidWidth
    {v : Valuation} {f : Agent → ℝ} {L : Finset Good}
    (hex : ∃ i j P Q, PaidBanks v f L i j P Q) :
    ∃ d, MinimumPaidWidth v f L d := by
  classical
  let Width (d : ℕ) : Prop :=
    ∃ i j P Q, PaidBanks v f L i j P Q ∧ P.card + Q.card = d
  have hW : ∃ d, Width d := by
    obtain ⟨i, j, P, Q, hb⟩ := hex
    exact ⟨P.card + Q.card, i, j, P, Q, hb, rfl⟩
  refine ⟨Nat.find hW, Nat.find_spec hW, ?_⟩
  intro i j P Q hb
  exact Nat.find_min' hW ⟨i, j, P, Q, hb, rfl⟩

theorem minimumPaidWidth_bounds
    {v : Valuation} {e h : Good} {o : Agent} {f : Agent → ℝ}
    (ctx : AsymmetricContext v e h o f) {d : ℕ}
    (hm : MinimumPaidWidth v f (thresholdResidue e h) d) :
    4 ≤ d ∧ d ≤ 7 := by
  obtain ⟨i, j, P, Q, hb, hw⟩ := hm.1
  simpa [hw] using paidBanks_width_bounds ctx hb

/-- Every proper physical deletion of either minimizing bank is capped at
every observer's floor. The new sponsor is allowed to equal the other sponsor. -/
theorem minimumPaidWidth_heads
    {v : Valuation} {f : Agent → ℝ} {L : Finset Good} {d : ℕ}
    (hm : MinimumPaidWidth v f L d)
    {a b : Agent} {P Q : Finset Good}
    (hb : PaidBanks v f L a b P Q) (hw : P.card + Q.card = d) :
    (∀ i, HeadBound v i P (f i)) ∧ (∀ i, HeadBound v i Q (f i)) := by
  have first {a b : Agent} {P Q : Finset Good}
      (hb : PaidBanks v f L a b P Q) (hw : P.card + Q.card = d) :
      ∀ i, HeadBound v i P (f i) := by
    intro i g hg
    by_contra hn
    have hp : StrictPaid v f i (P.erase g) := lt_of_not_ge hn
    have hsub : P.erase g ⊆ L := fun x hx => hb.1 (Finset.mem_of_mem_erase hx)
    have hdisj : Disjoint (P.erase g) Q := by
      apply Finset.disjoint_left.mpr
      intro x hx hQ
      exact Finset.disjoint_left.mp hb.2.2.1 (Finset.mem_of_mem_erase hx) hQ
    have hmin := hm.2 i b (P.erase g) Q
      ⟨hsub, hb.2.1, hdisj, hp, hb.2.2.2.2⟩
    have hc := Finset.card_erase_of_mem hg
    have hpos := Finset.card_pos.mpr ⟨g, hg⟩
    omega
  exact ⟨first hb hw, first (paidBanks_swap hb) (by omega)⟩

/-- With no bank system at all, a paid packet caps every disjoint packet,
even at its own sponsor. This is the finite descent invariant for d = infinity. -/
theorem no_banks_disjoint_cap
    {v : Valuation} {f : Agent → ℝ} {L P Q : Finset Good} {i : Agent}
    (hnone : ¬ ∃ a b U V, PaidBanks v f L a b U V)
    (hP : P ⊆ L) (hQ : Q ⊆ L) (hd : Disjoint P Q)
    (hp : StrictPaid v f i P) (j : Agent) : value v j Q ≤ f j := by
  by_contra hcap
  exact hnone ⟨i, j, P, Q, hP, hQ, hd, hp, lt_of_not_ge hcap⟩

theorem no_distinct_small_of_no_small_banks
    {v : Valuation} {f : Agent → ℝ} {L : Finset Good}
    (hlarge : ∀ i j P Q, PaidBanks v f L i j P Q → 6 ≤ P.card + Q.card) :
    NoDistinctSmallMinimizer v f L := by
  intro d hd hm i j P Q hb hw
  have hh := hlarge i j P Q hb
  rcases hd with hd | hd <;> omega

theorem no_distinct_small_of_no_banks
    {v : Valuation} {f : Agent → ℝ} {L : Finset Good}
    (hnone : ¬ ∃ i j P Q, PaidBanks v f L i j P Q) :
    NoDistinctSmallMinimizer v f L := by
  intro d hd hm i j P Q hb hw
  exact False.elim (hnone ⟨i, j, P, Q, hb⟩)

/-- A potential outside paid pair must meet each bank of a marked cutter.
The conclusion concerns physical intersection, including zero-priced labels. -/
theorem outside_paid_pair_meets_banks
    {v : Valuation} {f : Agent → ℝ} {L P Q U : Finset Good}
    {a i : Agent}
    (hcross : ∀ a b P Q, PaidBanks v f L a b P Q →
      P.card = 2 → Q.card = 2 → a = b)
    (ha : i ≠ a) (hmarked : PaidBanks v f L a a P Q)
    (hP : P.card = 2) (hQ : Q.card = 2) (hU : U ⊆ L)
    (hUcard : U.card = 2) (hpaid : StrictPaid v f i U) :
    ¬ Disjoint U P ∧ ¬ Disjoint U Q := by
  constructor
  · intro hd
    exact ha (hcross i a U P
      ⟨hU, hmarked.1, hd, hpaid, hmarked.2.2.2.1⟩ hUcard hP)
  · intro hd
    exact ha (hcross i a U Q
      ⟨hU, hmarked.2.1, hd, hpaid, hmarked.2.2.2.2⟩ hUcard hQ)


/-- A pair of non-e goods exposes at most one non-e atom under any physical
deletion, even when the deleted good has price zero. -/
theorem threshold_small_head
    {v : Valuation} {e h : Good} {o : Agent} {f : Agent → ℝ}
    (ctx : AsymmetricContext v e h o f)
    (i : Agent) (S : Finset Good) (he : e ∉ S) (hc : S.card ≤ 2)
    (g : Good) (hg : g ∈ S) : value v i (S.erase g) ≤ f i := by
  have herase := Finset.card_erase_of_mem hg
  have hcNat : (S.erase g).card ≤ 1 := by omega
  have hcReal : ((S.erase g).card : ℝ) ≤ 1 := by exact_mod_cast hcNat
  have hf := threshold_floor_nonnegative ctx i
  calc
    value v i (S.erase g) ≤ ∑ _a ∈ S.erase g, f i := by
      apply Finset.sum_le_sum
      intro a ha
      apply ctx.atom_bound i a
      intro hae
      exact he (hae ▸ Finset.mem_of_mem_erase ha)
    _ = ((S.erase g).card : ℝ) * f i := by simp [nsmul_eq_mul]
    _ ≤ f i := by simpa using mul_le_mul_of_nonneg_right hcReal hf

/-- Put the asymmetric outsider on the bare e reserve whenever it is a reserve
row. Consequently the h reserve is always received by an actual majority row. -/
theorem exists_threshold_reserve_roles (a b o : Agent) (hab : a ≠ b) :
    ∃ c d : Agent, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ d ≠ o ∧
      (∀ i : Agent, i = a ∨ i = b ∨ i = c ∨ i = d) := by
  classical
  let R : Finset Agent := Finset.univ \ {a, b}
  have hRcard : R.card = 2 := by
    dsimp [R]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp [hab]
  obtain ⟨c, d, hcd, hR⟩ := Finset.card_eq_two.mp hRcard
  have hcR : c ∈ R := by simp [hR]
  have hdR : d ∈ R := by simp [hR]
  have hc : c ≠ a ∧ c ≠ b := by simpa [R] using hcR
  have hd : d ≠ a ∧ d ≠ b := by simpa [R] using hdR
  have hcover : ∀ i : Agent, i = a ∨ i = b ∨ i = c ∨ i = d := by
    intro i
    by_cases hia : i = a
    · exact Or.inl hia
    by_cases hib : i = b
    · exact Or.inr (Or.inl hib)
    have hiR : i ∈ R := by simp [R, hia, hib]
    have hi : i = c ∨ i = d := by simpa [hR] using hiR
    exact Or.inr (Or.inr hi)
  by_cases hdo : d = o
  · refine ⟨d, c, hd.1.symm, hc.1.symm, hd.2.symm, hc.2.symm,
      hcd.symm, ?_, ?_⟩
    · intro hco
      exact hcd (hco.trans hdo.symm)
    · intro i
      rcases hcover i with hi | hi | hi | hi
      · exact Or.inl hi
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr (Or.inr hi))
      · exact Or.inr (Or.inr (Or.inl hi))
  · exact ⟨c, d, hc.1.symm, hd.1.symm, hc.2.symm, hd.2.symm, hcd, hdo, hcover⟩

/-- The explicit high-width allocation. Its last branch is the fourth row,
as certified by the four-role cover in the proof below. -/
def thresholdBankAllocation (a b c : Agent) (P Q R : Finset Good)
    (e h : Good) : Agent → Finset Good :=
  fun i => if i = a then P else if i = b then Q else if i = c then {e}
    else insert h R

/-- Complete the high-width two-distinct-sponsor layout. Both banks' actual
heads must be floor-capped; the remaining at-most-one pure good pads h.
This is the physical allocation in the d=6/7 distinct-minimizer paragraph. -/
theorem complete_of_distinct_large_banks
    {v : Valuation} {e h : Good} {o : Agent} {f : Agent → ℝ}
    (ctx : AsymmetricContext v e h o f)
    {a b : Agent} {P Q : Finset Good}
    (hb : PaidBanks v f (thresholdResidue e h) a b P Q)
    (hab : a ≠ b) (hlarge : 6 ≤ P.card + Q.card)
    (hPheads : ∀ i, HeadBound v i P (f i))
    (hQheads : ∀ i, HeadBound v i Q (f i)) : HasCompleteEFX v := by
  classical
  obtain ⟨c, d, hac, had, hbc, hbd, hcd, hdo, hcover⟩ :=
    exists_threshold_reserve_roles a b o hab
  let L := thresholdResidue e h
  let R := L \ (P ∪ Q)
  let X := thresholdBankAllocation a b c P Q R e h
  have hXa : X a = P := by simp [X, thresholdBankAllocation]
  have hXb : X b = Q := by simp [X, thresholdBankAllocation, hab.symm]
  have hXc : X c = {e} := by
    simp [X, thresholdBankAllocation, hac.symm, hbc.symm]
  have hXd : X d = insert h R := by
    simp [X, thresholdBankAllocation, had.symm, hbd.symm, hcd.symm]
  have hPQ := hb.2.2.1
  have hPU : P ∪ Q ⊆ L := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hb.1 hx
    · exact hb.2.1 hx
  have hRcard : R.card ≤ 1 := by
    have hcard : R.card = 7 - (P.card + Q.card) := by
      dsimp [R]
      rw [Finset.card_sdiff_of_subset hPU, Finset.card_union_of_disjoint hPQ]
      exact congrArg (fun n => n - (P.card + Q.card)) (thresholdResidue_card ctx.distinct)
    omega
  have hPL (g : Good) (hg : g ∈ P) : g ≠ e ∧ g ≠ h :=
    (mem_thresholdResidue e h g).mp (hb.1 hg)
  have hQL (g : Good) (hg : g ∈ Q) : g ≠ e ∧ g ≠ h :=
    (mem_thresholdResidue e h g).mp (hb.2.1 hg)
  have hRL (g : Good) (hg : g ∈ R) : g ≠ e ∧ g ≠ h :=
    (mem_thresholdResidue e h g).mp (Finset.mem_sdiff.mp hg).1
  have heP : e ∉ P := fun hg => (hPL e hg).1 rfl
  have hhP : h ∉ P := fun hg => (hPL h hg).2 rfl
  have heQ : e ∉ Q := fun hg => (hQL e hg).1 rfl
  have hhQ : h ∉ Q := fun hg => (hQL h hg).2 rfl
  have heR : e ∉ R := fun hg => (hRL e hg).1 rfl
  have hhR : h ∉ R := fun hg => (hRL h hg).2 rfl
  have hPR : Disjoint P R := by
    apply Finset.disjoint_left.mpr
    intro g hg hgr
    exact (Finset.mem_sdiff.mp hgr).2 (Finset.mem_union.mpr (Or.inl hg))
  have hQR : Disjoint Q R := by
    apply Finset.disjoint_left.mpr
    intro g hg hgr
    exact (Finset.mem_sdiff.mp hgr).2 (Finset.mem_union.mpr (Or.inr hg))
  have hPH : Disjoint P (insert h R) := by
    apply Finset.disjoint_left.mpr
    intro g hg hgr
    rcases Finset.mem_insert.mp hgr with hgh | hgr
    · exact hhP (hgh ▸ hg)
    · exact Finset.disjoint_left.mp hPR hg hgr
  have hQH : Disjoint Q (insert h R) := by
    apply Finset.disjoint_left.mpr
    intro g hg hgr
    rcases Finset.mem_insert.mp hgr with hgh | hgr
    · exact hhQ (hgh ▸ hg)
    · exact Finset.disjoint_left.mp hQR hg hgr
  have hPE : Disjoint P ({e} : Finset Good) := by simpa using heP
  have hQE : Disjoint Q ({e} : Finset Good) := by simpa using heQ
  have hEH : Disjoint ({e} : Finset Good) (insert h R) := by
    simp [ctx.distinct, heR]
  have hdisjoint : ∀ i j : Agent, i ≠ j → Disjoint (X i) (X j) := by
    intro i j hij
    rcases hcover i with rfl | rfl | rfl | rfl <;>
      rcases hcover j with rfl | rfl | rfl | rfl <;>
      simp_all only [hXa, hXb, hXc, hXd, ne_eq, not_true_eq_false,
        hPQ, hPQ.symm, hPE, hPE.symm, hPH, hPH.symm,
        hQE, hQE.symm, hQH, hQH.symm, hEH, hEH.symm]
  have howner : ∀ g : Good, ∃ i : Agent, g ∈ X i := by
    intro g
    by_cases hge : g = e
    · exact ⟨c, by simp [hXc, hge]⟩
    by_cases hgh : g = h
    · exact ⟨d, by simp [hXd, hgh]⟩
    by_cases hgP : g ∈ P
    · exact ⟨a, by simpa [hXa] using hgP⟩
    by_cases hgQ : g ∈ Q
    · exact ⟨b, by simpa [hXb] using hgQ⟩
    have hgR : g ∈ R := by
      simp [R, L, thresholdResidue, hge, hgh, hgP, hgQ]
    exact ⟨d, by simp [hXd, hgR]⟩
  have hcomplete : Complete X := by
    intro g
    obtain ⟨i, hi⟩ := howner g
    refine ⟨i, hi, ?_⟩
    intro j hj
    by_contra hji
    exact Finset.disjoint_left.mp (hdisjoint j i hji) hj hi
  have hfloor : ∀ i : Agent, f i ≤ value v i (X i) := by
    intro i
    rcases hcover i with hi | hi | hi | hi
    · subst i
      simpa [hXa] using (show f a < value v a P from hb.2.2.2.1).le
    · subst i
      simpa [hXb] using (show f b < value v b Q from hb.2.2.2.2).le
    · subst i
      simpa [hXc, value] using ctx.floor_below_e c
    · subst i
      rw [hXd, value_insert v d h R hhR, ctx.majority d hdo]
      linarith [value_nonnegative v ctx.nonnegative d R]
  have hHcard : (insert h R).card ≤ 2 := by
    rw [Finset.card_insert_of_notMem hhR]
    omega
  have heH : e ∉ insert h R := by simp [ctx.distinct, heR]
  have hheads : ∀ i j : Agent, HeadBound v i (X j) (f i) := by
    intro i j
    rcases hcover j with rfl | rfl | rfl | rfl
    · simpa [hXa] using hPheads i
    · simpa [hXb] using hQheads i
    · rw [hXc]
      intro g hg
      have hge : g = e := Finset.mem_singleton.mp hg
      subst g
      simpa using threshold_floor_nonnegative ctx i
    · rw [hXd]
      exact threshold_small_head ctx i (insert h R) heH hHcard
  refine ⟨X, hcomplete, ?_⟩
  intro i j g hg
  exact (hheads i j g hg).trans (hfloor i)

/-- The distinct-sponsor d=6/7 sector of the master is discharged without
assuming the master. All weak/zero physical head comparisons come from
minimumPaidWidth_heads. -/
theorem minimumPaidWidth_distinct_high_complete
    {v : Valuation} {e h : Good} {o : Agent} {f : Agent → ℝ}
    (ctx : AsymmetricContext v e h o f) {d : ℕ}
    (hm : MinimumPaidWidth v f (thresholdResidue e h) d)
    {a b : Agent} {P Q : Finset Good}
    (hb : PaidBanks v f (thresholdResidue e h) a b P Q)
    (hw : P.card + Q.card = d) (hab : a ≠ b) (hd : 6 ≤ d) :
    HasCompleteEFX v := by
  obtain ⟨hp, hq⟩ := minimumPaidWidth_heads hm hb hw
  exact complete_of_distinct_large_banks ctx hb hab (by omega) hp hq


/-- Exact remaining d=infinity sector: there are no disjoint strict paid
packets, with same-row packets included in this exclusion. -/
def NoBanksThresholdCase : Prop :=
  ∀ (v : Valuation) (e h : Good) (o : Agent) (f : Agent → ℝ),
    AsymmetricContext v e h o f →
    (¬ ∃ a b P Q, PaidBanks v f (thresholdResidue e h) a b P Q) →
    HasCompleteEFX v

/-- Exact remaining same-sponsor-minimum sector at a specified finite width.
This proposition records a theorem obligation, not a proof of the sector. -/
def SameSponsorThresholdCase (d : ℕ) : Prop :=
  ∀ (v : Valuation) (e h : Good) (o : Agent) (f : Agent → ℝ),
    AsymmetricContext v e h o f →
    MinimumPaidWidth v f (thresholdResidue e h) d →
    (∀ a b P Q, PaidBanks v f (thresholdResidue e h) a b P Q →
      P.card + Q.card = d → a = b) →
    HasCompleteEFX v

/-- The remaining scalar/crop obligations are isolated by their exact sector.
The distinct-sponsor high-width branch is proved above and needs no callback. -/
theorem threshold_master_of_remaining_cases
    (noBanks : NoBanksThresholdCase)
    (sameFour : SameSponsorThresholdCase 4)
    (sameFive : SameSponsorThresholdCase 5)
    (sameSix : SameSponsorThresholdCase 6)
    (sameSeven : SameSponsorThresholdCase 7) :
    AsymmetricThresholdMaster := by
  intro v e h o f ctx hsmall
  by_cases hex : ∃ a b P Q, PaidBanks v f (thresholdResidue e h) a b P Q
  · obtain ⟨d, hm⟩ := exists_minimumPaidWidth hex
    obtain ⟨hlo, hhi⟩ := minimumPaidWidth_bounds ctx hm
    by_cases hd4 : d = 4
    · subst d
      exact sameFour v e h o f ctx hm (hsmall 4 (Or.inl rfl) hm)
    by_cases hd5 : d = 5
    · subst d
      exact sameFive v e h o f ctx hm (hsmall 5 (Or.inr rfl) hm)
    have hlarge : 6 ≤ d := by omega
    by_cases hdist : ∃ a b P Q,
        PaidBanks v f (thresholdResidue e h) a b P Q ∧
          P.card + Q.card = d ∧ a ≠ b
    · obtain ⟨a, b, P, Q, hb, hw, hab⟩ := hdist
      exact minimumPaidWidth_distinct_high_complete ctx hm hb hw hab hlarge
    · have hsame : ∀ a b P Q,
          PaidBanks v f (thresholdResidue e h) a b P Q →
          P.card + Q.card = d → a = b := by
        intro a b P Q hb hw
        by_contra hab
        exact hdist ⟨a, b, P, Q, hb, hw, hab⟩
      have hd : d = 6 ∨ d = 7 := by omega
      rcases hd with hd | hd
      · subst d
        exact sameSix v e h o f ctx hm hsame
      · subst d
        exact sameSeven v e h o f ctx hm hsame
  · exact noBanks v e h o f ctx hex

end Pro4AllShared
