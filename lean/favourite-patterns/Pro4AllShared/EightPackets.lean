import Pro4AllShared.EightMaximum
import Pro4AllShared.SevenAugmentation

/-!
# Exact packet portals for the maximal-eight cash recuts

The complete portals below include all physical deletion cases. The scalar
chooser needs a local floor only to pay exposed atoms in the retained pair.
No strict positivity of any physical good is used.
-/

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

theorem localFloor_below_common {v : Valuation} {e : Good} {f : Agent → ℝ}
    (he : ∀ i, Favorite v i e) (hf : IsLocalFloor v e f) (i : Agent) :
    f i ≤ v i e := by
  obtain ⟨p,hpe,hp⟩ := (hf i).1
  rw [← hp]
  exact he i p

/-- Any fully e-funded seven is already a complete-allocation portal through
the checkpoint's independent four-paid-pair theorem. -/
theorem all_e_seven_complete
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r : Agent} {F : Finset Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e)
    (h7 : LocalSeven v e f X r F)
    (hpay : ∀ i, v i e ≤ value v i (X i)) : HasCompleteEFX v := by
  apply local_seven_bare_source_complete hn he h7
  intro i hi
  have hi' : value v i (X i) < v i e := by
    simpa [StrictWholeEnvy, h7.bare, value] using hi
  exact (not_lt_of_ge (hpay i)) hi'

/-- Any fully e-funded eight completes by putting its actual free good at e. -/
theorem all_e_eight_complete
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t : Agent} {x : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e)
    (h8 : LocalEight v e f X r t x)
    (hpay : ∀ i, v i e ≤ value v i (X i)) : HasCompleteEFX v := by
  apply local_eight_bare_source_complete hn he h8
  intro i hi
  have hi' : value v i (X i) < v i e := by
    simpa [StrictWholeEnvy, h8.bare, value] using hi
  exact (not_lt_of_ge (hpay i)) hi'

/-- A seven recut can be checked from physical inventory and native e
payments alone. Its only exposed nonzero heads are single pure atoms. -/
theorem all_e_seven_of_inventory
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r : Agent} {F : Finset Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e)
    (hf : IsLocalFloor v e f)
    (inv : PartialInventory X F) (hc : F.card = 2)
    (bare : X r = {e}) (sizes : ∀ i, i ≠ r → (X i).card = 2)
    (hpay : ∀ i, v i e ≤ value v i (X i)) : HasCompleteEFX v := by
  have h7 := local_seven_of_pairs hn hf inv hc bare sizes
    (fun i => (localFloor_below_common he hf i).trans (hpay i))
  exact all_e_seven_complete hn he h7 hpay

/-- Literal outside heads suffice; self-deletions follow from nonnegativity. -/
theorem literalEFX_of_external_heads
    {v : Valuation} {X : Agent → Finset Good} (hn : Nonnegative v)
    (h : ∀ i j, i ≠ j → HeadBound v i (X j) (value v i (X i))) :
    LiteralEFX v X := by
  intro i j g hg
  by_cases hij : i = j
  · subst j
    exact value_erase_le v hn i (X i) g hg
  · exact h i j hij g hg

theorem headBound_mono_budget
    {v : Valuation} {i : Agent} {S : Finset Good} {b c : ℝ}
    (h : HeadBound v i S b) (hbc : b ≤ c) : HeadBound v i S c :=
  fun g hg => (h g hg).trans hbc

theorem headBound_of_whole
    {v : Valuation} (hn : Nonnegative v) (i : Agent)
    {S : Finset Good} {b : ℝ} (h : value v i S ≤ b) : HeadBound v i S b :=
  fun g hg => (value_erase_le v hn i S g hg).trans h

/-- An arbitrary physical partition into a retained pure pair, bare e, and
two scalar packets. The last row chooses the greater whole packet. -/
theorem two_packet_whole_chooser_complete
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    (hn : Nonnegative v) (hf : IsLocalFloor v e f)
    {a b c d : Agent}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {Q S T : Finset Good}
    (hcS : Complete (fun i => if i = a then Q else if i = b then {e}
      else if i = c then S else T))
    (hcT : Complete (fun i => if i = a then Q else if i = b then {e}
      else if i = c then T else S))
    (heQ : e ∉ Q) (hQcard : Q.card ≤ 2)
    (haFloor : f a ≤ value v a Q) (hbFloor : f b ≤ v b e)
    (hcFloorS : f c ≤ value v c S) (hcFloorT : f c ≤ value v c T)
    (hdFloor : f d ≤ max (value v d S) (value v d T))
    (haS : HeadBound v a S (value v a Q))
    (haT : HeadBound v a T (value v a Q))
    (hbS : HeadBound v b S (v b e))
    (hbT : HeadBound v b T (v b e))
    (hcST : HeadBound v c T (value v c S))
    (hcTS : HeadBound v c S (value v c T)) : HasCompleteEFX v := by
  classical
  have cover := four_rows_cover a b c d hab hac had hbc hbd hcd
  have hQ (i : Agent) : HeadBound v i Q (f i) :=
    pure_pair_head_le_local hn hf i Q heQ hQcard
  have make (U V : Finset Good)
      (hcomp : Complete (fun i => if i = a then Q else if i = b then {e}
        else if i = c then U else V))
      (hfc : f c ≤ value v c U) (hfd : f d ≤ value v d V)
      (haU : HeadBound v a U (value v a Q))
      (haV : HeadBound v a V (value v a Q))
      (hbU : HeadBound v b U (v b e))
      (hbV : HeadBound v b V (v b e))
      (hcUV : HeadBound v c V (value v c U))
      (hdVU : HeadBound v d U (value v d V)) : HasCompleteEFX v := by
    let X : Agent → Finset Good := fun i =>
      if i = a then Q else if i = b then {e} else if i = c then U else V
    have hXa : X a = Q := by simp [X]
    have hXb : X b = {e} := by simp [X, hab.symm]
    have hXc : X c = U := by simp [X, hac.symm, hbc.symm]
    have hXd : X d = V := by simp [X, had.symm, hbd.symm, hcd.symm]
    have hfloor : ∀ i, f i ≤ value v i (X i) := by
      intro i
      rcases cover i with rfl | rfl | rfl | rfl
      · simpa [hXa] using haFloor
      · simpa [hXb, value] using hbFloor
      · simpa [hXc] using hfc
      · simpa [hXd] using hfd
    refine ⟨X,hcomp,literalEFX_of_external_heads hn ?_⟩
    intro i j hij
    rcases cover j with rfl | rfl | rfl | rfl
    · rw [hXa]
      exact headBound_mono_budget (hQ i) (hfloor i)
    · rw [hXb]
      intro g hg
      have hge : g = e := Finset.mem_singleton.mp hg
      subst g
      simpa using value_nonnegative v hn i (X i)
    · rw [hXc]
      rcases cover i with rfl | rfl | rfl | rfl
      · simpa [hXa] using haU
      · simpa [hXb, value] using hbU
      · exact False.elim (hij rfl)
      · simpa [hXd] using hdVU
    · rw [hXd]
      rcases cover i with rfl | rfl | rfl | rfl
      · simpa [hXa] using haV
      · simpa [hXb, value] using hbV
      · simpa [hXc] using hcUV
      · exact False.elim (hij rfl)
  rcases le_total (value v d S) (value v d T) with hST | hTS
  · exact make S T hcS hcFloorS (by simpa [max_eq_right hST] using hdFloor)
      haS haT hbS hbT hcST (headBound_of_whole hn d hST)
  · exact make T S hcT hcFloorT (by simpa [max_eq_left hTS] using hdFloor)
      haT haS hbT hbS hcTS (headBound_of_whole hn d hTS)


/-- Only the genuine triple has a nonatom external head in an e-funded
eight. All other deletion checks are covered by the original local floor. -/
theorem all_e_eight_of_triple_caps
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t : Agent} {x : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e)
    (hf : IsLocalFloor v e f)
    (inv : PartialInventory X {x}) (bare : X r = {e})
    (htr : t ≠ r) (sizes : ∀ i, i ≠ r → (X i).card = if i = t then 3 else 2)
    (hpay : ∀ i, v i e ≤ value v i (X i))
    (hcaps : ∀ i, i ≠ t → HeadBound v i (X t) (v i e)) :
    HasCompleteEFX v := by
  have floor : ∀ i, f i ≤ value v i (X i) :=
    fun i => (localFloor_below_common he hf i).trans (hpay i)
  have hEFX : LiteralEFX v X := by
    apply literalEFX_of_external_heads hn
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
      exact headBound_mono_budget (hcaps i hij) (hpay i)
    · have heX : e ∉ X j := pure_of_bare_inventory inv bare hjr
      have hsz : (X j).card ≤ 2 := by simpa [hjt] using (sizes j hjr).le
      exact headBound_mono_budget (pure_pair_head_le_local hn hf i (X j) heX hsz)
        (floor i)
  exact all_e_eight_complete hn he
    ⟨inv,bare,htr,sizes,floor,hEFX⟩ hpay

/-- Literal actual-budget version of the e-funded eight portal. -/
theorem all_e_eight_of_triple_bills
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t : Agent} {x : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e)
    (hf : IsLocalFloor v e f)
    (inv : PartialInventory X {x}) (bare : X r = {e})
    (htr : t ≠ r) (sizes : ∀ i, i ≠ r → (X i).card = if i = t then 3 else 2)
    (hpay : ∀ i, v i e ≤ value v i (X i))
    (hcaps : ∀ i, i ≠ t → HeadBound v i (X t) (value v i (X i))) :
    HasCompleteEFX v := by
  have floor : ∀ i, f i ≤ value v i (X i) :=
    fun i => (localFloor_below_common he hf i).trans (hpay i)
  have hEFX : LiteralEFX v X := by
    apply literalEFX_of_external_heads hn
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
        (floor i)
  exact all_e_eight_complete hn he
    ⟨inv,bare,htr,sizes,floor,hEFX⟩ hpay


end Pro4AllShared

