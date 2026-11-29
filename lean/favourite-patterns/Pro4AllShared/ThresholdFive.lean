import Pro4AllShared.ThresholdFiveCore
import Pro4AllShared.ThresholdScalar

/-!
# Complete same-sponsor minimum-five threshold case

This follows the marked-cutter, unmarked-six, actual-head-spend, and
second-cutter sequence in the pinned asymmetric threshold master.
UNCHECKED in the required pinned Lean environment.
-/

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

theorem threshold_headBound_of_subset
    {v : Valuation} (hn : Nonnegative v) (i : Agent)
    {S T : Finset Good} {b : ℝ} (hST : S ⊆ T)
    (hT : HeadBound v i T b) : HeadBound v i S b := by
  intro x hx
  have hsub : S.erase x ⊆ T.erase x := by
    intro y hy
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1,
      hST (Finset.mem_of_mem_erase hy)⟩
  exact (value_mono_nonnegative hn i hsub).trans (hT x (hST hx))

theorem threshold_paid_crop_banks
    {v : Valuation} {f : Agent → ℝ} {L S T : Finset Good}
    {a b : Agent} {x : Good}
    (stock : ScalarStock L S T)
    (hS : StrictPaid v f a S) (hT : StrictPaid v f b (T.erase x)) :
    PaidBanks v f L b a (T.erase x) S := by
  refine ⟨?_, stock.left_subset, ?_, hT, hS⟩
  · exact fun y hy => stock.right_subset (Finset.mem_of_mem_erase hy)
  · apply Finset.disjoint_left.mpr
    intro y hy hyS
    exact Finset.disjoint_left.mp stock.disjoint hyS (Finset.mem_of_mem_erase hy)

theorem threshold_crop_width
    {e h x : Good} {S T : Finset Good}
    (heh : e ≠ h) (stock : ScalarStock (thresholdResidue e h) S T)
    (hx : x ∈ T) : (T.erase x).card + S.card = 6 := by
  have hs := threshold_stock_card stock
  rw [thresholdResidue_card heh] at hs
  rw [Finset.card_erase_of_mem hx]
  have ht := Finset.card_pos.mpr ⟨x, hx⟩
  omega

/-- An unmarked row that obtains two native disjoint packets can cut again.
Any charged guard head gives the complete unmarked-six portal; otherwise
the old marked row takes its whole choice between the new scalar sides. -/
theorem same5_unmarked_cutter_complete
    {v : Valuation} {e h : Good} {o A : Agent} {f : Agent → ℝ}
    (ctx : AsymmetricContext v e h o f)
    (hmin : MinimumPaidWidth v f (thresholdResidue e h) 5)
    (hsame : ∀ i j S T, PaidBanks v f (thresholdResidue e h) i j S T →
      S.card + T.card = 5 → i = j)
    (hA : MarkedFive v f (thresholdResidue e h) A)
    {i : Agent} (hiA : i ≠ A) {P Q : Finset Good}
    (hb : PaidBanks v f (thresholdResidue e h) i i P Q) :
    HasCompleteEFX v := by
  classical
  have unmarked (j : Agent) (hj : j ≠ A) :
      ¬ MarkedFive v f (thresholdResidue e h) j := by
    intro hm
    exact hj (markedFive_unique ctx hmin hsame hm hA)
  obtain ⟨S, T, stock, hS, hT, scalar⟩ := threshold_native_scalar ctx.nonnegative hb
  have debt {S T : Finset Good}
      (stock : ScalarStock (thresholdResidue e h) S T)
      (hS : StrictPaid v f i S) (j : Agent) (hji : j ≠ i) (hjA : j ≠ A)
      (hbad : ¬ HeadBound v j T (f j)) : HasCompleteEFX v := by
    obtain ⟨x, hx, hpay⟩ := (not_headBound_iff v j T (f j)).mp hbad
    have banks := threshold_paid_crop_banks stock hS (show StrictPaid v f j (T.erase x) from hpay)
    exact unmarked_six_complete ctx hsame banks
      (threshold_crop_width ctx.distinct stock hx) hji (unmarked j hjA) (unmarked i hiA)
  by_cases hguards : ∀ j, j ≠ i → j ≠ A →
      HeadBound v j S (f j) ∧ HeadBound v j T (f j)
  · exact threshold_scalar_chooser_complete ctx hiA stock scalar hguards
  · have hex : ∃ j, j ≠ i ∧ j ≠ A ∧
        (¬ HeadBound v j S (f j) ∨ ¬ HeadBound v j T (f j)) := by
      by_contra hnone
      apply hguards
      intro j hji hjA
      constructor
      · by_contra hbad
        exact hnone ⟨j, hji, hjA, Or.inl hbad⟩
      · by_contra hbad
        exact hnone ⟨j, hji, hjA, Or.inr hbad⟩
    obtain ⟨j, hji, hjA, hbad⟩ := hex
    rcases hbad with hbad | hbad
    · exact debt stock.symm hT j hji hjA hbad
    · exact debt stock hS j hji hjA hbad

/-- The first actual outside head spend, including both the guard-veto and
the spender-veto continuations. The old cutter receives the actual refund. -/
theorem same5_actual_head_spend_complete
    {v : Valuation} {e h : Good} {o A : Agent} {f : Agent → ℝ}
    (ctx : AsymmetricContext v e h o f)
    (hmin : MinimumPaidWidth v f (thresholdResidue e h) 5)
    (hsame : ∀ i j S T, PaidBanks v f (thresholdResidue e h) i j S T →
      S.card + T.card = 5 → i = j)
    (hA : MarkedFive v f (thresholdResidue e h) A)
    {S T : Finset Good} (stock : ScalarStock (thresholdResidue e h) S T)
    (hS : StrictPaid v f A S) (scalar : ScalarIsEFX v A S T)
    {b : Agent} (hbA : b ≠ A) {x : Good} (hx : x ∈ T)
    (hpaid : StrictPaid v f b (T.erase x)) : HasCompleteEFX v := by
  classical
  let W := T.erase x
  let Y := insert x S
  have hstock : ScalarStock (thresholdResidue e h) Y W := stock.transfer hx
  have width : W.card + S.card = 6 := threshold_crop_width ctx.distinct stock hx
  have unmarked (j : Agent) (hj : j ≠ A) :
      ¬ MarkedFive v f (thresholdResidue e h) j := by
    intro hm
    exact hj (markedFive_unique ctx hmin hsame hm hA)
  have hWcaps : ∀ j, j ≠ A → HeadBound v j W (f j) := by
    intro j hjA u hu
    by_contra hcap
    have hnewpaid : StrictPaid v f j (W.erase u) := lt_of_not_ge hcap
    have hsub : W.erase u ⊆ thresholdResidue e h := by
      intro z hz
      exact stock.right_subset (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))
    have hd : Disjoint (W.erase u) S := by
      apply Finset.disjoint_left.mpr
      intro z hz hzS
      exact Finset.disjoint_left.mp stock.disjoint hzS
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))
    have hc : (W.erase u).card + S.card = 5 := by
      rw [Finset.card_erase_of_mem hu]
      have hwpos := Finset.card_pos.mpr ⟨u, hu⟩
      omega
    exact hjA (hsame j A (W.erase u) S
      ⟨hsub, stock.left_subset, hd, hnewpaid, hS⟩ hc)
  have hAcap : HeadBound v A W (value v A Y) := by
    have hhead : HeadBound v A W (value v A S) :=
      threshold_headBound_of_subset ctx.nonnegative A
        (fun z hz => Finset.mem_of_mem_erase hz) scalar.2
    have hmono : value v A S ≤ value v A Y :=
      value_mono_nonnegative ctx.nonnegative A (Finset.subset_insert x S)
    exact fun u hu => (hhead u hu).trans hmono
  by_cases guardsY : ∀ j, j ≠ A → j ≠ b → HeadBound v j Y (f j)
  · have guards : ∀ j, j ≠ A → j ≠ b →
        HeadBound v j Y (f j) ∧ HeadBound v j W (f j) :=
      fun j hjA hjb => ⟨guardsY j hjA hjb, hWcaps j hjA⟩
    by_cases hbills : HeadBound v b Y (value v b W)
    · exact threshold_two_active_complete ctx hbA.symm hstock hAcap hbills guards
    · obtain ⟨u, hu, hdebt⟩ := (not_headBound_iff v b Y (value v b W)).mp hbills
      have hnewpaid : StrictPaid v f b (Y.erase u) :=
        lt_trans (show f b < value v b W from hpaid) hdebt
      have hnewbanks := threshold_paid_crop_banks hstock.symm hpaid hnewpaid
      exact same5_unmarked_cutter_complete ctx hmin hsame hA hbA hnewbanks
  · have hex : ∃ j, j ≠ A ∧ j ≠ b ∧ ¬ HeadBound v j Y (f j) := by
      by_contra hnone
      apply guardsY
      intro j hjA hjb
      by_contra hbad
      exact hnone ⟨j, hjA, hjb, hbad⟩
    obtain ⟨j, hjA, hjb, hbad⟩ := hex
    obtain ⟨u, hu, hdebt⟩ := (not_headBound_iff v j Y (f j)).mp hbad
    have hnewbanks := threshold_paid_crop_banks hstock.symm hpaid
      (show StrictPaid v f j (Y.erase u) from hdebt)
    exact unmarked_six_complete ctx hsame hnewbanks
      (threshold_crop_width ctx.distinct hstock.symm hu) hjb
      (unmarked j hjA) (unmarked b hbA)

/-- Full same-sponsor-only minimum-five case of the pinned master.
No remaining case callback or alternate three/four-agent theorem is used. -/
theorem same_sponsor_five_complete : SameSponsorThresholdCase 5 := by
  intro v e h o f ctx hmin hsame
  classical
  obtain ⟨A, b, P, Q, hb, hw⟩ := hmin.1
  have hAb : A = b := hsame A b P Q hb hw
  subst b
  have hA : MarkedFive v f (thresholdResidue e h) A := ⟨P, Q, hb, hw⟩
  obtain ⟨S, T, stock, hS, hT, scalar⟩ := threshold_native_scalar ctx.nonnegative hb
  by_cases hcap : ∀ i, i ≠ A → HeadBound v i S (f i) ∧ HeadBound v i T (f i)
  · have hex : ∃ b : Agent, b ≠ A := by
      by_cases hA0 : A = 0
      · subst A
        exact ⟨1, by decide⟩
      · exact ⟨0, Ne.symm hA0⟩
    obtain ⟨b, hbA⟩ := hex
    exact threshold_scalar_chooser_complete ctx hbA.symm stock scalar
      (fun i hiA _ => hcap i hiA)
  · have hex : ∃ i, i ≠ A ∧
        (¬ HeadBound v i S (f i) ∨ ¬ HeadBound v i T (f i)) := by
      by_contra hnone
      apply hcap
      intro i hiA
      constructor
      · by_contra hbad
        exact hnone ⟨i, hiA, Or.inl hbad⟩
      · by_contra hbad
        exact hnone ⟨i, hiA, Or.inr hbad⟩
    obtain ⟨i, hiA, hbad⟩ := hex
    rcases hbad with hbad | hbad
    · obtain ⟨x, hx, hpaid⟩ := (not_headBound_iff v i S (f i)).mp hbad
      exact same5_actual_head_spend_complete ctx hmin hsame hA stock.symm hT
        scalar.symm hiA hx hpaid
    · obtain ⟨x, hx, hpaid⟩ := (not_headBound_iff v i T (f i)).mp hbad
      exact same5_actual_head_spend_complete ctx hmin hsame hA stock hS
        scalar hiA hx hpaid

end Pro4AllShared
