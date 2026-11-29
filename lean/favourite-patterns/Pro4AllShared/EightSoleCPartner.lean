import Pro4AllShared.EightSoleCCash
import Pro4AllShared.StaticPhysicalProof

/-!
# Exact D-width partner layouts

The two layouts exchange the actual three-head E and its actual omitted
partner Y. Only the stated literal Y heads at C and D are needed.
Those bounds are discharged for omitted b, and routed to the exact omitted
q fee in the next module. UNCHECKED SOURCE.
-/

set_option maxHeartbeats 0
set_option linter.unusedTactic false

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

theorem sole_c_D_partner_complete
    {v : Valuation} {f : Agent → ℝ} {w : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f)
    (hm : EightMaximum v 0 f safeOld 2 0 8)
    (pr : SoleCMixedVetoPrices v) (facts : SoleCMixedFacts v)
    (hw : w = 5 ∨ w = 7)
    (hpaid : value v 3 {6,2} < value v 3 (soleCF.erase w))
    (hCY : HeadBound v 2 (insert w ({1,8} : Finset Good)) (value v 2 {6,2}))
    (hDY : HeadBound v 3 (insert w ({1,8} : Finset Good)) (value v 3 {6,2})) :
    HasCompleteEFX v := by
  classical
  by_contra hNo
  let E := soleCF.erase w
  let Y := insert w ({1,8} : Finset Good)
  have hwF : w ∈ soleCF := by rcases hw with rfl | rfl <;> decide
  have hEF : E ⊆ soleCF := Finset.erase_subset _ _
  have hE3 : E.card = 3 := by
    dsimp [E]
    rw [Finset.card_erase_of_mem hwF]
    decide
  have hY3 : Y.card = 3 := by rcases hw with rfl | rfl <;> decide
  have aE : HeadBound v 0 E (v 0 0) :=
    subset_pair_cap_triple_heads facts.pairsA hEF hE3
  have bE : HeadBound v 1 E (v 1 0) :=
    subset_pair_cap_triple_heads facts.pairsB hEF hE3
  have cE : HeadBound v 2 E (v 2 1 + v 2 8) :=
    subset_pair_cap_triple_heads facts.pairsC hEF hE3
  have dE : HeadBound v 3 E (value v 3 {6,2}) := by
    simpa [value] using subset_pair_cap_triple_heads facts.pairsD hEF hE3
  have cR : v 2 0 ≤ value v 2 ({6,2} : Finset Good) := by
    have h1 := pr.c_unsafe
    have h2 := pr.c_veto
    norm_num [value] <;> linarith
  have cVR : v 2 1 + v 2 8 ≤ value v 2 ({6,2} : Finset Good) := by
    simpa [value] using pr.c_veto.le
  have dR : v 3 0 ≤ value v 3 ({6,2} : Finset Good) := by
    have h1 := facts.d_a_p
    have h2 := pr.d_fee
    have h3 := pr.d_funded
    (try norm_num [value] at h2) <;> (try norm_num [value] at h3) <;> norm_num [value]
    linarith
  have dEfund : v 3 0 ≤ value v 3 E := dR.trans hpaid.le
  have bY : HeadBound v 1 Y (v 1 0) := by
    intro g hg
    by_contra! hbad
    let Z := Y.erase g
    let X : Agent → Finset Good := ![{0},Z,{6,2},E]
    have hZ2 : Z.card = 2 := by
      dsimp [Z]
      rw [Finset.card_erase_of_mem hg, hY3]
    have hd : ∀ i j, i ≠ j → Disjoint (X i) (X j) := by
      rcases hw with rfl | rfl <;> fin_cases g <;>
        norm_num [Y] at hg <;> decide
    have hsz : ∀ i, i ≠ (0 : Agent) → (X i).card = if i = 3 then 3 else 2 := by
      intro i hi
      fin_cases i <;> (try norm_num [X, hE3, hZ2] at hi) <;> norm_num [X, hE3, hZ2]
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (r := 0) (t := 3) hn he hf
      hd (by rfl) (by decide) hsz
    · intro i
      fin_cases i
      · simp [X, value]
      · exact hbad.le
      · exact cR
      · exact dEfund
    · intro i hi
      fin_cases i
      · simpa [X, value] using aE
      · exact headBound_mono_budget bE hbad.le
      · exact headBound_mono_budget cE cVR
      · exact False.elim (hi rfl)
  have aVY : v 0 1 + v 0 8 ≤ value v 0 Y := by
    calc
      v 0 1 + v 0 8 = value v 0 ({1,8} : Finset Good) := by norm_num [value]
      _ ≤ value v 0 Y := value_mono_nonnegative hn 0 (Finset.subset_insert w {1,8})
  have aR1 : v 0 6 ≤ value v 0 Y := by
    have h1 := facts.a_as
    have h2 := pr.a_funded
    have h3 := pr.a_refunds.1
    norm_num [value] at h2
    linarith
  have aR2 : v 0 2 ≤ value v 0 Y := by
    have h1 := pr.a_refunds.1
    have h2 := hn 0 1
    linarith
  have cVY : v 2 1 + v 2 8 ≤ value v 2 Y := by
    have h := value_mono_nonnegative hn 2 (Finset.subset_insert w ({1,8} : Finset Good))
    simpa [value] using h
  have cYfund : v 2 0 ≤ value v 2 Y := pr.c_unsafe.le.trans cVY
  by_cases hAYE : HeadBound v 0 E (value v 0 Y)
  · apply hNo
    let X : Agent → Finset Good := ![Y,{0},{6,2},E]
    refine ⟨X, ?_, literalEFX_of_external_heads hn ?_⟩
    · rcases hw with rfl | rfl <;> (unfold X; static_nine_complete)
    · intro i j hij
      fin_cases j
      · fin_cases i
        · exact False.elim (hij rfl)
        · simpa [X, value] using bY
        · exact hCY
        · exact headBound_mono_budget hDY hpaid.le
      · change HeadBound v i {0} (value v i (X i))
        intro g hg
        have hg0 : g = 0 := Finset.mem_singleton.mp hg
        subst g
        simpa using value_nonnegative v hn i (X i)
      · fin_cases i
        · exact physical_pair_head_bound 0 (by decide) aR1 aR2
        · simpa [X, value] using physical_pair_head_bound 1 (by decide) (he 1 6) (he 1 2)
        · exact False.elim (hij rfl)
        · exact physical_pair_head_bound 3 (by decide)
            ((he 3 6).trans dEfund) ((he 3 2).trans dEfund)
      · fin_cases i
        · exact hAYE
        · simpa [X, value] using bE
        · exact headBound_mono_budget cE cVR
        · exact False.elim (hij rfl)
  · obtain ⟨g,hg,hdebt⟩ := (not_headBound_iff v 0 E (value v 0 Y)).mp hAYE
    have hYE : value v 0 Y ≤ value v 0 E :=
      hdebt.le.trans (value_erase_le v hn 0 E g hg)
    apply hNo
    let X : Agent → Finset Good := ![E,{0},Y,{6,2}]
    refine ⟨X, ?_, literalEFX_of_external_heads hn ?_⟩
    · rcases hw with rfl | rfl <;> (unfold X; static_nine_complete)
    · intro i j hij
      fin_cases j
      · fin_cases i
        · exact False.elim (hij rfl)
        · simpa [X, value] using bE
        · exact headBound_mono_budget cE cVY
        · exact dE
      · change HeadBound v i {0} (value v i (X i))
        intro a ha
        have ha0 : a = 0 := Finset.mem_singleton.mp ha
        subst a
        simpa using value_nonnegative v hn i (X i)
      · fin_cases i
        · exact headBound_of_whole hn 0 hYE
        · simpa [X, value] using bY
        · exact False.elim (hij rfl)
        · exact hDY
      · fin_cases i
        · exact physical_pair_head_bound 0 (by decide) (aR1.trans hYE) (aR2.trans hYE)
        · simpa [X, value] using physical_pair_head_bound 1 (by decide) (he 1 6) (he 1 2)
        · exact physical_pair_head_bound 2 (by decide)
            ((he 2 6).trans cYfund) ((he 2 2).trans cYfund)
        · exact False.elim (hij rfl)

end Pro4AllShared

