import Pro4AllShared.EightSafePrices
import Pro4AllShared.EightSafeTwoDominantPairs

/-! Direct refund path: D's actual retaining q is at least the charged
retaining T atom a at its original prices. Give A the whole old T with a
low C-pad, B the bare e, C its p with the dearer of x and s, and D:d+q.
No strict-positive prices or favorable tie selection at other rows. -/
namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

private theorem direct_c_paid_whole_crop
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (hf : IsLocalFloor v 0 f)
    (hm : EightMaximum v 0 f safeOld 2 0 8) (hmix : SafeMixed v)
    (hAC : value v 0 ({1,2,3} : Finset Good) < v 0 0)
    (m : Good) (hmT : m ∈ ({1,2,3} : Finset Good)) :
    value v 2 (insert 8 (({1,2,3} : Finset Good).erase m)) ≤ v 2 0 := by
  by_contra! hbad
  let U := insert 8 (({1,2,3} : Finset Good).erase m)
  let Y : Agent → Finset Good := ![{0},{4,5},U,{6,7}]
  have hmono : ∀ i, value v i (safeOld i) ≤ value v i (Y i) := by
    intro i
    fin_cases i
    · simpa [Y, safeOld, value] using hAC.le
    · simp [Y, safeOld]
    · simpa [Y, safeOld, value, U] using hbad.le
    · simp [Y, safeOld]
  have hdis : ∀ i j, i ≠ j → Disjoint (Y i) (Y j) := by
    fin_cases m <;> norm_num at hmT <;> decide
  have hsizes : ∀ i, i ≠ (0 : Agent) → (Y i).card = if i = 2 then 3 else 2 := by
    fin_cases m <;> norm_num at hmT <;> decide
  obtain ⟨x, hY⟩ := safe_recut_replacement_eight hn hf hm hmix hmT
    hdis (r := 0) (t := 2) (by rfl) (by decide) hsizes (by rfl) hmono
  apply hm.no_strict_receipt_improvement hY hmono
  · intro i heq
    fin_cases i
    · have hne := ne_of_lt hAC
      exact False.elim (hne (by simpa [Y, safeOld, value] using heq))
    · simp [Y, safeOld]
    · fin_cases m <;> norm_num at hmT <;> decide
    · simp [Y, safeOld]
  · exact ⟨0, by simpa [Y, safeOld, value] using hAC⟩

private theorem pair_le_of_triple_heads
    {v : Valuation} {i : Agent} {U : Finset Good} {k : ℝ}
    (hn : Nonnegative v) (hU : U.card = 4)
    (h : HeadBound v i U k) :
    ∀ S ⊆ U, S.card = 2 → value v i S ≤ k := by
  intro S hS hc
  have hex : ∃ g ∈ U, g ∉ S := by
    by_contra! hn
    have hle := Finset.card_le_card (show U ⊆ S from hn)
    omega
  obtain ⟨g,hg,hng⟩ := hex
  exact le_trans (value_mono_nonnegative hn i
    (by intro a ha; exact Finset.mem_erase.mpr ⟨fun heq => hng (heq ▸ ha), hS ha⟩)) (h g hg)

private theorem direct_native_q_quartet
    {v : Valuation} {f : Agent → ℝ} {U C D : Finset Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f)
    (huc : Disjoint U C) (hud : Disjoint U D) (hcd : Disjoint C D)
    (hu0 : Disjoint U {0}) (hc0 : Disjoint C {0}) (hd0 : Disjoint D {0})
    (hUcard : U.card = 4) (hCc : C.card = 2) (hDc : D.card = 2)
    (hComplete : Complete (![U,{0},C,D] : Agent → Finset Good))
    (hAF : f 0 ≤ value v 0 U)
    (hCF : v 2 0 ≤ value v 2 C) (hDF : v 3 0 ≤ value v 3 D)
    (hCH : HeadBound v 2 U (value v 2 C))
    (hDH : HeadBound v 3 U (value v 3 D)) : HasCompleteEFX v := by
  classical
  by_contra hNo
  let Y : Agent → Finset Good := ![U,{0},C,D]
  have hfloor : ∀ i, f i ≤ value v i (Y i) := by
    intro i
    fin_cases i
    · exact hAF
    · simpa [Y, value] using localFloor_below_common he hf 1
    · exact (localFloor_below_common he hf 2).trans hCF
    · exact (localFloor_below_common he hf 3).trans hDF
  have hpairC := pair_le_of_triple_heads hn hUcard hCH
  have hpairD := pair_le_of_triple_heads hn hUcard hDH
  have hBH : HeadBound v 1 U (v 1 0) := by
    intro g hg
    apply le_of_lt (safe_two_dominant_pairs_three hn he hf huc hud hcd hu0 hc0 hd0
      hCc hDc hCF hDF hpairC hpairD hNo 1 (Or.inr rfl)
      (U.erase g) (Finset.erase_subset g U) (by rw [Finset.card_erase_of_mem hg, hUcard]))
  apply hNo
  refine ⟨Y,hComplete, literalEFX_of_external_heads hn ?_⟩
  intro i j hij
  fin_cases j
  · fin_cases i
    · exact False.elim (hij rfl)
    · simpa [Y, value] using hBH
    · exact hCH
    · exact hDH
  · intro g hg
    have h : g = 0 := by simpa [Y] using hg
    subst g
    simpa [Y, value] using value_nonnegative v hn i (Y i)
  · exact headBound_mono_budget
      (pure_pair_head_le_local hn hf i C (by simpa [Finset.disjoint_singleton_right] using hc0)
        hCc.le) (hfloor i)
  · exact headBound_mono_budget
      (pure_pair_head_le_local hn hf i D (by simpa [Finset.disjoint_singleton_right] using hd0)
        hDc.le) (hfloor i)

macro "direct_q_static_complete" : tactic => `(tactic|
  (apply complete_of_disjoint_cover (by decide)
   intro g
   fin_cases g <;> first
   | exact ⟨0, by decide⟩
   | exact ⟨1, by decide⟩
   | exact ⟨2, by decide⟩
   | exact ⟨3, by decide⟩))

theorem safe_two_direct_nonsource_native_q_quote
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (hm : EightMaximum v 0 f safeOld 2 0 8)
    (hT : SeedSource v safeOld 0) (hmix : SafeMixed v)
    (hAC : value v 0 ({1,2,3} : Finset Good) < v 0 0)
    (hCP : v 2 0 < v 2 4 + v 2 8)
    (hDF : v 3 0 ≤ v 3 6 + v 3 7)
    (hDnative : ∀ g : Good, g ≠ 0 → v 3 g ≤ v 3 6)
    (hRlow : value v 3 ({2,3,8} : Finset Good) < v 3 6)
    (hZlow : value v 3 ({4,5,1} : Finset Good) < v 3 6)
    (hCharge : v 3 6 + v 3 7 < v 3 2 + v 3 5)
    (hGate : (v 2 7 ≤ v 2 8) → v 3 2 + v 3 1 + v 3 7 ≤ v 3 6 + v 3 5) :
    HasCompleteEFX v := by
  have tC := le_of_not_gt (hT 2)
  have tD := le_of_not_gt (hT 3)
  have c13 := direct_c_paid_whole_crop hn hf hm hmix hAC 2 (by decide)
  have c23 := direct_c_paid_whole_crop hn hf hm hmix hAC 1 (by decide)
  have c12 := direct_c_paid_whole_crop hn hf hm hmix hAC 3 (by decide)
  have d1 := hDnative 1 (by decide)
  have d2 := hDnative 2 (by decide)
  have d3 := hDnative 3 (by decide)
  have d5 := hDnative 5 (by decide)
  have h0 := localFloor_below_common he hf 0
  have a0 := hm.state.floor 0
  have z1 := hn 3 1
  have z2 := hn 3 2
  have z3 := hn 3 3
  have z4 := hn 3 4
  have z5 := hn 3 5
  have z7 := hn 3 7
  have z8 := hn 3 8
  norm_num [StrictWholeEnvy, safeOld, value] at tC tD c13 c23 c12 hRlow hZlow a0
  have dq : v 3 3 + v 3 8 + v 3 7 < v 3 5 := by linarith
  have da : v 3 4 + v 3 1 + v 3 7 < v 3 2 := by linarith
  have hDp : v 3 0 ≤ v 3 6 + v 3 5 := by linarith
  by_cases hcs : v 2 7 ≤ v 2 8
  · have hSoft := hGate hcs
    apply direct_native_q_quartet hn he hf
      (U := ({1,2,3,7} : Finset Good)) (C := ({4,8} : Finset Good))
      (D := ({6,5} : Finset Good))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by direct_q_static_complete)
    · have h := hn 0 7
      norm_num [value]
      linarith
    · simpa [value] using hCP.le
    · simpa [value] using hDp
    · intro g hg
      fin_cases g <;> norm_num at hg <;> norm_num [value] <;> linarith
    · intro g hg
      fin_cases g <;> norm_num at hg <;> norm_num [value] <;> linarith
  · have hsc := lt_of_not_ge hcs
    apply direct_native_q_quartet hn he hf
      (U := ({1,2,3,8} : Finset Good)) (C := ({4,7} : Finset Good))
      (D := ({6,5} : Finset Good))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by direct_q_static_complete)
    · have h := hn 0 8
      norm_num [value]
      linarith
    · norm_num [value]
      linarith
    · simpa [value] using hDp
    · intro g hg
      fin_cases g <;> norm_num at hg <;> norm_num [value] <;> linarith
    · intro g hg
      fin_cases g <;> norm_num at hg <;> norm_num [value] <;> linarith

/-- The exact q ≥ a rank forces either possible outstanding D quote. -/
theorem safe_two_direct_nonsource_native_q
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (hm : EightMaximum v 0 f safeOld 2 0 8)
    (hT : SeedSource v safeOld 0) (hmix : SafeMixed v)
    (hAC : value v 0 ({1,2,3} : Finset Good) < v 0 0)
    (hCP : v 2 0 < v 2 4 + v 2 8)
    (hDF : v 3 0 ≤ v 3 6 + v 3 7)
    (hDnative : ∀ g : Good, g ≠ 0 → v 3 g ≤ v 3 6)
    (hRlow : value v 3 ({2,3,8} : Finset Good) < v 3 6)
    (hZlow : value v 3 ({4,5,1} : Finset Good) < v 3 6)
    (hCharge : v 3 6 + v 3 7 < v 3 2 + v 3 5)
    (hRank : v 3 2 ≤ v 3 5) : HasCompleteEFX v := by
  apply safe_two_direct_nonsource_native_q_quote hn he hf hm hT hmix
    hAC hCP hDF hDnative hRlow hZlow hCharge
  have h2 := hDnative 2 (by decide)
  have h3 := hn 3 3
  have h4 := hn 3 4
  norm_num [value] at hRlow hZlow
  intro _
  linarith

#print axioms safe_two_direct_nonsource_native_q_quote
#print axioms safe_two_direct_nonsource_native_q

end Pro4AllShared
