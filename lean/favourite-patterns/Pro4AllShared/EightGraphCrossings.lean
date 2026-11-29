import Pro4AllShared.EightGraphLabels
import Pro4AllShared.EightGraphSelected
import Pro4AllShared.EightUnsafeForward

/-! Graph-derived prices for the two positive unsafe crossings. All
monetary record fields come from literal source cones, actual marked debts,
or original-pair refunds. The cash endpoints themselves have no callbacks. -/

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

theorem forward_crossing_complete_of_normalized_graph
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f)
    (hm : EightMaximum v 0 f reverseOld 2 0 8)
    (hT : SeedSource v reverseOld 0) (hB : SeedSource v reverseOld 1)
    (hAC : StrictWholeEnvy v reverseOld 0 2)
    (hBD : StrictWholeEnvy v reverseOld 1 3)
    (hCP : MarkDebt v reverseOld 8 1 2 4)
    (hDU : MarkDebt v reverseOld 8 0 3 1) : HasCompleteEFX v := by
  classical
  by_contra hNo
  have noBC := hm.no_pair_debt_along_reach hn hf (by decide) (by decide) hCP
  have noAD : ¬ Relation.ReflTransGen (StrictWholeEnvy v reverseOld) 0 3 := by
    intro hp
    exact hNo (hm.complete_of_triple_mark_gain_reach hn he hf hp hDU.2.1 hDU.2.2)
  have hBF : v 1 0 ≤ value v 1 ({4,5} : Finset Good) := by
    by_contra! hbad
    apply noBC
    apply Relation.ReflTransGen.single
    simpa [StrictWholeEnvy, reverseOld, value] using hbad
  have hDF : v 3 0 ≤ value v 3 ({6,7} : Finset Good) := by
    by_contra! hbad
    apply noBC
    apply Relation.ReflTransGen.tail (Relation.ReflTransGen.single hBD)
    simpa [StrictWholeEnvy, reverseOld, value] using hbad
  have hAQ : value v 0 ({6,7} : Finset Good) ≤ value v 0 {1,2,3} := by
    by_contra! hbad
    apply noAD
    apply Relation.ReflTransGen.single
    simpa [StrictWholeEnvy, reverseOld] using hbad
  have hCQ : value v 2 ({6,7} : Finset Good) ≤ v 2 0 := by
    by_contra! hbad
    apply noAD
    apply Relation.ReflTransGen.tail (Relation.ReflTransGen.single hAC)
    simpa [StrictWholeEnvy, reverseOld, value] using hbad
  have hA : ∀ g ∈ ({1,2,3} : Finset Good),
      v 0 g + v 0 8 ≤ value v 0 {1,2,3} := by
    intro g hg
    simpa [reverseOld] using hm.triple_cone_mixed_paid hn he hf hNo
      (Relation.ReflTransGen.refl) (show g ∈ reverseOld 0 by simpa [reverseOld] using hg)
  have hC : ∀ g ∈ ({1,2,3} : Finset Good), v 2 g + v 2 8 ≤ v 2 0 := by
    intro g hg
    simpa [reverseOld, value] using hm.triple_cone_mixed_paid hn he hf hNo
      (Relation.ReflTransGen.single hAC) (show g ∈ reverseOld 0 by simpa [reverseOld] using hg)
  have hBsafe : ∀ g ∈ ({1,2,3} : Finset Good),
      v 1 g + v 1 8 ≤ value v 1 {4,5} := by
    intro g hg
    simpa [reverseOld] using hm.selected_pair_owner_triple_mixed_paid hn he hf hNo
      (by decide) (by decide) hB hCP (Relation.ReflTransGen.single hAC)
      (show g ∈ reverseOld 0 by simpa [reverseOld] using hg)
  have hBrefund : v 1 8 ≤ v 1 5 := hm.pair_free_price_le_atom hn hf
    (by decide) (by decide) (show (5 : Good) ∈ reverseOld 1 by simp [reverseOld])
  have hD6 : v 3 8 ≤ v 3 6 := hm.pair_free_price_le_atom hn hf
    (by decide) (by decide) (show (6 : Good) ∈ reverseOld 3 by simp [reverseOld])
  have hD7 : v 3 8 ≤ v 3 7 := hm.pair_free_price_le_atom hn hf
    (by decide) (by decide) (show (7 : Good) ∈ reverseOld 3 by simp [reverseOld])
  have pr : ForwardCrossingPrices v := by
    refine ⟨?_, ?_, ?_, ?_, hBF, hDF, ?_, ?_, hA, hBsafe, hC,
      hBrefund, ⟨hD6, hD7⟩, hAQ, hCQ⟩
    · intro i
      exact le_of_not_gt (hT i)
    · intro i
      exact le_of_not_gt (hB i)
    · simpa [StrictWholeEnvy, reverseOld, value] using hAC
    · simpa [StrictWholeEnvy, reverseOld] using hBD
    · simpa [reverseOld, value] using hCP.2.2
    · simpa [reverseOld] using hDU.2.2
  exact hNo (forward_crossed_complete hn he hf hm.state pr)

theorem reverse_crossing_complete_of_normalized_graph
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f)
    (hm : EightMaximum v 0 f reverseOld 2 0 8)
    (hT : SeedSource v reverseOld 0) (hB : SeedSource v reverseOld 1)
    (hAD : StrictWholeEnvy v reverseOld 0 3)
    (hBC : StrictWholeEnvy v reverseOld 1 2)
    (hCU : MarkDebt v reverseOld 8 0 2 1)
    (hDP : MarkDebt v reverseOld 8 1 3 4)
    (hmax : ∀ g ∈ ({1,2,3} : Finset Good), v 2 g ≤ v 2 1) : HasCompleteEFX v := by
  classical
  by_contra hNo
  have noAC : ¬ Relation.ReflTransGen (StrictWholeEnvy v reverseOld) 0 2 := by
    intro hp
    exact hNo (hm.complete_of_triple_mark_gain_reach hn he hf hp hCU.2.1 hCU.2.2)
  have hAF : v 0 0 ≤ value v 0 ({1,2,3} : Finset Good) := by
    by_contra! hbad
    apply noAC
    apply Relation.ReflTransGen.single
    simpa [StrictWholeEnvy, reverseOld, value] using hbad
  have hDF : v 3 0 ≤ value v 3 ({6,7} : Finset Good) := by
    by_contra! hbad
    apply noAC
    apply Relation.ReflTransGen.tail (Relation.ReflTransGen.single hAD)
    simpa [StrictWholeEnvy, reverseOld, value] using hbad
  have hA : ∀ g ∈ ({1,2,3} : Finset Good),
      v 0 g + v 0 8 ≤ value v 0 {1,2,3} := by
    intro g hg
    simpa [reverseOld] using hm.triple_cone_mixed_paid hn he hf hNo
      (Relation.ReflTransGen.refl) (show g ∈ reverseOld 0 by simpa [reverseOld] using hg)
  have hD : ∀ g ∈ ({1,2,3} : Finset Good),
      v 3 g + v 3 8 ≤ value v 3 {6,7} := by
    intro g hg
    simpa [reverseOld] using hm.triple_cone_mixed_paid hn he hf hNo
      (Relation.ReflTransGen.single hAD) (show g ∈ reverseOld 0 by simpa [reverseOld] using hg)
  have hBsafe : ∀ g ∈ ({1,2,3} : Finset Good),
      v 1 g + v 1 8 ≤ value v 1 {4,5} := by
    intro g hg
    simpa [reverseOld] using hm.selected_pair_owner_triple_mixed_paid hn he hf hNo
      (by decide) (by decide) hB hDP (Relation.ReflTransGen.single hAD)
      (show g ∈ reverseOld 0 by simpa [reverseOld] using hg)
  have hC : ∀ g ∈ ({4,5} : Finset Good), v 2 g + v 2 8 ≤ v 2 0 := by
    intro g hg
    simpa [reverseOld, value] using hm.pair_cone_mixed_paid hn hf
      (by decide) (by decide) (Relation.ReflTransGen.single hBC)
      (show g ∈ reverseOld 1 by simpa [reverseOld] using hg)
  have hD6 : v 3 8 ≤ v 3 6 := hm.pair_free_price_le_atom hn hf
    (by decide) (by decide) (show (6 : Good) ∈ reverseOld 3 by simp [reverseOld])
  have hD7 : v 3 8 ≤ v 3 7 := hm.pair_free_price_le_atom hn hf
    (by decide) (by decide) (show (7 : Good) ∈ reverseOld 3 by simp [reverseOld])
  have pr : ReverseCrossingPrices v := by
    refine ⟨?_, ?_, ?_, ?_, hAF, hDF, ?_, ?_, hC, hA, hBsafe, hD,
      ⟨hD6, hD7⟩, ⟨hmax 2 (by decide), hmax 3 (by decide)⟩⟩
    · intro i
      exact le_of_not_gt (hT i)
    · intro i
      exact le_of_not_gt (hB i)
    · simpa [StrictWholeEnvy, reverseOld] using hAD
    · simpa [StrictWholeEnvy, reverseOld, value] using hBC
    · simpa [reverseOld, value] using hCU.2.2
    · simpa [reverseOld] using hDP.2.2
  exact hNo (reverse_crossed_complete hn he hf pr)

/-- A maximum price in a finite physical set, breaking all price ties by
the same original Fin order as the hand proof. -/
theorem exists_fixed_physical_max (v : Valuation) (i : Agent)
    (S : Finset Good) (hS : S.Nonempty) :
    ∃ m, m ∈ S ∧ (∀ g ∈ S, v i g ≤ v i m) ∧
      ∀ g ∈ S, v i g = v i m → m ≤ g := by
  classical
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image S (v i) hS
  let T := S.filter (fun g => v i g = v i a)
  have hT : T.Nonempty := ⟨a, by simp [T, ha]⟩
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image T (fun g : Good => g) hT
  have hmS := (Finset.mem_filter.mp hm).1
  have hma := (Finset.mem_filter.mp hm).2
  refine ⟨m, hmS, ?_, ?_⟩
  · intro g hg
    rw [hma]
    exact hmax g hg
  · intro g hg hgm
    exact hmin g (Finset.mem_filter.mpr ⟨hg, hgm.trans hma⟩)

/-- Full original-label forward two-positive crossing. -/
theorem EightMaximum.complete_of_forward_crossed_graph
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B D : Agent} {x p m : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e) (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x)
    (hBr : B ≠ r) (hBt : B ≠ t) (hDr : D ≠ r) (hDt : D ≠ t) (hBD : B ≠ D)
    (hT : SeedSource v X t) (hB : SeedSource v X B)
    (hAC : StrictWholeEnvy v X t r) (hBDedge : StrictWholeEnvy v X B D)
    (hCP : MarkDebt v X x B r p) (hDU : MarkDebt v X x t D m) : HasCompleteEFX v := by
  classical
  obtain ⟨a, ha⟩ := (EightFrame.ofLocal hm.state).nonempty D
  obtain ⟨ρ, γ, ρ0, ρ1, ρ2, ρ3, γ0, γ1, γ4, γ6, γ8, hAlloc⟩ :=
    exists_triple_pair_labeling hm.state hBr hBt hDr hDt hBD hDU.2.1 hCP.2.1 ha
  have γe : γ.symm e = 0 := by rw [← γ0]; simp
  have γx : γ.symm x = 8 := by rw [← γ8]; simp
  have ρr : ρ.symm r = 2 := by rw [← ρ2]; simp
  have ρt : ρ.symm t = 0 := by rw [← ρ0]; simp
  let w := relabelValuation ρ γ v
  have hn' : Nonnegative w := relabel_nonnegative ρ γ hn
  have he' : ∀ i, Favorite w i (0 : Good) := by
    simpa only [γe] using relabel_common_favorite ρ γ he
  have hf' : IsLocalFloor w 0 (fun i => f (ρ i)) := by
    simpa only [γe] using relabel_local_floor ρ γ hf
  have hm' : EightMaximum w 0 (fun i => f (ρ i)) reverseOld 2 0 8 := by
    simpa only [γe, γx, ρr, ρt, hAlloc] using hm.relabel ρ γ
  have hT' : SeedSource w reverseOld 0 := by
    have hh := (seedSource_relabel_iff ρ γ v X 0).mpr (by simpa only [ρ0] using hT)
    simpa only [hAlloc] using hh
  have hB' : SeedSource w reverseOld 1 := by
    have hh := (seedSource_relabel_iff ρ γ v X 1).mpr (by simpa only [ρ1] using hB)
    simpa only [hAlloc] using hh
  have hAC' : StrictWholeEnvy w reverseOld 0 2 := by
    have hh := (strictWholeEnvy_relabel_iff ρ γ v X 0 2).mpr
      (by simpa only [ρ0, ρ2] using hAC)
    simpa only [hAlloc] using hh
  have hBD' : StrictWholeEnvy w reverseOld 1 3 := by
    have hh := (strictWholeEnvy_relabel_iff ρ γ v X 1 3).mpr
      (by simpa only [ρ1, ρ3] using hBDedge)
    simpa only [hAlloc] using hh
  have hCP' : MarkDebt w reverseOld 8 1 2 4 := by
    have hh := (markDebt_relabel_iff ρ γ v X 8 1 2 4).mpr
      (by simpa only [ρ1, ρ2, γ4, γ8] using hCP)
    simpa only [hAlloc] using hh
  have hDU' : MarkDebt w reverseOld 8 0 3 1 := by
    have hh := (markDebt_relabel_iff ρ γ v X 8 0 3 1).mpr
      (by simpa only [ρ0, ρ3, γ1, γ8] using hDU)
    simpa only [hAlloc] using hh
  exact unrelabel_complete_efx ρ γ
    (forward_crossing_complete_of_normalized_graph hn' he' hf' hm' hT' hB' hAC' hBD' hCP' hDU')

/-- Full original-label reverse two-positive crossing. The unsafe T mark
is chosen greatest at the bare observer, using the fixed physical tie order. -/
theorem EightMaximum.complete_of_reverse_crossed_graph
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B D : Agent} {x p m₀ : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e) (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x)
    (hBr : B ≠ r) (hBt : B ≠ t) (hDr : D ≠ r) (hDt : D ≠ t) (hBD : B ≠ D)
    (hT : SeedSource v X t) (hB : SeedSource v X B)
    (hAD : StrictWholeEnvy v X t D) (hBC : StrictWholeEnvy v X B r)
    (hCU : MarkDebt v X x t r m₀) (hDP : MarkDebt v X x B D p) : HasCompleteEFX v := by
  classical
  obtain ⟨m, hmT, hmax, _⟩ := exists_fixed_physical_max v r (X t)
    ((EightFrame.ofLocal hm.state).nonempty t)
  have hCU' : MarkDebt v X x t r m :=
    ⟨hm.state.triple_ne.symm, hmT,
      hCU.2.2.trans_le (by linarith [hmax m₀ hCU.2.1])⟩
  obtain ⟨a, ha⟩ := (EightFrame.ofLocal hm.state).nonempty D
  obtain ⟨ρ, γ, ρ0, ρ1, ρ2, ρ3, γ0, γ1, γ4, γ6, γ8, hAlloc⟩ :=
    exists_triple_pair_labeling hm.state hBr hBt hDr hDt hBD hmT hDP.2.1 ha
  have γe : γ.symm e = 0 := by rw [← γ0]; simp
  have γx : γ.symm x = 8 := by rw [← γ8]; simp
  have ρr : ρ.symm r = 2 := by rw [← ρ2]; simp
  have ρt : ρ.symm t = 0 := by rw [← ρ0]; simp
  let w := relabelValuation ρ γ v
  have hn' : Nonnegative w := relabel_nonnegative ρ γ hn
  have he' : ∀ i, Favorite w i (0 : Good) := by
    simpa only [γe] using relabel_common_favorite ρ γ he
  have hf' : IsLocalFloor w 0 (fun i => f (ρ i)) := by
    simpa only [γe] using relabel_local_floor ρ γ hf
  have hm' : EightMaximum w 0 (fun i => f (ρ i)) reverseOld 2 0 8 := by
    simpa only [γe, γx, ρr, ρt, hAlloc] using hm.relabel ρ γ
  have hT' : SeedSource w reverseOld 0 := by
    have hh := (seedSource_relabel_iff ρ γ v X 0).mpr (by simpa only [ρ0] using hT)
    simpa only [hAlloc] using hh
  have hB' : SeedSource w reverseOld 1 := by
    have hh := (seedSource_relabel_iff ρ γ v X 1).mpr (by simpa only [ρ1] using hB)
    simpa only [hAlloc] using hh
  have hAD' : StrictWholeEnvy w reverseOld 0 3 := by
    have hh := (strictWholeEnvy_relabel_iff ρ γ v X 0 3).mpr
      (by simpa only [ρ0, ρ3] using hAD)
    simpa only [hAlloc] using hh
  have hBC' : StrictWholeEnvy w reverseOld 1 2 := by
    have hh := (strictWholeEnvy_relabel_iff ρ γ v X 1 2).mpr
      (by simpa only [ρ1, ρ2] using hBC)
    simpa only [hAlloc] using hh
  have hCU'' : MarkDebt w reverseOld 8 0 2 1 := by
    have hh := (markDebt_relabel_iff ρ γ v X 8 0 2 1).mpr
      (by simpa only [ρ0, ρ2, γ1, γ8] using hCU')
    simpa only [hAlloc] using hh
  have hDP' : MarkDebt w reverseOld 8 1 3 4 := by
    have hh := (markDebt_relabel_iff ρ γ v X 8 1 3 4).mpr
      (by simpa only [ρ1, ρ3, γ4, γ8] using hDP)
    simpa only [hAlloc] using hh
  have hmax' : ∀ g ∈ ({1,2,3} : Finset Good), w 2 g ≤ w 2 1 := by
    intro g hg
    have hg' : g ∈ relabelAllocation ρ γ X 0 := by
      simpa [hAlloc, reverseOld] using hg
    have hgT : γ g ∈ X t := by
      have hh := (mem_image_symm_iff γ (X (ρ 0)) g).mp hg'
      simpa only [ρ0] using hh
    simpa only [w, relabelValuation, ρ2, γ1] using hmax (γ g) hgT
  exact unrelabel_complete_efx ρ γ
    (reverse_crossing_complete_of_normalized_graph hn' he' hf' hm' hT' hB' hAD' hBC' hCU'' hDP' hmax')

end Pro4AllShared
