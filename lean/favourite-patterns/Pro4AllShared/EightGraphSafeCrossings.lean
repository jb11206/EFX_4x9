import Pro4AllShared.EightGraphUnsafe
import Pro4AllShared.EightSafe

/-! Physical normalization of the two globally safe positive crossings.
The erased T atom is carried to label 1 and is never replaced by a
price-positive deletion convention. -/

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

theorem value_relabel_crop (ρ : Equiv.Perm Agent) (γ : Equiv.Perm Good)
    (v : Valuation) (X : Agent → Finset Good) (i j : Agent) (g a : Good) :
    value (relabelValuation ρ γ v) i
        (insert g ((relabelAllocation ρ γ X j).erase a)) =
      value v (ρ i) (insert (γ g) ((X (ρ j)).erase (γ a))) := by
  have hset : insert g ((relabelAllocation ρ γ X j).erase a) =
      (insert (γ g) ((X (ρ j)).erase (γ a))).image γ.symm := by
    rw [Finset.image_insert, Equiv.symm_apply_apply]
    exact congrArg (insert g) (image_symm_erase γ (X (ρ j)) a)
  rw [hset, value_relabel_bundle]

theorem EightMaximum.complete_of_safe_crossed_graph
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B D : Agent} {x p m : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e) (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x)
    (hBr : B ≠ r) (hBt : B ≠ t) (hDr : D ≠ r) (hDt : D ≠ t) (hBD : B ≠ D)
    (hT : SeedSource v X t) (hB : SeedSource v X B)
    (hmixed : ∀ i a, a ∈ X t → v i a + v i x ≤ value v i (X i))
    (hmT : m ∈ X t) (hpB : p ∈ X B)
    (hcase :
      (StrictWholeEnvy v X t r ∧ StrictWholeEnvy v X B D ∧
        MarkDebt v X x B r p ∧
        value v D (X D) < value v D (insert x ((X t).erase m))) ∨
      (StrictWholeEnvy v X B r ∧ StrictWholeEnvy v X t D ∧
        value v r (X r) < value v r (insert x ((X t).erase m)) ∧
        MarkDebt v X x B D p)) : HasCompleteEFX v := by
  classical
  obtain ⟨a, ha⟩ := (EightFrame.ofLocal hm.state).nonempty D
  obtain ⟨ρ, γ, ρ0, ρ1, ρ2, ρ3, γ0, γ1, γ4, γ6, γ8, hAlloc⟩ :=
    exists_triple_pair_labeling hm.state hBr hBt hDr hDt hBD hmT hpB ha
  have hAlloc' : relabelAllocation ρ γ X = safeOld := hAlloc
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
  have hm' : EightMaximum w 0 (fun i => f (ρ i)) safeOld 2 0 8 := by
    simpa only [γe, γx, ρr, ρt, hAlloc'] using hm.relabel ρ γ
  have hT' : SeedSource w safeOld 0 := by
    have hh := (seedSource_relabel_iff ρ γ v X 0).mpr (by simpa only [ρ0] using hT)
    simpa only [hAlloc'] using hh
  have hB' : SeedSource w safeOld 1 := by
    have hh := (seedSource_relabel_iff ρ γ v X 1).mpr (by simpa only [ρ1] using hB)
    simpa only [hAlloc'] using hh
  have receipt (i : Agent) : value w i (safeOld i) = value v (ρ i) (X (ρ i)) := by
    simpa only [hAlloc'] using value_relabel_receipt ρ γ v X i
  have crop (i : Agent) : value w i ({2,3,8} : Finset Good) =
      value v (ρ i) (insert x ((X t).erase m)) := by
    have hh := value_relabel_crop ρ γ v X i 0 8 1
    have hc0 : insert (8 : Good) ((safeOld 0).erase 1) = {2,3,8} := by decide
    rw [hAlloc', γ8, γ1, ρ0, hc0] at hh
    exact hh
  have mixed' : SafeMixed w := by
    intro i g hg
    have hg' : g ∈ relabelAllocation ρ γ X 0 := by
      rw [hAlloc']; exact hg
    have hgT : γ g ∈ X t := by
      simpa only [ρ0] using
        (mem_image_symm_iff γ (X (ρ 0)) g).mp hg'
    change v (ρ i) (γ g) + v (ρ i) (γ 8) ≤ value w i (safeOld i)
    rw [receipt, γ8]
    exact hmixed (ρ i) (γ g) hgT
  have edge (i j : Agent) (hh : StrictWholeEnvy v X (ρ i) (ρ j)) :
      StrictWholeEnvy w safeOld i j := by
    simpa only [hAlloc'] using (strictWholeEnvy_relabel_iff ρ γ v X i j).mpr hh
  rcases hcase with ⟨hAC, hBDedge, hCP, hDT⟩ | ⟨hBC, hAD, hCT, hDP⟩
  · have hAC' : StrictWholeEnvy w safeOld 0 2 := edge 0 2
      (by simpa only [ρ0, ρ2] using hAC)
    have hBD' : StrictWholeEnvy w safeOld 1 3 := edge 1 3
      (by simpa only [ρ1, ρ3] using hBDedge)
    have hCP' : w 2 0 < w 2 4 + w 2 8 := by
      simpa [w, relabelValuation, ρ2, γ0, γ4, γ8, hm.state.bare,
        value] using hCP.2.2
    have hDT' : value w 3 ({6,7} : Finset Good) < value w 3 {2,3,8} := by
      have hr : value w 3 ({6,7} : Finset Good) = value v D (X D) := by
        change value w 3 (safeOld 3) = value v D (X D)
        simpa only [ρ3] using receipt 3
      rw [hr, crop, ρ3]
      exact hDT
    exact unrelabel_complete_efx ρ γ
      (safe_forward_of_sources hn' he' hf' hm' hT' hB' mixed' hAC' hBD' hCP' hDT')
  · have hBC' : StrictWholeEnvy w safeOld 1 2 := edge 1 2
      (by simpa only [ρ1, ρ2] using hBC)
    have hAD' : StrictWholeEnvy w safeOld 0 3 := edge 0 3
      (by simpa only [ρ0, ρ3] using hAD)
    have hCT' : w 2 0 < value w 2 {2,3,8} := by
      rw [crop, ρ2]
      simpa [w, relabelValuation, ρ2, γ0, hm.state.bare,
        value] using hCT
    have hDP' : value w 3 ({6,7} : Finset Good) < w 3 4 + w 3 8 := by
      have hr : value w 3 ({6,7} : Finset Good) = value v D (X D) := by
        change value w 3 (safeOld 3) = value v D (X D)
        simpa only [ρ3] using receipt 3
      rw [hr]
      simpa only [w, relabelValuation, ρ3, γ4, γ8] using hDP.2.2
    exact unrelabel_complete_efx ρ γ
      (safe_reverse_of_sources hn' he' hf' hm' hT' hB' mixed' hBC' hAD' hCT' hDP')

theorem EightMaximum.safe_crop_not_reachable
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t U : Agent} {x m : Good}
    (hm : EightMaximum v e f X r t x)
    (hmixed : ∀ i a, a ∈ X t → v i a + v i x ≤ value v i (X i))
    (hmT : m ∈ X t)
    (hcrop : value v U (X U) < value v U (insert x ((X t).erase m))) :
    ¬ Relation.ReflTransGen (StrictWholeEnvy v X) t U := by
  intro hr
  have hbills := triple_crop_heads_paid_of_mixed hm.state hmT hmixed
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp hr with heq | hp
  · subst U
    have hrefund := hm.triple_free_price_le_atom_of_safe hmT hbills
    have hx : x ∉ (X t).erase m := by
      intro hh
      exact hm.state.inventory.free x (Finset.mem_singleton_self x) t
        (Finset.mem_of_mem_erase hh)
    rw [value_insert v t x _ hx] at hcrop
    have hvalue := value_erase v t m (X t) hmT
    linarith
  · exact (not_lt_of_gt (hm.safe_triple_crop_lt_of_reach hmT hbills hp)) hcrop

theorem EightMaximum.triple_source_append_or_crop
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t : Agent} {x : Good}
    (hn : Nonnegative v) (hm : EightMaximum v e f X r t x)
    (hT : SeedSource v X t) :
    HasCompleteEFX v ∨ ∃ U m, U ≠ t ∧ m ∈ X t ∧
      value v U (X U) < value v U (insert x ((X t).erase m)) := by
  classical
  by_cases hd : ∃ U m, U ≠ t ∧ m ∈ X t ∧
      value v U (X U) < value v U (insert x ((X t).erase m))
  · exact Or.inr hd
  left
  refine ⟨appendFree X t x, partial_append_complete hm.state.inventory t, ?_⟩
  apply source_append_literalEFX hn hm.state.efx
    (hm.state.inventory.free x (Finset.mem_singleton_self x) t) hT
  intro i hit a ha
  by_contra! hgt
  exact hd ⟨i,a,hit,ha,hgt⟩

/-- Both positive return paths have distinct terminal rows, so the four
physical roles force exactly the two cash crossings proved above. -/
theorem EightMaximum.complete_of_safe_two_positive_graph
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B K U : Agent} {x p m : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e) (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x)
    (hT : SeedSource v X t) (hBr : B ≠ r) (hBt : B ≠ t) (hB : SeedSource v X B)
    (hmixed : ∀ i a, a ∈ X t → v i a + v i x ≤ value v i (X i))
    (hmT : m ∈ X t)
    (hcrop : value v U (X U) < value v U (insert x ((X t).erase m)))
    (hBK : MarkDebt v X x B K p)
    (hTK : Relation.ReflTransGen (StrictWholeEnvy v X) t K)
    (hBU : Relation.ReflTransGen (StrictWholeEnvy v X) B U)
    (hKt : K ≠ t) (hUB : U ≠ B) : HasCompleteEFX v := by
  have noTU := hm.safe_crop_not_reachable hmixed hmT hcrop
  have noBK := hm.no_pair_debt_along_reach hn hf hBr hBt hBK
  have hUt : U ≠ t := by
    intro hh
    subst U
    exact noTU (Relation.ReflTransGen.refl)
  have hKU : K ≠ U := by
    intro hh
    subst U
    exact noTU hTK
  obtain ⟨hTKedge, hBUedge⟩ := hm.four_role_crossed_edges
    hBt.symm hKt.symm hUt.symm hBK.1.symm hUB.symm hKU
    hT hB hTK hBU noTU noBK
  have hroles := four_agent_roles_exhaust t B K U
    hBt.symm hKt.symm hUt.symm hBK.1.symm hUB.symm hKU
  have hbare : r = K ∨ r = U := by
    rcases hroles r with hh | hh | hh | hh
    · exact False.elim (hm.state.triple_ne hh.symm)
    · exact False.elim (hBr hh.symm)
    · exact Or.inl hh
    · exact Or.inr hh
  rcases hbare with hh | hh
  · subst K
    exact hm.complete_of_safe_crossed_graph hn he hf hBr hBt hKU.symm hUt hUB.symm
      hT hB hmixed hmT hBK.2.1 (Or.inl ⟨hTKedge,hBUedge,hBK,hcrop⟩)
  · subst U
    exact hm.complete_of_safe_crossed_graph hn he hf hBr hBt hKU hKt hBK.1.symm
      hT hB hmixed hmT hBK.2.1 (Or.inr ⟨hBUedge,hTKedge,hcrop,hBK⟩)

end Pro4AllShared
