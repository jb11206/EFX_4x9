import Pro4AllShared.EightGraphNormal
import Pro4AllShared.EightUnsafeReverse
import Pro4AllShared.EightSafeTwoProLabels

/-! Explicit physical names for the triple-source cash chapters. The
selected actual marks m,p,a become labels 1,4,6; all other labels are the
original literal mates. This is a bijection, not a price perturbation. -/

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

theorem physical_triple_repr_at
    (T : Finset Good) (hT : T.card = 3) {m : Good} (hm : m ∈ T) :
    ∃ k z, m ≠ k ∧ m ≠ z ∧ k ≠ z ∧ T = {m,k,z} := by
  classical
  have hrem : (T.erase m).card = 2 := by rw [Finset.card_erase_of_mem hm, hT]
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (show 0 < (T.erase m).card by rw [hrem]; omega)
  obtain ⟨z, hkz, hpair⟩ := Seven.pair_repr (T.erase m) hrem hk
  have hz : z ∈ T.erase m := by simp [hpair]
  refine ⟨k, z, (Finset.mem_erase.mp hk).1.symm,
    (Finset.mem_erase.mp hz).1.symm, hkz, ?_⟩
  calc
    T = insert m (T.erase m) := (Finset.insert_erase hm).symm
    _ = {m,k,z} := by rw [hpair]

theorem exists_triple_pair_labeling
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B D : Agent} {x m p a : Good}
    (h8 : LocalEight v e f X r t x)
    (hBr : B ≠ r) (hBt : B ≠ t) (hDr : D ≠ r) (hDt : D ≠ t) (hBD : B ≠ D)
    (hmT : m ∈ X t) (hpB : p ∈ X B) (haD : a ∈ X D) :
    ∃ ρ : Equiv.Perm Agent, ∃ γ : Equiv.Perm Good,
      ρ 0 = t ∧ ρ 1 = B ∧ ρ 2 = r ∧ ρ 3 = D ∧
      γ 0 = e ∧ γ 1 = m ∧ γ 4 = p ∧ γ 6 = a ∧ γ 8 = x ∧
      relabelAllocation ρ γ X = reverseOld :=
  exists_safe_two_pro_labels h8 hBr hBt hDr hDt hBD hmT hpB haD

/-- Name the two physical T refunds in decreasing price at the designated
original cashier row. Price ties use the original physical Fin order. -/
theorem exists_triple_pair_labeling_ordered
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B D : Agent} {x m p a : Good}
    (h8 : LocalEight v e f X r t x)
    (hBr : B ≠ r) (hBt : B ≠ t) (hDr : D ≠ r) (hDt : D ≠ t) (hBD : B ≠ D)
    (hmT : m ∈ X t) (hpB : p ∈ X B) (haD : a ∈ X D) (cashier : Agent) :
    ∃ ρ : Equiv.Perm Agent, ∃ γ : Equiv.Perm Good,
      ρ 0 = t ∧ ρ 1 = B ∧ ρ 2 = r ∧ ρ 3 = D ∧
      γ 0 = e ∧ γ 1 = m ∧ γ 4 = p ∧ γ 6 = a ∧ γ 8 = x ∧
      relabelAllocation ρ γ X = reverseOld ∧
      v cashier (γ 3) ≤ v cashier (γ 2) ∧
      (v cashier (γ 2) = v cashier (γ 3) → γ 2 ≤ γ 3) := by
  classical
  obtain ⟨ρ, γ, ρ0, ρ1, ρ2, ρ3, γ0, γ1, γ4, γ6, γ8, hAlloc⟩ :=
    exists_triple_pair_labeling h8 hBr hBt hDr hDt hBD hmT hpB haD
  by_cases hchoose : v cashier (γ 3) < v cashier (γ 2) ∨
      (v cashier (γ 3) = v cashier (γ 2) ∧ γ 2 ≤ γ 3)
  · have hprice : v cashier (γ 3) ≤ v cashier (γ 2) := by
      rcases hchoose with hlt | heq
      · exact hlt.le
      · exact heq.1.le
    have htie : v cashier (γ 2) = v cashier (γ 3) → γ 2 ≤ γ 3 := by
      intro heq
      rcases hchoose with hlt | hh
      · exact False.elim ((ne_of_lt hlt) heq.symm)
      · exact hh.2
    exact ⟨ρ, γ, ρ0, ρ1, ρ2, ρ3, γ0, γ1, γ4, γ6, γ8, hAlloc, hprice, htie⟩
  · let η : Equiv.Perm Good := Equiv.swap 2 3
    let γ' := η.trans γ
    have hbase (i : Agent) (g : Good) : γ g ∈ X (ρ i) ↔ g ∈ reverseOld i := by
      rw [← hAlloc]
      exact (mem_image_symm_iff γ (X (ρ i)) g).symm
    have hAlloc' : relabelAllocation ρ γ' X = reverseOld := by
      funext i
      ext g
      change g ∈ (X (ρ i)).image γ'.symm ↔ g ∈ reverseOld i
      rw [mem_image_symm_iff]
      change γ (η g) ∈ X (ρ i) ↔ g ∈ reverseOld i
      rw [hbase]
      fin_cases i <;> fin_cases g <;> decide
    have hprice : v cashier (γ 2) ≤ v cashier (γ 3) := by
      by_contra! hlt
      exact hchoose (Or.inl hlt)
    have htie : v cashier (γ 3) = v cashier (γ 2) → γ 3 ≤ γ 2 := by
      intro heq
      by_contra! hlt
      exact hchoose (Or.inr ⟨heq, hlt.le⟩)
    have hη0 : η 0 = 0 := by decide
    have hη1 : η 1 = 1 := by decide
    have hη2 : η 2 = 3 := by decide
    have hη3 : η 3 = 2 := by decide
    have hη4 : η 4 = 4 := by decide
    have hη6 : η 6 = 6 := by decide
    have hη8 : η 8 = 8 := by decide
    refine ⟨ρ, γ', ρ0, ρ1, ρ2, ρ3, ?_, ?_, ?_, ?_, ?_, hAlloc', ?_, ?_⟩
    · change γ (η 0) = e
      simpa only [hη0] using γ0
    · change γ (η 1) = m
      simpa only [hη1] using γ1
    · change γ (η 4) = p
      simpa only [hη4] using γ4
    · change γ (η 6) = a
      simpa only [hη6] using γ6
    · change γ (η 8) = x
      simpa only [hη8] using γ8
    · change v cashier (γ (η 3)) ≤ v cashier (γ (η 2))
      simpa only [hη2, hη3] using hprice
    · change (v cashier (γ (η 2)) = v cashier (γ (η 3))) → γ (η 2) ≤ γ (η 3)
      simpa only [hη2, hη3] using htie

end Pro4AllShared

