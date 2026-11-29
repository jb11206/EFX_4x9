import Pro4AllShared.EightGraphNormal
import Pro4AllShared.EightSafePrices

/-! The literal labels are the same fixed bijections used by the already
checked three-source solver. The crop value transport is isolated here to
avoid importing the completion theorems under construction. -/
namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation
set_option maxRecDepth 2500
set_option maxHeartbeats 2500000

private theorem pro_refund_physical_triple_repr_at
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

theorem exists_safe_two_pro_labels
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B D : Agent} {x m p a : Good}
    (h8 : LocalEight v e f X r t x)
    (hBr : B ≠ r) (hBt : B ≠ t) (hDr : D ≠ r) (hDt : D ≠ t) (hBD : B ≠ D)
    (hmT : m ∈ X t) (hpB : p ∈ X B) (haD : a ∈ X D) :
    ∃ ρ : Equiv.Perm Agent, ∃ γ : Equiv.Perm Good,
      ρ 0 = t ∧ ρ 1 = B ∧ ρ 2 = r ∧ ρ 3 = D ∧
      γ 0 = e ∧ γ 1 = m ∧ γ 4 = p ∧ γ 6 = a ∧ γ 8 = x ∧
      relabelAllocation ρ γ X = safeOld := by
  classical
  have hBCard : (X B).card = 2 := by simpa [hBt] using h8.sizes B hBr
  have hDCard : (X D).card = 2 := by simpa [hDt] using h8.sizes D hDr
  have hTCard : (X t).card = 3 := by simpa using h8.sizes t h8.triple_ne
  obtain ⟨q, hpq, hP⟩ := Seven.pair_repr (X B) hBCard hpB
  obtain ⟨b, hab, hQ⟩ := Seven.pair_repr (X D) hDCard haD
  obtain ⟨k, z, hmk, hmz, hkz, hT⟩ := pro_refund_physical_triple_repr_at (X t) hTCard hmT
  have heX : e ∈ X r := by simp [h8.bare]
  have hk : k ∈ X t := by simp [hT]
  have hz : z ∈ X t := by simp [hT]
  have hq : q ∈ X B := by simp [hP]
  have hb : b ∈ X D := by simp [hQ]
  have hroles := four_agent_roles_exhaust t B r D hBt.symm h8.triple_ne hDt.symm
    hBr hBD hDr.symm
  let rowMap : Agent → Agent := ![t,B,r,D]
  have rowInj : Function.Injective rowMap := by
    intro i j hij
    have htr : t ≠ r := h8.triple_ne
    have hrt : r ≠ t := htr.symm
    fin_cases i <;> fin_cases j <;> simp_all [rowMap, ne_comm]
  have rowSurj : Function.Surjective rowMap := by
    intro i
    rcases hroles i with hh | hh | hh | hh
    · exact ⟨0, by simpa [rowMap] using hh.symm⟩
    · exact ⟨1, by simpa [rowMap] using hh.symm⟩
    · exact ⟨2, by simpa [rowMap] using hh.symm⟩
    · exact ⟨3, by simpa [rowMap] using hh.symm⟩
  let ρ : Equiv.Perm Agent := Equiv.ofBijective rowMap ⟨rowInj, rowSurj⟩
  have ρ0 : ρ 0 = t := rfl
  have ρ1 : ρ 1 = B := rfl
  have ρ2 : ρ 2 = r := rfl
  have ρ3 : ρ 3 = D := rfl
  have neq_0_1 : e ≠ m := by
    intro hh
    exact h8.triple_ne.symm
      (h8.inventory.owner_unique heX (hh.symm ▸ hmT))
  have neq_0_2 : e ≠ k := by
    intro hh
    exact h8.triple_ne.symm
      (h8.inventory.owner_unique heX (hh.symm ▸ hk))
  have neq_0_3 : e ≠ z := by
    intro hh
    exact h8.triple_ne.symm
      (h8.inventory.owner_unique heX (hh.symm ▸ hz))
  have neq_0_4 : e ≠ p := by
    intro hh
    exact hBr.symm
      (h8.inventory.owner_unique heX (hh.symm ▸ hpB))
  have neq_0_5 : e ≠ q := by
    intro hh
    exact hBr.symm
      (h8.inventory.owner_unique heX (hh.symm ▸ hq))
  have neq_0_6 : e ≠ a := by
    intro hh
    exact hDr.symm
      (h8.inventory.owner_unique heX (hh.symm ▸ haD))
  have neq_0_7 : e ≠ b := by
    intro hh
    exact hDr.symm
      (h8.inventory.owner_unique heX (hh.symm ▸ hb))
  have neq_0_8 : e ≠ x := by simpa using h8.inventory.not_free_of_mem heX
  have neq_1_2 : m ≠ k := hmk
  have neq_1_3 : m ≠ z := hmz
  have neq_1_4 : m ≠ p := by
    intro hh
    exact hBt.symm
      (h8.inventory.owner_unique hmT (hh.symm ▸ hpB))
  have neq_1_5 : m ≠ q := by
    intro hh
    exact hBt.symm
      (h8.inventory.owner_unique hmT (hh.symm ▸ hq))
  have neq_1_6 : m ≠ a := by
    intro hh
    exact hDt.symm
      (h8.inventory.owner_unique hmT (hh.symm ▸ haD))
  have neq_1_7 : m ≠ b := by
    intro hh
    exact hDt.symm
      (h8.inventory.owner_unique hmT (hh.symm ▸ hb))
  have neq_1_8 : m ≠ x := by simpa using h8.inventory.not_free_of_mem hmT
  have neq_2_3 : k ≠ z := hkz
  have neq_2_4 : k ≠ p := by
    intro hh
    exact hBt.symm
      (h8.inventory.owner_unique hk (hh.symm ▸ hpB))
  have neq_2_5 : k ≠ q := by
    intro hh
    exact hBt.symm
      (h8.inventory.owner_unique hk (hh.symm ▸ hq))
  have neq_2_6 : k ≠ a := by
    intro hh
    exact hDt.symm
      (h8.inventory.owner_unique hk (hh.symm ▸ haD))
  have neq_2_7 : k ≠ b := by
    intro hh
    exact hDt.symm
      (h8.inventory.owner_unique hk (hh.symm ▸ hb))
  have neq_2_8 : k ≠ x := by simpa using h8.inventory.not_free_of_mem hk
  have neq_3_4 : z ≠ p := by
    intro hh
    exact hBt.symm
      (h8.inventory.owner_unique hz (hh.symm ▸ hpB))
  have neq_3_5 : z ≠ q := by
    intro hh
    exact hBt.symm
      (h8.inventory.owner_unique hz (hh.symm ▸ hq))
  have neq_3_6 : z ≠ a := by
    intro hh
    exact hDt.symm
      (h8.inventory.owner_unique hz (hh.symm ▸ haD))
  have neq_3_7 : z ≠ b := by
    intro hh
    exact hDt.symm
      (h8.inventory.owner_unique hz (hh.symm ▸ hb))
  have neq_3_8 : z ≠ x := by simpa using h8.inventory.not_free_of_mem hz
  have neq_4_5 : p ≠ q := hpq
  have neq_4_6 : p ≠ a := by
    intro hh
    exact hBD
      (h8.inventory.owner_unique hpB (hh.symm ▸ haD))
  have neq_4_7 : p ≠ b := by
    intro hh
    exact hBD
      (h8.inventory.owner_unique hpB (hh.symm ▸ hb))
  have neq_4_8 : p ≠ x := by simpa using h8.inventory.not_free_of_mem hpB
  have neq_5_6 : q ≠ a := by
    intro hh
    exact hBD
      (h8.inventory.owner_unique hq (hh.symm ▸ haD))
  have neq_5_7 : q ≠ b := by
    intro hh
    exact hBD
      (h8.inventory.owner_unique hq (hh.symm ▸ hb))
  have neq_5_8 : q ≠ x := by simpa using h8.inventory.not_free_of_mem hq
  have neq_6_7 : a ≠ b := hab
  have neq_6_8 : a ≠ x := by simpa using h8.inventory.not_free_of_mem haD
  have neq_7_8 : b ≠ x := by simpa using h8.inventory.not_free_of_mem hb

  let goodMap : Good → Good := ![e,m,k,z,p,q,a,b,x]
  have goodInj : Function.Injective goodMap := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [goodMap]
  have goodSurj : Function.Surjective goodMap := by
    intro g
    by_cases hgx : g = x
    · exact ⟨8, by simpa [goodMap] using hgx.symm⟩
    · obtain ⟨i, hi, _⟩ := h8.inventory.owned g (by simpa using hgx)
      rcases hroles i with hh | hh | hh | hh
      · subst i
        have hmem : g = m ∨ g = k ∨ g = z := by simpa [hT] using hi
        rcases hmem with hg | hg | hg
        · exact ⟨1, by simpa [goodMap] using hg.symm⟩
        · exact ⟨2, by simpa [goodMap] using hg.symm⟩
        · exact ⟨3, by simpa [goodMap] using hg.symm⟩
      · subst i
        have hmem : g = p ∨ g = q := by simpa [hP] using hi
        rcases hmem with hg | hg
        · exact ⟨4, by simpa [goodMap] using hg.symm⟩
        · exact ⟨5, by simpa [goodMap] using hg.symm⟩
      · subst i
        have hg : g = e := by simpa [h8.bare] using hi
        exact ⟨0, by simpa [goodMap] using hg.symm⟩
      · subst i
        have hmem : g = a ∨ g = b := by simpa [hQ] using hi
        rcases hmem with hg | hg
        · exact ⟨6, by simpa [goodMap] using hg.symm⟩
        · exact ⟨7, by simpa [goodMap] using hg.symm⟩
  let γ : Equiv.Perm Good := Equiv.ofBijective goodMap ⟨goodInj, goodSurj⟩
  have γ0 : γ 0 = e := rfl
  have γ1 : γ 1 = m := rfl
  have γ2 : γ 2 = k := rfl
  have γ3 : γ 3 = z := rfl
  have γ4 : γ 4 = p := rfl
  have γ5 : γ 5 = q := rfl
  have γ6 : γ 6 = a := rfl
  have γ7 : γ 7 = b := rfl
  have γ8 : γ 8 = x := rfl
  have hmaps : ∀ i, (safeOld i).image γ = X (ρ i) := by
    intro i
    fin_cases i <;>
      simp [safeOld, ρ0, ρ1, ρ2, ρ3, γ0, γ1, γ2, γ3, γ4, γ5, γ6,
        γ7, hP, hQ, hT, h8.bare]
  have hAlloc : relabelAllocation ρ γ X = safeOld := by
    funext i
    ext g
    change g ∈ (X (ρ i)).image γ.symm ↔ g ∈ safeOld i
    rw [mem_image_symm_iff, ← hmaps i]
    constructor
    · intro hg
      obtain ⟨z, hz, hzg⟩ := Finset.mem_image.mp hg
      simpa only [γ.injective hzg] using hz
    · intro hg
      exact Finset.mem_image.mpr ⟨g, hg, rfl⟩
  exact ⟨ρ, γ, ρ0, ρ1, ρ2, ρ3, γ0, γ1, γ4, γ6, γ8, hAlloc⟩

theorem safe_two_pro_value_relabel_crop (ρ : Equiv.Perm Agent) (γ : Equiv.Perm Good)
    (v : Valuation) (X : Agent → Finset Good) (i j : Agent) (g a : Good) :
    value (relabelValuation ρ γ v) i
        (insert g ((relabelAllocation ρ γ X j).erase a)) =
      value v (ρ i) (insert (γ g) ((X (ρ j)).erase (γ a))) := by
  have hset : insert g ((relabelAllocation ρ γ X j).erase a) =
      (insert (γ g) ((X (ρ j)).erase (γ a))).image γ.symm := by
    rw [Finset.image_insert, Equiv.symm_apply_apply]
    exact congrArg (insert g) (image_symm_erase γ (X (ρ j)) a)
  rw [hset, value_relabel_bundle]

#print axioms exists_safe_two_pro_labels
#print axioms safe_two_pro_value_relabel_crop

end Pro4AllShared
