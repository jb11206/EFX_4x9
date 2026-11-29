import EFXFourThird.BothMarkets

/-! Three-anchor physical layouts and literal pair/triple deletion utilities. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem threeTails_avoids {x y z t : Good} (ht : t ∈ threeTails x y z) :
    t ≠ x ∧ t ≠ y ∧ t ≠ z := by
  simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using
    (Finset.mem_sdiff.mp ht).2

theorem value_physical_pair (v : Valuation) (i : Agent) {a b : Good} (h : a ≠ b) :
    value v i ({a,b} : Finset Good) = v i a + v i b := by simp [value,h]

theorem literal_insert_pair_heads
    {v : Valuation} (i : Agent) (K : Finset Good) (a : Good) (r : ℝ)
    (hc : K.card = 2) (ha : a ∉ K)
    (hK : value v i K ≤ r) (hpair : ∀ b ∈ K, v i a + v i b ≤ r) :
    ∀ g ∈ insert a K, value v i ((insert a K).erase g) ≤ r := by
  intro g hg
  by_cases he : g = a
  · subst g
    rw [Finset.erase_insert ha]
    exact hK
  have hKmem : g ∈ K := (Finset.mem_insert.mp hg).resolve_left he
  have hsing : (K.erase g).card = 1 := by rw [Finset.card_erase_of_mem hKmem,hc]
  obtain ⟨b,hb⟩ := Finset.card_eq_one.mp hsing
  have hbm : b ∈ K := Finset.mem_of_mem_erase (show b ∈ K.erase g by simp [hb])
  have hab : a ≠ b := fun h => ha (h.symm ▸ hbm)
  rw [Finset.erase_insert_of_ne (Ne.symm he),hb,value_physical_pair v i hab]
  exact hpair b hbm

theorem complete_three_anchor_layout
    {x y z : Good} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (P U V : Finset Good)
    (hP : P ⊆ threeTails x y z) (hU : U ⊆ threeTails x y z)
    (hV : V ⊆ threeTails x y z)
    (hPU : Disjoint P U) (hPV : Disjoint P V) (hUV : Disjoint U V)
    (hsize : P.card + U.card + V.card = 6) :
    Complete (![({x} : Finset Good),P,insert y U,insert z V] : Agent → Finset Good) := by
  classical
  have hX {T : Finset Good} (hs : T ⊆ threeTails x y z) : x ∉ T :=
    fun h => (threeTails_avoids (hs h)).1 rfl
  have hY {T : Finset Good} (hs : T ⊆ threeTails x y z) : y ∉ T :=
    fun h => (threeTails_avoids (hs h)).2.1 rfl
  have hZ {T : Finset Good} (hs : T ⊆ threeTails x y z) : z ∉ T :=
    fun h => (threeTails_avoids (hs h)).2.2 rfl
  have dXP : Disjoint ({x} : Finset Good) P := by simp [hX hP]
  have dXU : Disjoint ({x} : Finset Good) (insert y U) := by simp [hxy,hX hU]
  have dXV : Disjoint ({x} : Finset Good) (insert z V) := by simp [hxz,hX hV]
  have dPU : Disjoint P (insert y U) := by simp [Finset.disjoint_insert_right,hY hP,hPU]
  have dPV : Disjoint P (insert z V) := by simp [Finset.disjoint_insert_right,hZ hP,hPV]
  have dUV : Disjoint (insert y U) (insert z V) := by
    simp [Finset.disjoint_insert_right,Finset.disjoint_insert_left,hyz.symm,hY hV,hZ hU,hUV]
  apply complete_of_disjoint_card
  · intro i j h
    fin_cases i <;> fin_cases j
    all_goals
      first
      | contradiction
      | exact dXP
      | exact dXP.symm
      | exact dXU
      | exact dXU.symm
      | exact dXV
      | exact dXV.symm
      | exact dPU
      | exact dPU.symm
      | exact dPV
      | exact dPV.symm
      | exact dUV
      | exact dUV.symm
  · rw [Fin.sum_univ_four]
    simp [Finset.card_insert_of_notMem (hY hU),Finset.card_insert_of_notMem (hZ hV)]
    omega

end EFXFourThird
