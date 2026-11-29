import Pro22TwoClans.DisjointStarCrossMarketsAstra

/-! Physical stock for the named crossed 2+2 markets. Explicitly
displayed index partitions use the literal unique owner of each label. -/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

theorem complete_under_label_bijection_astra
    (ρ : Good ≃ Good) {X : Agent → Finset Good} (hX : Complete X) :
    Complete (fun i => (X i).map ρ.toEmbedding) := by
  intro g
  let a := ρ.symm g
  have hmem (i : Agent) : g ∈ (X i).map ρ.toEmbedding ↔ a ∈ X i := by
    constructor
    · intro hh
      obtain ⟨b,hb,hEq⟩ := Finset.mem_map.mp hh
      have hba : b = a := by
        apply ρ.injective
        simpa [a] using hEq
      exact hba ▸ hb
    · intro ha
      exact Finset.mem_map.mpr ⟨a,ha,by simp [a]⟩
  obtain ⟨i,hi,hui⟩ := hX a
  exact ⟨i,(hmem i).mpr hi,fun j hj => hui j ((hmem j).mp hj)⟩

/-- Packet pattern of each forward crossed test and quick chooser;
renaming the last six physical labels instantiates all orientations. -/
theorem complete_crossed_named_astra
    {x y r a b p q s t : Good}
    (hinj : Function.Injective (![x,y,r,a,b,p,q,s,t] : Good → Good)) :
    Complete (![({a,b,s} : Finset Good),{r,q,t},{x,p},{y}] : Agent → Finset Good) := by
  classical
  let F : Good → Good := ![x,y,r,a,b,p,q,s,t]
  let ρ : Good ≃ Good := Equiv.ofBijective F ⟨hinj,Finite.surjective_of_injective hinj⟩
  let X : Agent → Finset Good := ![{3,4,7},{2,6,8},{0,5},{1}]
  have hX : Complete X := by
    intro g
    fin_cases g
    · refine ⟨2,by simp [X],?_⟩
      intro j hj
      fin_cases j <;> simp_all [X]
    · refine ⟨3,by simp [X],?_⟩
      intro j hj
      fin_cases j <;> simp_all [X]
    · refine ⟨1,by simp [X],?_⟩
      intro j hj
      fin_cases j <;> simp_all [X]
    · refine ⟨0,by simp [X],?_⟩
      intro j hj
      fin_cases j <;> simp_all [X]
    · refine ⟨0,by simp [X],?_⟩
      intro j hj
      fin_cases j <;> simp_all [X]
    · refine ⟨2,by simp [X],?_⟩
      intro j hj
      fin_cases j <;> simp_all [X]
    · refine ⟨1,by simp [X],?_⟩
      intro j hj
      fin_cases j <;> simp_all [X]
    · refine ⟨0,by simp [X],?_⟩
      intro j hj
      fin_cases j <;> simp_all [X]
    · refine ⟨1,by simp [X],?_⟩
      intro j hj
      fin_cases j <;> simp_all [X]
  have hρ (g : Good) : ρ g = F g := rfl
  have hc := complete_under_label_bijection_astra ρ hX
  have hEq : (fun i => (X i).map ρ.toEmbedding) =
      (![({a,b,s} : Finset Good),{r,q,t},{x,p},{y}] : Agent → Finset Good) := by
    funext i
    fin_cases i <;> simp [X,hρ,F]
  exact hEq ▸ hc

private theorem pair_head_of_two_bound_astra
    {v : Valuation} (i : Agent) {x p : Good} (hxp : x ≠ p) :
    HeadBound v i ({x,p} : Finset Good) (max (v i x) (v i p)) := by
  apply pair_heads_from_atom_caps i (by simp [hxp])
  intro g hg
  simp only [Finset.mem_insert,Finset.mem_singleton] at hg
  rcases hg with rfl | rfl
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- Failure of the same two native-pair chooser candidates gives the
literal singleton bill needed in the crossed contradiction. -/
theorem pair_veto_to_max_astra
    {v : Valuation} (i : Agent) {x p : Good} (hxp : x ≠ p) (R : Finset Good)
    (hno : ¬ Buys v i R ({x,p} : Finset Good)) :
    value v i R < max (v i x) (v i p) := by
  by_contra! hle
  apply hno
  intro g hg
  exact (pair_head_of_two_bound_astra i hxp g hg).trans hle

/-- If a literal triple head is owed, the computed three-pair upper bound
is strictly above the receipt. -/
theorem marked_triple_veto_to_max_astra
    {v : Valuation} (i : Agent) {r q t : Good}
    (hrq : r ≠ q) (hrt : r ≠ t) (hqt : q ≠ t) (R : Finset Good)
    (hno : ¬ Buys v i R ({r,q,t} : Finset Good)) :
    value v i R < max (v i r + v i q) (max (v i r + v i t) (v i q + v i t)) := by
  by_contra! hle
  apply hno
  intro g hg
  exact (three_atom_literal_bound_max i hrq hrt hqt g hg).trans hle

/-- In a set of four actual distinct labels whose two displayed common
labels dominate the remaining labels, a three-head fits under the two
common labels plus the greater of the two remaining ones. -/
theorem crossed_four_head_max_astra
    {v : Valuation} (i : Agent) {a b p w : Good}
    (hab : a ≠ b) (hap : a ≠ p) (haw : a ≠ w)
    (hbp : b ≠ p) (hbw : b ≠ w) (hpw : p ≠ w)
    (ha : v i p ≤ v i a ∧ v i w ≤ v i a)
    (hb : v i p ≤ v i b ∧ v i w ≤ v i b) :
    HeadBound v i ({a,b,p,w} : Finset Good)
      (v i a + v i b + max (v i p) (v i w)) := by
  have hpm := le_max_left (v i p) (v i w)
  have hwm := le_max_right (v i p) (v i w)
  intro g hg
  simp only [Finset.mem_insert,Finset.mem_singleton] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · simp [value,hab,hap,haw,hbp,hbw,hpw,hbp.symm,hbw.symm,hpw.symm]
    linarith [ha.1,ha.2,hpm,hwm]
  · simp [value,hab,hab.symm,hap,haw,hbp,hbw,hpw,hbp.symm,hbw.symm,hpw.symm]
    linarith [hb.1,hb.2,hpm,hwm]
  · simp [value,hab,hab.symm,hap,hap.symm,haw,hbp,hbw,hbp.symm,hpw,hpw.symm]
    linarith [hwm]
  · simp [value,hab,hab.symm,hap,haw,haw.symm,hbp,hbw,hbw.symm,hpw,hpw.symm]
    linarith [hpm]

/-- The repaired threshold: a failed thin cut yields a strictly paid
replacement whenever the unpadded crossed triple does not buy the actual
reserve. No failed native-floor assumption appears here. -/
theorem paid_common_triple_from_failed_thin_astra
    {v : Valuation} (i : Agent) {a b p w : Good}
    (hab : a ≠ b) (hap : a ≠ p) (haw : a ≠ w)
    (hbp : b ≠ p) (hbw : b ≠ w) (hpw : p ≠ w)
    (ha : v i p ≤ v i a ∧ v i w ≤ v i a)
    (hb : v i p ≤ v i b ∧ v i w ≤ v i b)
    (M : ℝ) (hold : v i a + v i b + v i p < M)
    (hbad : ¬ HeadBound v i ({a,b,p,w} : Finset Good) M) :
    M < v i a + v i b + v i w := by
  by_contra! hle
  apply hbad
  intro g hg
  apply (crossed_four_head_max_astra i hab hap haw hbp hbw hpw ha hb g hg).trans
  rcases le_total (v i p) (v i w) with h | h
  · simpa [max_eq_right h] using hle
  · rw [max_eq_left h]
    exact hold.le

end Pro22TwoClans
