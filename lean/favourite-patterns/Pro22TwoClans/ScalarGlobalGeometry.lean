import Pro22TwoClans.ScalarGlobalThree

/-! Actual native geometry for the pinned globally intersecting
three-source turnover. UNCHECKED pending the pinned Lean replay. -/

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

structure GlobalThreeNatives (v : Valuation) (native : Agent → Good)
    (x y : Good) (base : Agent → Good) (X : Agent → Finset Good)
    (M k : Agent) : Prop where
  mate_ne : M ≠ 3
  other_ne : k ≠ 3
  bare : native 3 = base 3
  mate : native M = base 3
  other : ∀ i, i ≠ M → i ≠ 3 → native i = base k
  labels : (base 3 = x ∧ base k = y) ∨ (base 3 = y ∧ base k = x)
  gain : value v M (X M) < v M (base 3)

section

variable {v : Valuation} {native : Agent → Good} {x y : Good}
  {B : Finset Good} {z : Agent → ℝ} {base : Agent → Good} {low : Fin 5 → Good}
  {lower : Agent → ℝ} {X : Agent → Finset Good}

theorem GlobalThreeContext.native_geometry
    (h : GlobalThreeContext v native x y B z base low lower X) :
    ∃ M k, GlobalThreeNatives v native x y base X M k := by
  classical
  obtain ⟨M,hM,hMD,hgain⟩ := h.bare_predecessor
  have hJ := h.native_bare
  have hD : base 3 = x ∨ base 3 = y := by simpa only [hJ] using h.choice 3
  have hcard : ((Finset.univ : Finset Agent).filter (fun i => native i = base 3)).card = 2 := by
    rcases hD with hh | hh
    · simpa only [hh] using h.fiber_x
    · simpa only [hh] using h.fiber_y
  have haway (i : Agent) (hiM : i ≠ M) (hi3 : i ≠ 3) : native i ≠ base 3 := by
    intro hh
    exact no_three_rows_of_two_member_native native (base 3) hcard i M 3 hiM hi3 hM hh hMD hJ
  obtain ⟨I,hIM,hI3⟩ : ∃ I : Agent, I ≠ M ∧ I ≠ 3 := by
    fin_cases M
    · exact ⟨1,by decide,by decide⟩
    · exact ⟨0,by decide,by decide⟩
    · exact ⟨0,by decide,by decide⟩
    · exact False.elim (hM rfl)
  obtain ⟨k,hk⟩ := h.inventory.coreCover (native I) (h.native_core I)
  have hk3 : k ≠ 3 := fun hh => haway I hIM hI3 (hk.symm.trans (congrArg base hh))
  have hother (i : Agent) (hiM : i ≠ M) (hi3 : i ≠ 3) : native i = base k := by
    exact (two_clan_equal_away_from_native native x y (base 3) h.choice hD i I
      (haway i hiM hi3) (haway I hIM hI3)).trans hk.symm
  have hlabels : (base 3 = x ∧ base k = y) ∨ (base 3 = y ∧ base k = x) := by
    rcases hD with hDx | hDy
    · have hIy : native I = y := (h.choice I).resolve_left (by simpa only [← hDx] using haway I hIM hI3)
      exact Or.inl ⟨hDx,hk.trans hIy⟩
    · have hIx : native I = x := (h.choice I).resolve_right (by simpa only [← hDy] using haway I hIM hI3)
      exact Or.inr ⟨hDy,hk.trans hIx⟩
  exact ⟨M,k,hM,hk3,hJ,hMD,hother,hlabels,hgain⟩

variable {M k : Agent} (n : GlobalThreeNatives v native x y base X M k)
  (h : GlobalThreeContext v native x y B z base low lower X)

include n h

theorem GlobalThreeNatives.pure_iff (g : Good) :
    g ∈ pureGoods x y ↔ g ≠ base 3 ∧ g ≠ base k := by
  rcases n.labels with ⟨hD,hk⟩ | ⟨hD,hk⟩
  · simp only [hD,hk,mem_pureGoods]
  · simp only [hD,hk,mem_pureGoods,and_comm]

theorem GlobalThreeNatives.low_pure (a : Fin 5) : low a ∈ pureGoods x y := by
  exact (n.pure_iff h (low a)).mpr ⟨(h.inventory.base_ne_low 3 a).symm,
    (h.inventory.base_ne_low k a).symm⟩

theorem GlobalThreeNatives.core_pure (j : Agent) (hj3 : j ≠ 3) (hjk : j ≠ k) :
    base j ∈ pureGoods x y := by
  exact (n.pure_iff h (base j)).mpr ⟨h.inventory.core_ne j 3 hj3,h.inventory.core_ne j k hjk⟩

theorem GlobalThreeNatives.pair_pure (j : Agent) (hj3 : j ≠ 3) (hjk : j ≠ k) (a : Fin 5) :
    ({base j,low a} : Finset Good) ⊆ pureGoods x y := by
  intro g hg
  rcases Finset.mem_insert.mp hg with he | he
  · subst g
    exact n.core_pure h j hj3 hjk
  · have he := Finset.mem_singleton.mp he
    subst g
    exact n.low_pure h a

theorem GlobalThreeNatives.old_native_floor (i : Agent) (hiM : i ≠ M) :
    v i (native i) ≤ value v i (X i) := by
  by_cases hi3 : i = 3
  · subst i
    simp [n.bare,h.shape,globalThreeOld,value]
  · rw [n.other i hiM hi3]
    exact h.raw_core_budget i k n.other_ne

theorem GlobalThreeNatives.old_shifted_native_floor (i : Agent) (hiM : i ≠ M) :
    coreShift v B z i (native i) ≤ value (coreShift v B z) i (X i) := by
  rw [h.raw_receipt]
  simpa [coreShift,h.native_core i] using add_le_add_right (n.old_native_floor h i hiM) (z i)

theorem GlobalThreeNatives.paid_pair_from_quote (i j : Agent) (hiM : i ≠ M)
    (hj3 : j ≠ 3) (hjk : j ≠ k) (a : Fin 5)
    (hq : value (coreShift v B z) i (X i) ≤
      value (coreShift v B z) i ({base j,low a} : Finset Good)) :
    ({base j,low a} : Finset Good) ∈ paidSupport v native (pureGoods x y) := by
  apply mem_paidSupport.mpr
  refine ⟨i,n.pair_pure h j hj3 hjk a,by simp [h.inventory.base_ne_low],?_⟩
  have hf := n.old_native_floor h i hiM
  rw [h.raw_receipt,h.pair_value] at hq
  have hraw : value v i (X i) ≤ v i (base j) + v i (low a) := by
    simp only [coreShift,h.inventory.core,if_pos,h.inventory.low,if_false] at hq
    linarith
  simpa [value,h.inventory.base_ne_low] using hf.trans hraw

theorem GlobalThreeNatives.paid_old_simple (j : Agent) (hj : j = 1 ∨ j = 2)
    (hjM : j ≠ M) (hjk : j ≠ k) :
    ({base j,low (if j = 1 then 2 else 3)} : Finset Good) ∈
      paidSupport v native (pureGoods x y) := by
  apply n.paid_pair_from_quote h j j hjM (by rcases hj with rfl | rfl <;> decide) hjk _
  rcases hj with rfl | rfl <;> simp [h.shape,globalThreeOld]

omit n in
theorem GlobalThreeContext.cross_pairs_disjoint
    (j r : Agent) (a b : Fin 5) (hjr : j ≠ r) (hab : a ≠ b) :
    Disjoint ({base j,low a} : Finset Good) ({base r,low b} : Finset Good) := by
  simp [Finset.disjoint_left,h.inventory.core_ne j r hjr,h.inventory.base_ne_low,
    (h.inventory.base_ne_low r a).symm,h.inventory.low_ne a b hab]

theorem GlobalThreeNatives.paid_pair_caps
    (W : Finset Good) (hW : W ∈ paidSupport v native (pureGoods x y))
    (j : Agent) (hj3 : j ≠ 3) (hjk : j ≠ k) (a : Fin 5)
    (hd : Disjoint ({base j,low a} : Finset Good) W) (i : Agent) :
    coreShift v B z i (base j) + coreShift v B z i (low a) < coreShift v B z i (native i) := by
  have hh := paid_support_caps_disjoint_pair v native (pureGoods x y) h.intersecting W hW
    {base j,low a} (n.pair_pure h j hj3 hjk a) (by simp [h.inventory.base_ne_low]) hd i
  have hh' : v i (base j) + v i (low a) < v i (native i) := by
    simpa [value,h.inventory.base_ne_low] using hh
  simp only [coreShift,h.inventory.core,h.inventory.low,h.native_core,if_pos,if_false]
  linarith

theorem GlobalThreeNatives.no_disjoint_paid_pairs
    (P Q : Finset Good) (hP : P ∈ paidSupport v native (pureGoods x y))
    (hQ : Q ∈ paidSupport v native (pureGoods x y)) (hd : Disjoint P Q) : False := by
  obtain ⟨g,hgP,hgQ⟩ := h.intersecting P hP Q hQ
  exact Finset.disjoint_left.mp hd hgP hgQ

omit n h in
/-- A simple path supplies a genuine core permutation, with a strict
actual quote at each moved row other than its final bare-core recipient. -/
theorem scalar_quote_path_permutation
    (D : Agent → Agent → Prop) (M : Agent) (hM : M ≠ 3)
    (hacyclic : ∀ i, ¬ Relation.TransGen D i i)
    (hincoming : ∀ i, i ≠ 3 → ∃ j, D j i) :
    ∃ e : Equiv.Perm Agent, e M = 3 ∧ e 3 ≠ 3 ∧
      ∀ i, i ≠ M → e i ≠ i → D i (e i) := by
  have hr := scalar_quote_path_from_bare D 3 hacyclic hincoming M
  have ht : Relation.TransGen D 3 M := by
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hr with he | ht
    · exact False.elim (hM he)
    · exact ht
  obtain ⟨L,hL,hchain,hlast⟩ := simple_chain_of_transGen ht hM.symm
  let e := pathPerm 3 L
  have heM : e M = 3 := by rw [← hlast]; exact pathPerm_last 3 L
  refine ⟨e,heM,?_,?_⟩
  · intro he
    exact hM (e.injective (heM.trans he.symm))
  · intro i hiM himoved
    have himem : i ∈ 3 :: L := by
      by_contra hnot
      exact himoved (pathPerm_fix_outside 3 L i hnot)
    exact pathPerm_relation_before_last D 3 L hL hchain i himem
      (fun he => hiM (he.trans hlast))

end

end Pro22TwoClans
