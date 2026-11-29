import Pro22TwoClans.ScalarThreeOneMarkets

/-! Literal C reset witnesses and their source-reach exclusion for the
3+1 occupancy.  All subsets retain their physical low indices.
                                          -/

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo

section

variable {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
  {lower : Agent → ℝ} {X : Agent → Finset Good}
variable (h : ScalarThreeOneContext w B base low lower X)

include h

theorem ScalarThreeOneContext.original_image_subsets
    (Z : Finset Good) (hZ : Z ⊆ ({0,1,2} : Finset (Fin 5)).image low) :
    ∃ K : Finset (Fin 5), K ⊆ {0,1,2} ∧ K.image low = Z := by
  classical
  let K := ({0,1,2} : Finset (Fin 5)).filter (fun a => low a ∈ Z)
  refine ⟨K,Finset.filter_subset _ _,?_⟩
  ext g
  constructor
  · intro hg
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hg
    exact (Finset.mem_filter.mp ha).2
  · intro hg
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp (hZ hg)
    exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,he.symm ▸ hg⟩,he⟩

theorem ScalarThreeOneContext.failed_C_quote
    (hbad : ¬ OldPaidHeads w X (insert (low 4) (X 0))) :
    ∃ (i : Agent) (K : Finset (Fin 5)), K ⊆ {0,1,2} ∧ K.card < 3 ∧
      value w i (X i) < price w base low i 0 (insert 4 K) ∧
      OldPaidHeads w X (packet base low 0 (insert 4 K)) ∧
      ¬ Relation.ReflTransGen (StrictWholeEnvy w X) 0 i := by
  classical
  unfold OldPaidHeads at hbad
  push_neg at hbad
  obtain ⟨i,g,hg,hdebt⟩ := hbad
  have hcore : base 0 ∉ ({0,1,2} : Finset (Fin 5)).image low := by
    intro hm
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hm
    exact h.inventory.base_ne_low 0 a ha.symm
  have hfree : low 4 ∉ ({0,1,2} : Finset (Fin 5)).image low := by
    intro hm
    exact h.free 0 (by rw [h.old_packet]; exact Finset.mem_insert_of_mem hm)
  obtain ⟨Z,hZA,hsize,⟨j,hj⟩,hheads⟩ := exists_literal_source_reset w h.nonnegative X 0
    (base 0) (low 4) (({0,1,2} : Finset (Fin 5)).image low)
    (by simpa [packet,threeOneTails] using h.old_packet 0) hcore hfree
    (h.inventory.base_ne_low 0 4).symm
    (fun r => h.premium r (base 0) (h.inventory.core 0) (low 4) (h.inventory.low 4))
    (fun r => le_of_not_gt (h.source_zero r)) ⟨i,g,hg,hdebt⟩
  obtain ⟨K,hK,himage⟩ := h.original_image_subsets Z hZA
  have hcard : K.card < 3 := by
    have hc := Finset.card_image_of_injective K h.inventory.lowInjective
    rw [himage] at hc
    rw [Finset.card_image_of_injective _ h.inventory.lowInjective] at hsize
    norm_num at hsize
    omega
  have hq : value w j (X j) < price w base low j 0 (insert 4 K) := by
    rw [← packet_value h.inventory]
    simpa [packet,Finset.image_insert,himage] using hj
  have hh : OldPaidHeads w X (packet base low 0 (insert 4 K)) := by
    simpa [packet,Finset.image_insert,himage] using hheads
  exact ⟨j,K,hK,hcard,hq,hh,h.no_reachable_C_quote j K hK hcard hq hh⟩

theorem ScalarThreeOneContext.C_free_self_paid : price w base low 0 0 {4} ≤ value w 0 (X 0) := by
  by_contra! hquote
  exact h.no_reachable_C_quote 0 ∅ (by simp) (by simp)
    (by simpa using hquote) (by simpa using h.simple_heads 0 (Or.inl rfl) 4)
    Relation.ReflTransGen.refl

theorem ScalarThreeOneContext.D_free_paid_on_T (i : Agent)
    (hr : Relation.ReflTransGen (StrictWholeEnvy w X) 1 i) :
    price w base low i 1 {4} ≤ value w i (X i) := by
  by_contra! hq
  exact h.no_reachable_D_quote i hq hr

/-- The ordinary T path without exchanging the two active cores.  Its
interior rows still receive their actual old bare successor packets. -/
theorem ScalarThreeOneContext.root_T_path (i : Agent)
    (hr : Relation.ReflTransGen (StrictWholeEnvy w X) 1 i) :
    (0 : Agent) ≠ i ∧ ∃ e : Equiv.Perm Agent, e 0 = 0 ∧ e i = 1 ∧
      ∀ k, k ≠ 0 → k ≠ i → value w k (X k) ≤ value w k (X (e k)) := by
  obtain ⟨hi0,e,hei,he0,hother⟩ := h.cross_T_root i hr
  let f := e.trans (Equiv.swap 0 1)
  refine ⟨hi0.symm,f,?_,?_,?_⟩
  · simp [f,Equiv.trans_apply,he0]
  · simp [f,Equiv.trans_apply,hei]
  · intro k hk0 hki
    have heki : e k ≠ 0 := fun he => hki (e.injective (he.trans hei.symm))
    have hek0 : e k ≠ 1 := fun he => hk0 (e.injective (he.trans he0.symm))
    simpa [f,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne heki hek0] using hother k hki hk0

end

end Pro22TwoClans
