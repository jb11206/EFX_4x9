import Pro22TwoClans.ScalarThreeOneNoHardBaseAstra

/-! The sole-S no-hard entrance: global depth two is impossible, and
alternate physical witnesses force exactly the omitted D invoices.
The statements also hold when J happens to veto D+free.  UNCHECKED. -/

set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo

section

variable {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
  {lower : Agent → ℝ} {X : Agent → Finset Good}
variable (h : NoHardThreeOneContext w B base low lower X)

include h

theorem NoHardThreeOneContext.no_profitable_original_replacement
    (r : Fin 5) (hr : r ∈ ({0,1,2} : Finset (Fin 5)))
    (hcheap : w 0 (low r) < w 0 (low 4))
    (hpaid : ∀ i a, a ∈ ({0,1,2} : Finset (Fin 5)) → a ≠ r →
      price w base low i 0 {4,a} ≤ value w i (X i)) : False := by
  classical
  let A : Finset (Fin 5) := {0,1,2}
  let K := A.erase r
  have hK : K ⊆ ({0,1,2} : Finset (Fin 5)) := Finset.erase_subset _ _
  have hc : K.card = 2 := by fin_cases r <;> simp_all [K,A]
  have h4 : (4 : Fin 5) ∉ K := fun hm => by have hh := hK hm; norm_num at hh
  have hquote : value w 0 (X 0) < price w base low 0 0 (insert 4 K) := by
    have hs := Finset.sum_erase_add A (fun a => w 0 (low a)) hr
    rw [h.disjoint.old.old_price 0 0]
    simp only [threeOneTails,Matrix.cons_val_zero,price]
    rw [Finset.sum_insert h4]
    change (∑ a ∈ K, w 0 (low a)) + w 0 (low r) = ∑ a ∈ ({0,1,2} : Finset (Fin 5)), w 0 (low a) at hs
    linarith
  have hheads : OldPaidHeads w X (packet base low 0 (insert 4 K)) := by
    intro i
    apply packet_head_bound h.disjoint.old.inventory w h.disjoint.old.premium i 0 (insert 4 K)
      (value w i (X i)) (value_nonnegative w h.disjoint.old.nonnegative i _)
    intro a ha
    rcases Finset.mem_insert.mp ha with he | haK
    · subst a
      simpa [h4] using h.disjoint.old.source_subpacket i 0 (Or.inl rfl) K
        (by simpa [threeOneTails] using hK)
    · have ha4 : a ≠ 4 := fun he => h4 (he ▸ haK)
      have hca : (K.erase a).card = 1 := by rw [Finset.card_erase_of_mem haK,hc]
      obtain ⟨b,hb⟩ := Finset.card_eq_one.mp hca
      have hbK : b ∈ K := by
        apply Finset.mem_of_mem_erase
        rw [hb]
        simp
      have hbA : b ∈ ({0,1,2} : Finset (Fin 5)) := hK hbK
      have hbr : b ≠ r := (Finset.mem_erase.mp hbK).1
      rw [Finset.erase_insert_of_ne ha4.symm,hb]
      exact hpaid i b hbA hbr
  exact h.disjoint.old.no_reachable_C_quote 0 K hK (by omega) hquote hheads
    Relation.ReflTransGen.refl

theorem NoHardThreeOneContext.alternate_witness
    (r : Fin 5) (hr : r ∈ ({0,1,2} : Finset (Fin 5)))
    (hcheap : w 0 (low r) < w 0 (low 4)) :
    ∃ i, (i = 1 ∨ i = 2) ∧ ∃ a ∈ ({0,1,2} : Finset (Fin 5)), a ≠ r ∧
      value w i (X i) < price w base low i 0 {4,a} := by
  classical
  by_contra! hall
  apply h.no_profitable_original_replacement r hr hcheap
  intro i a ha har
  by_cases hil : i = 0 ∨ i = 3
  · exact h.first_left i hil a ha
  · have hir : i = 1 ∨ i = 2 := by fin_cases i <;> simp_all
    exact hall i hir a ha har

theorem NoHardThreeOneContext.D_original_if_S_cheaper
    (r : Fin 5) (hr : r ∈ ({0,1,2} : Finset (Fin 5)))
    (hcheap : w 0 (low r) < w 0 (low 4)) :
    ∀ j, j = 0 ∨ j = 3 → price w base low j 1 {r} ≤ value w j (X j) := by
  obtain ⟨i,hi,a,ha,har,hquote⟩ := h.alternate_witness r hr hcheap
  have ha4 : a ≠ 4 := by fin_cases a <;> simp_all
  have hr4 : r ≠ 4 := by fin_cases r <;> simp_all
  exact h.disjoint.force_D i hi {4,a} {r}
    (by simp [har,har.symm,hr4,hr4.symm]) (by simp [ha4,ha4.symm]) hquote
    (h.disjoint.old.C_first_heads h.free_paid a ha)
    (h.disjoint.old.simple_heads 1 (Or.inr rfl) r)

theorem NoHardThreeOneContext.first_exists_of_S_D_veto
    (hS : value w 0 (X 0) < price w base low 0 1 {4})
    (hbad : ¬ OldPaidHeads w X (insert (low 4) (X 0))) :
    ∃ i, (i = 1 ∨ i = 2) ∧ ∃ a ∈ ({0,1,2} : Finset (Fin 5)),
      value w i (X i) < price w base low i 0 {4,a} := by
  classical
  by_contra! hall
  have hfirst (i : Agent) (a : Fin 5) (ha : a ∈ ({0,1,2} : Finset (Fin 5))) :
      price w base low i 0 {4,a} ≤ value w i (X i) := by
    by_cases hil : i = 0 ∨ i = 3
    · exact h.first_left i hil a ha
    · exact hall i (by fin_cases i <;> simp_all) a ha
  have hfloor (r : Fin 5) (hr : r ∈ ({0,1,2} : Finset (Fin 5))) :
      w 0 (low 4) ≤ w 0 (low r) := by
    by_contra! hcheap
    exact h.no_profitable_original_replacement r hr hcheap (fun i a ha _ => hfirst i a ha)
  obtain ⟨i,K,hi,hK,hsize,hquote,hheads⟩ := h.minimum_C hbad
  have hc : K.card = 2 := by
    rcases hsize with hc | ⟨hc,_⟩
    · obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp hc
      have ha : a ∈ ({0,1,2} : Finset (Fin 5)) := hK (by simp)
      exact False.elim ((not_lt_of_ge (hfirst i a ha)) (by simpa using hquote))
    · exact hc
  have hex : ∃ r ∈ ({0,1,2} : Finset (Fin 5)), r ∉ K := by
    by_contra! hn
    have he := Finset.Subset.antisymm hK hn
    norm_num [he] at hc
  obtain ⟨r,hr,hrK⟩ := hex
  have h4 : (4 : Fin 5) ∉ K := fun hm => by have hh := hK hm; norm_num at hh
  have hr4 : r ≠ 4 := by fin_cases r <;> simp_all
  have hD : value w 0 (X 0) < price w base low 0 1 {r} := by
    have hh := hfloor r hr
    simp only [price,Finset.sum_singleton] at hS ⊢
    linarith
  have hpaid := h.disjoint.force_D i hi (insert 4 K) {r}
    (by simp [Finset.disjoint_left,hr4,hr4.symm,hrK])
    (by simp [h4,hc]) hquote hheads (h.disjoint.old.simple_heads 1 (Or.inr rfl) r)
    0 (Or.inl rfl)
  exact (not_lt_of_ge hpaid) hD

theorem NoHardThreeOneContext.first_I_of_S_D_and_plain_J
    (hS : value w 0 (X 0) < price w base low 0 1 {4})
    (hPJ : price w base low 3 0 {3} ≤ w 3 (base 3))
    (hbad : ¬ OldPaidHeads w X (insert (low 4) (X 0))) :
    ∃ a ∈ ({0,1,2} : Finset (Fin 5)), value w 2 (X 2) < price w base low 2 0 {4,a} := by
  obtain ⟨i,hi,a,ha,hquote⟩ := h.first_exists_of_S_D_veto hS hbad
  rcases hi with rfl | rfl
  · have hsmall := h.small_right 0 (Or.inl rfl) hS
      (by
        intro r hr hr0
        rcases hr with rfl | rfl
        · exact False.elim (hr0 rfl)
        · exact hPJ)
      a ha 1 (Or.inl rfl)
    have hpad := h.disjoint.old.simple_pad_ge_free
    have ha3 : a ≠ 3 := by fin_cases a <;> simp_all
    have ha4 : a ≠ 4 := by fin_cases a <;> simp_all
    simp [price,ha3,ha3.symm,ha4,ha4.symm] at hquote hsmall
    linarith
  · exact ⟨a,ha,hquote⟩

end

end Pro22TwoClans
