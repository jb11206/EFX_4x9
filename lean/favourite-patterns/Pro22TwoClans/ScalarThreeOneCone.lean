import Pro22TwoClans.ScalarThreeOneQuotes

/-! Forced literal invoices in the T-cone 3+1 topology.  The source S
strictly demands D+free; every other row is T-reachable.  These forcing
arguments are shared by the pinned hard and no-hard cone recuts.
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

theorem ScalarThreeOneContext.cone_force_C
    (hcone : ∀ i : Agent, i ≠ 0 → Relation.ReflTransGen (StrictWholeEnvy w X) 1 i)
    (hE : value w 0 (X 0) < price w base low 0 1 {4})
    (K : Finset (Fin 5)) (hK4 : (4 : Fin 5) ∉ K) (hcard : K.card ≤ 3)
    (hC0 : HeadBound w 0 (packet base low 0 K) (price w base low 0 1 {4}))
    (hC : ∀ r, r ≠ 0 → HeadBound w r (packet base low 0 K) (value w r (X r))) :
    ∀ i, i ≠ 0 → price w base low i 0 K ≤ value w i (X i) := by
  intro i hi0
  by_contra! hi
  obtain ⟨_,e,hei,he0,hother⟩ := h.cross_T_root i (hcone i hi0)
  let Y := pooledTurnover X e i 0 (packet base low 0 K) (packet base low 1 {4})
  have gains (r : Agent) : value w r (X r) ≤ value w r (Y r) := by
    by_cases hri : r = i
    · subst r
      simpa [Y,pooledTurnover,packet_value h.inventory] using hi.le
    by_cases hr0 : r = 0
    · subst r
      simpa [Y,pooledTurnover,hi0.symm,packet_value h.inventory] using hE.le
    · simpa [Y,pooledTurnover,hri,hr0] using hother r hri hr0
  apply h.no_turnover_gain i 0 hi0 e hei he0 K {4}
    (by simpa using hK4) (by simp only [Finset.card_singleton]; omega) ?_ hi.le hE.le (Or.inl hi) hother
  apply h.turnover_efx i 0 e hei he0 K {4}
  · intro r g hg
    by_cases hr0 : r = 0
    · subst r
      simpa [Y,pooledTurnover,hi0.symm,packet_value h.inventory] using hC0 g hg
    · exact (hC r hr0 g hg).trans (gains r)
  · intro r g hg
    exact (h.simple_heads 1 (Or.inr rfl) 4 r g hg).trans (gains r)

theorem ScalarThreeOneContext.cone_force_D
    (hcone : ∀ i : Agent, i ≠ 0 → Relation.ReflTransGen (StrictWholeEnvy w X) 1 i)
    (K L : Finset (Fin 5)) (hd : Disjoint K L) (hcard : K.card + L.card ≤ 4)
    (hgain : value w 0 (X 0) < price w base low 0 0 K)
    (hC : ∀ r, r ≠ 0 → HeadBound w r (packet base low 0 K) (value w r (X r)))
    (hD0 : HeadBound w 0 (packet base low 1 L) (price w base low 0 0 K))
    (hD : ∀ r, r ≠ 0 → HeadBound w r (packet base low 1 L) (value w r (X r))) :
    ∀ i, i ≠ 0 → price w base low i 1 L ≤ value w i (X i) := by
  intro i hi0
  by_contra! hi
  obtain ⟨_,e,he0,hei,hother⟩ := h.root_T_path i (hcone i hi0)
  let Y := pooledTurnover X e 0 i (packet base low 0 K) (packet base low 1 L)
  have gains (r : Agent) : value w r (X r) ≤ value w r (Y r) := by
    by_cases hr0 : r = 0
    · subst r
      simpa [Y,pooledTurnover,packet_value h.inventory] using hgain.le
    by_cases hri : r = i
    · subst r
      simpa [Y,pooledTurnover,hi0,packet_value h.inventory] using hi.le
    · simpa [Y,pooledTurnover,hr0,hri] using hother r hr0 hri
  apply h.no_turnover_gain 0 i hi0.symm e he0 hei K L hd hcard ?_ hgain.le hi.le (Or.inl hgain) hother
  apply h.turnover_efx 0 i e he0 hei K L
  · intro r g hg
    by_cases hr0 : r = 0
    · subst r
      simpa [Y,pooledTurnover] using value_erase_le w h.nonnegative 0 _ g hg
    · exact (hC r hr0 g hg).trans (gains r)
  · intro r g hg
    by_cases hr0 : r = 0
    · subst r
      simpa [Y,pooledTurnover,packet_value h.inventory] using hD0 g hg
    · exact (hD r hr0 g hg).trans (gains r)

theorem ScalarThreeOneContext.C_plain_paid
    (hcone : ∀ i : Agent, i ≠ 0 → Relation.ReflTransGen (StrictWholeEnvy w X) 1 i)
    (hE : value w 0 (X 0) < price w base low 0 1 {4}) :
    ∀ i, price w base low i 0 {3} ≤ value w i (X i) := by
  have ht : w 0 (low 3) < w 0 (low 4) := by
    have hs := h.source_budget 0 1 (Or.inr rfl)
    simp only [threeOneTails,Matrix.cons_val_one,Matrix.cons_val_zero,price,Finset.sum_singleton] at hs hE
    linarith
  intro i
  by_cases hi0 : i = 0
  · subst i
    have hh := h.C_free_self_paid
    simp only [price,Finset.sum_singleton] at hh ⊢
    linarith
  · apply h.cone_force_C hcone hE {3} (by decide) (by norm_num) ?_ ?_ i hi0
    · intro g hg
      exact (h.simple_heads 0 (Or.inl rfl) 3 0 g hg).trans hE.le
    · intro r _
      exact h.simple_heads 0 (Or.inl rfl) 3 r

theorem ScalarThreeOneContext.C_small_heads
    (hplain : ∀ i, price w base low i 0 {3} ≤ value w i (X i))
    (a : Fin 5) (ha : a ∈ ({0,1,2} : Finset (Fin 5))) :
    OldPaidHeads w X (packet base low 0 {3,a}) := by
  have ha3 : a ≠ 3 := by fin_cases a <;> simp_all
  apply layout_old_paid h.inventory w h.nonnegative h.premium X 0 {3,a}
  intro i b hb
  rcases Finset.mem_insert.mp hb with he | he
  · subst b
    have hs := h.source_subpacket i 0 (Or.inl rfl) {a} (by simpa [threeOneTails] using ha)
    simpa [ha3,ha3.symm] using hs
  · have he := Finset.mem_singleton.mp he
    subst b
    rw [Finset.erase_insert_of_ne ha3.symm,Finset.erase_singleton]
    exact hplain i

theorem ScalarThreeOneContext.C_small_paid_on_T
    (hcone : ∀ i : Agent, i ≠ 0 → Relation.ReflTransGen (StrictWholeEnvy w X) 1 i)
    (hE : value w 0 (X 0) < price w base low 0 1 {4}) :
    ∀ i, i ≠ 0 → ∀ a ∈ ({0,1,2} : Finset (Fin 5)),
      price w base low i 0 {3,a} ≤ value w i (X i) := by
  intro i hi0 a ha
  have ha3 : a ≠ 3 := by fin_cases a <;> simp_all
  have ha4 : a ≠ 4 := by fin_cases a <;> simp_all
  have hh := h.C_small_heads (h.C_plain_paid hcone hE) a ha
  apply h.cone_force_C hcone hE {3,a} (by simp [ha4.symm])
    (by simp [ha3,ha3.symm]) (fun g hg => (hh 0 g hg).trans hE.le)
    (fun r _ => hh r) i hi0

end

end Pro22TwoClans
