import Pro22TwoClans.ScalarThreeOneCrossSmallFront
import Pro22TwoClans.ScalarThreeOneGuardedPrices
import Pro22TwoClans.ScalarThreeOneCrossCollision
import Pro22TwoClans.ScalarThreeOneSolePaidSetup
import Pro22TwoClans.ScalarThreeOneClanGeometry

/-! The entire no-hard disjoint crossed-D-veto sector.  The old minimum
C witness is derived at I in the guarded branch; the S-small branch is
closed by the actual mixed collision recut.  For the original two-clan
profile the global paid graph supplies the sole plain-P entrance.
                                      -/

set_option maxHeartbeats 12000000
set_option maxRecDepth 4000

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo

section

variable {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
  {lower : Agent → ℝ} {X : Agent → Finset Good}
variable (h : NoHardThreeOneContext w B base low lower X)

include h

theorem NoHardThreeOneContext.crossed_guarded_large_right
    (hJ : value w 3 (X 3) < price w base low 3 1 {4})
    (hS : ∀ a ∈ ({0,1,2} : Finset (Fin 5)), price w base low 0 0 {3,a} ≤ w 0 (base 3))
    (a b : Fin 5) (ha : a ∈ ({0,1,2} : Finset (Fin 5)))
    (hb : b ∈ ({0,1,2} : Finset (Fin 5))) (hab : a ≠ b) :
    ∀ i, i = 1 ∨ i = 2 → price w base low i 0 {3,a,b} ≤ value w i (X i) := by
  have ha3 : a ≠ 3 := by fin_cases a <;> simp_all
  have hb3 : b ≠ 3 := by fin_cases b <;> simp_all
  have ha4 : a ≠ 4 := by fin_cases a <;> simp_all
  have hb4 : b ≠ 4 := by fin_cases b <;> simp_all
  have hplainS : price w base low 0 0 {3} ≤ w 0 (base 3) :=
    (h.disjoint.old.price_mono 0 0 (show ({3} : Finset (Fin 5)) ⊆ {3,0} by simp)).trans (hS 0 (by decide))
  have hplain (r : Agent) (hr : r = 0 ∨ r = 3) (hr3 : r ≠ 3) :
      price w base low r 0 {3} ≤ w r (base 3) := by
    rcases hr with rfl | rfl
    · exact hplainS
    · exact False.elim (hr3 rfl)
  have hp (r : Agent) (hr : r = 1 ∨ r = 2) (c : Fin 5)
      (hc : c ∈ ({0,1,2} : Finset (Fin 5))) :
      price w base low r 0 {3,c} ≤ value w r (X r) :=
    h.small_right 3 (Or.inr rfl) hJ hplain c hc r hr
  have hpair (r : Agent) := h.disjoint.old.source_subpacket r 0 (Or.inl rfl) {a,b}
    (by
      change ({a,b} : Finset (Fin 5)) ⊆ {0,1,2}
      intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact ha
      · exact hb)
  apply h.disjoint.force_C_with_G 3 (Or.inr rfl) {3,a,b} {4}
    (by simp [ha4,ha4.symm,hb4,hb4.symm])
    (by simp [ha3,ha3.symm,hb3,hb3.symm,hab,hab.symm]) hJ
  · exact h.disjoint.old.three_heads 3 0 3 a b ha3.symm hb3.symm hab _
      (value_nonnegative w h.disjoint.old.nonnegative 3 _)
      (h.small_at_D_veto 3 (Or.inr rfl) hJ a ha)
      (h.small_at_D_veto 3 (Or.inr rfl) hJ b hb) (hpair 3)
  · intro r hr
    exact h.disjoint.old.three_heads r 0 3 a b ha3.symm hb3.symm hab _
      (value_nonnegative w h.disjoint.old.nonnegative r _)
      (hp r hr a ha) (hp r hr b hb) (hpair r)
  · intro r hr hr3
    have hr0 : r = 0 := hr.resolve_right hr3
    subst r
    exact h.disjoint.old.three_heads 0 0 3 a b ha3.symm hb3.symm hab _
      (h.disjoint.old.nonnegative 0 _) (hS a ha) (hS b hb) ((hpair 0).trans h.disjoint.S_gain.le)
  · exact h.disjoint.old.simple_heads 1 (Or.inr rfl) 4

theorem NoHardThreeOneContext.complete_crossed_guarded
    (hJ : value w 3 (X 3) < price w base low 3 1 {4})
    (hS : ∀ a ∈ ({0,1,2} : Finset (Fin 5)), price w base low 0 0 {3,a} ≤ w 0 (base 3)) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  classical
  by_cases hbad : OldPaidHeads w X (insert (low 4) (X 0))
  · exact h.disjoint.old.append_complete 0 hbad
  have hplainS : price w base low 0 0 {3} ≤ w 0 (base 3) :=
    (h.disjoint.old.price_mono 0 0 (show ({3} : Finset (Fin 5)) ⊆ {3,0} by simp)).trans (hS 0 (by decide))
  have hplain (r : Agent) (hr : r = 0 ∨ r = 3) (hr3 : r ≠ 3) :
      price w base low r 0 {3} ≤ w r (base 3) := by
    rcases hr with rfl | rfl
    · exact hplainS
    · exact False.elim (hr3 rfl)
  have hsmall (i : Agent) (hi : i = 1 ∨ i = 2) (a : Fin 5)
      (ha : a ∈ ({0,1,2} : Finset (Fin 5))) :
      price w base low i 0 {3,a} ≤ value w i (X i) :=
    h.small_right 3 (Or.inr rfl) hJ hplain a ha i hi
  obtain ⟨i,K,hi,hK,hsize,hquote,hheads⟩ := h.minimum_C hbad
  have hi2 : i = 2 := by
    rcases hi with rfl | rfl
    · exfalso
      have ht := h.disjoint.old.simple_pad_ge_free
      rcases hsize with hc | ⟨hc,_⟩
      · obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp hc
        have ha : a ∈ ({0,1,2} : Finset (Fin 5)) := hK (by simp)
        have hp := hsmall 1 (Or.inl rfl) a ha
        have ha3 : a ≠ 3 := by fin_cases a <;> simp_all
        have ha4 : a ≠ 4 := by fin_cases a <;> simp_all
        simp [price,ha3,ha3.symm,ha4,ha4.symm] at hp hquote
        linarith
      · obtain ⟨a,b,hab,hEq⟩ := Finset.card_eq_two.mp hc
        subst K
        have ha : a ∈ ({0,1,2} : Finset (Fin 5)) := hK (by simp)
        have hb : b ∈ ({0,1,2} : Finset (Fin 5)) := hK (by simp)
        have hp := h.crossed_guarded_large_right hJ hS a b ha hb hab 1 (Or.inl rfl)
        have ha3 : a ≠ 3 := by fin_cases a <;> simp_all
        have hb3 : b ≠ 3 := by fin_cases b <;> simp_all
        have ha4 : a ≠ 4 := by fin_cases a <;> simp_all
        have hb4 : b ≠ 4 := by fin_cases b <;> simp_all
        simp [price,ha3,ha3.symm,hb3,hb3.symm,ha4,ha4.symm,hb4,hb4.symm,hab,hab.symm] at hp hquote
        linarith
    · rfl
  subst i
  have hc : K.card < 3 := by rcases hsize with hc | ⟨hc,_⟩ <;> omega
  have hD : w 2 (base 1) ≤ value w 2 (X 0) := by
    have hh := h.witness_raw_D 2 (Or.inr rfl) K hK hquote
    have hm := h.disjoint.old.price_mono 2 0 hK
    simpa [h.disjoint.old.old_price,threeOneTails] using hh.le.trans hm
  have hex : ∃ a ∈ ({0,1,2} : Finset (Fin 5)), a ∉ K := by
    by_contra! hn
    have he := Finset.Subset.antisymm hK hn
    norm_num [he] at hc
  obtain ⟨a,ha,haK⟩ := hex
  have ha4 : a ≠ 4 := by fin_cases a <;> simp_all
  have h4 : (4 : Fin 5) ∉ K := fun hm => by have hh := hK hm; norm_num at hh
  have hDa := h.disjoint.force_D 2 (Or.inr rfl) (insert 4 K) {a}
    (by simp [Finset.disjoint_left,ha4,ha4.symm,haK])
    (by simp [h4]; omega) hquote hheads
    (h.disjoint.old.simple_heads 1 (Or.inr rfl) a) 3 (Or.inr rfl)
  let g : GuardedCrossPrices w B base low lower X := {
    old := h.disjoint.old
    S_gain := by simpa [h.disjoint.old.old_price,threeOneTails] using h.disjoint.S_gain
    T_gain := by simpa [h.disjoint.old.old_price,threeOneTails] using h.disjoint.T_gain
    T_buys_G := by simpa [h.disjoint.old.old_price,threeOneTails] using h.disjoint.T_buys_G
    D_whole_I := hD
    hardD := hJ
    freeT := h.disjoint.old.simple_pad_ge_free
    smallS := hS
    smallJ := fun a ha => by
      simpa [h.disjoint.old.old_price,threeOneTails,price] using h.small_at_D_veto 3 (Or.inr rfl) hJ a ha
    smallT := hsmall 1 (Or.inl rfl)
    smallI := hsmall 2 (Or.inr rfl)
    some_D_J := ⟨a,ha,by simpa [h.disjoint.old.old_price,threeOneTails,price] using hDa⟩ }
  exact g.complete

theorem NoHardThreeOneContext.complete_crossed_small_failure
    (hJ : value w 3 (X 3) < price w base low 3 1 {4})
    (hP : price w base low 0 0 {3} ≤ w 0 (base 3))
    (hbad : ¬ ∀ a ∈ ({0,1,2} : Finset (Fin 5)), price w base low 0 0 {3,a} ≤ w 0 (base 3)) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  classical
  push_neg at hbad
  obtain ⟨a,ha,haq⟩ := hbad
  obtain ⟨p,hp,hmax,_⟩ := exists_first_original_max w low 0
  have ha3 : a ≠ 3 := by fin_cases a <;> simp_all
  have hp3 : p ≠ 3 := by fin_cases p <;> simp_all
  have hq : w 0 (base 3) < price w base low 0 0 {3,p} := by
    have hm := hmax a ha
    simp [price,ha3,ha3.symm,hp3,hp3.symm] at haq ⊢
    linarith
  let e : Equiv.Perm (Fin 5) := Equiv.swap 0 p
  have he0 : e 0 = p := by simp [e]
  have he3 : e 3 = 3 := original_swap_three p hp
  have he4 : e 4 = 4 := original_swap_four p hp
  let hn := h.permute_originals e he3 he4
  have hJn : value w 3 (X 3) < price w base (fun k => low (e k)) 3 1 {4} := by
    simpa [price,he4] using hJ
  have hPn : price w base (fun k => low (e k)) 0 0 {3} ≤ w 0 (base 3) := by
    simpa [price,he3] using hP
  have hpLeft (r : Agent) (hr : r = 0 ∨ r = 3) (hr3 : r ≠ 3) :
      price w base (fun k => low (e k)) r 0 {3} ≤ w r (base 3) := by
    rcases hr with rfl | rfl
    · exact hPn
    · exact False.elim (hr3 rfl)
  let q : CrossSmallPrices w B base (fun k => low (e k)) lower X := {
    disjoint := hn.disjoint
    J_veto := hJn
    plain_S := hPn
    small_nonS := by
      intro i hi a ha
      fin_cases i
      · exact False.elim (hi rfl)
      · exact hn.small_right 3 (Or.inr rfl) hJn hpLeft a ha 1 (Or.inl rfl)
      · exact hn.small_right 3 (Or.inr rfl) hJn hpLeft a ha 2 (Or.inr rfl)
      · exact hn.small_at_D_veto 3 (Or.inr rfl) hJn a ha
    maximum_S := original_max_after_swap w low 0 p hp hmax
    failure_S := by simpa [price,he0,he3,hp3,hp3.symm] using hq }
  rcases q.complete_or_mixed_collision with hdone | ⟨rho,sigma,hpair,hrank,hquote,hfailure⟩
  · exact hdone
  · rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (CrossCollisionPrices.mk hn q hrank hquote hfailure).complete
    · let f : Equiv.Perm (Fin 5) := Equiv.swap 1 2
      have hf1 : f 1 = 2 := by decide
      have hf2 : f 2 = 1 := by decide
      have hf4 : f 4 = 4 := by decide
      let hn' := hn.permute_originals f (by decide) hf4
      let q' := q.swap_remainders
      let c : CrossCollisionPrices w B base (fun k => low (e (f k))) lower X := {
        nh := hn'
        front := q'
        rank_J := by simpa only [hf1,hf2] using hrank
        G_quote := by simpa [price,hf1,hf4] using hquote
        D_failure := by simpa [price,hf1,hf2] using hfailure }
      exact c.complete

/-- Complete no-hard crossed recuts with their one actual plain-P
budget.  In the original two-clan geometry that budget is forced by the
globally intersecting paid support, as the next theorem records. -/
theorem NoHardThreeOneContext.complete_crossed
    (hJ : value w 3 (X 3) < price w base low 3 1 {4})
    (hP : price w base low 0 0 {3} ≤ w 0 (base 3)) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  by_cases hS : ∀ a ∈ ({0,1,2} : Finset (Fin 5)), price w base low 0 0 {3,a} ≤ w 0 (base 3)
  · exact h.complete_crossed_guarded hJ hS
  · exact h.complete_crossed_small_failure hJ hP hS

end

theorem NoHardThreeOneContext.complete_crossed_of_clans
    {v : Valuation} {native : Agent → Good} {x y : Good} {B : Finset Good}
    {z : Agent → ℝ} {priority : Equiv.Perm Agent} {base : Agent → Good} {low : Fin 5 → Good}
    {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : NoHardThreeOneContext (coreShift v B z) B base low lower X)
    (hc : ScalarClanContext v native x y B z priority X)
    (hJ : value (coreShift v B z) 3 (X 3) < price (coreShift v B z) base low 3 1 {4}) :
    ∃ Y, Complete Y ∧ LiteralEFX (coreShift v B z) Y ∧ oneCore B Y := by
  let g : DisjointScalarClanContext v native x y B z priority base low lower X :=
    ⟨hc,h.disjoint.old,h.disjoint.graph⟩
  exact h.complete_crossed hJ (g.J_veto_plain_C_S_bound hJ)

end Pro22TwoClans
