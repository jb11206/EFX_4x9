import Pro22TwoClans.ScalarThreeOneHardCrossGuarded
import Pro22TwoClans.ScalarThreeOneCrossSmallFront

/-!
# Complete hard crossed 3+1 sector in the two-clan scope

The actual paid-pair geometry excludes the high-T J-offender sectors.
The shared physical S-small-guard router leaves a mixed J invoice which
contradicts the hard crossed old D-original caps.  No completion callback
is assumed.  UNCHECKED pending the pinned Lean replay.
-/

set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo

theorem HardCrossContext.complete_S_failure
    {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
    {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : HardCrossContext w B base low lower X)
    (hp : price w base low 0 0 {3} ≤ w 0 (base 3))
    (hJ : ∀ a ∈ ({0,1,2} : Finset (Fin 5)),
      price w base low 3 0 {3,a} ≤ w 3 (base 3))
    (hS : ¬ ∀ a ∈ ({0,1,2} : Finset (Fin 5)),
      price w base low 0 0 {3,a} ≤ w 0 (base 3)) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  classical
  push_neg at hS
  obtain ⟨a,ha,hbad⟩ := hS
  obtain ⟨p,hpm,hmax,_⟩ := exists_first_original_max w low 0
  have ha3 : a ≠ 3 := by fin_cases a <;> simp_all
  have hp3 : p ≠ 3 := by fin_cases p <;> simp_all
  have hbadp : w 0 (base 3) < price w base low 0 0 {3,p} := by
    have hm := hmax a ha
    simp [price,ha3,ha3.symm,hp3,hp3.symm] at hbad ⊢
    linarith
  let e : Equiv.Perm (Fin 5) := Equiv.swap 0 p
  have he0 : e 0 = p := by simp [e]
  have he3 : e 3 = 3 := original_swap_three p hpm
  have he4 : e 4 = 4 := original_swap_four p hpm
  let hn := h.permute_originals e he3 he4
  have hpn : price w base (fun k => low (e k)) 0 0 {3} ≤ w 0 (base 3) := by
    simpa [price,he3] using hp
  have hJn : ∀ a ∈ ({0,1,2} : Finset (Fin 5)),
      price w base (fun k => low (e k)) 3 0 {3,a} ≤ w 3 (base 3) := by
    intro r hr
    have hem := original_swap_mem p r hpm hr
    have hr3 : r ≠ 3 := by fin_cases r <;> simp_all
    have her3 : e r ≠ 3 := fun he => hr3 (e.injective (he.trans he3.symm))
    simpa [price,he3,hr3,hr3.symm,her3,her3.symm] using hJ (e r) hem
  let q : CrossSmallPrices w B base (fun k => low (e k)) lower X := {
    disjoint := ⟨hn.old,hn.graph⟩
    J_veto := hn.hardD
    plain_S := hpn
    small_nonS := by
      intro i hi r hr
      fin_cases i
      · exact False.elim (hi rfl)
      · exact hn.force_small_C hpn 1 (Or.inl rfl) r hr
      · exact hn.force_small_C hpn 2 (Or.inr rfl) r hr
      · simpa [hn.receipt,threeOneTails,price] using hJn r hr
    maximum_S := original_max_after_swap w low 0 p hpm hmax
    failure_S := by simpa [price,he3,he0,hp3,hp3.symm] using hbadp }
  rcases q.complete_or_mixed_collision with hd | ⟨rho,sigma,hs,_,hE,hD⟩
  · exact hd
  · have hsig : sigma ∈ ({0,1,2} : Finset (Fin 5)) := by
      rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
    have hh := hn.force_D_original 3 (Or.inr rfl) sigma hsig
    have he := hn.hardD
    simp [hn.receipt,threeOneTails,price] at hh he hE hD
    linarith

theorem HardCrossContext.complete_of_clans
    {v : Valuation} {native : Agent → Good} {x y : Good} {B : Finset Good}
    {z : Agent → ℝ} {priority : Equiv.Perm Agent} {base : Agent → Good} {low : Fin 5 → Good}
    {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : HardCrossContext (coreShift v B z) B base low lower X)
    (hc : ScalarClanContext v native x y B z priority X) :
    ∃ Y, Complete Y ∧ LiteralEFX (coreShift v B z) Y ∧ oneCore B Y := by
  classical
  let g : DisjointScalarClanContext v native x y B z priority base low lower X :=
    ⟨hc,h.old,h.graph⟩
  have hp := g.J_veto_plain_C_S_bound h.hardD
  have ht := g.hardI_D_original_T_bound h.hardC
  by_cases hJ : ∀ a ∈ ({0,1,2} : Finset (Fin 5)),
      price (coreShift v B z) base low 3 0 {3,a} ≤ coreShift v B z 3 (base 3)
  · by_cases hS : ∀ a ∈ ({0,1,2} : Finset (Fin 5)),
        price (coreShift v B z) base low 0 0 {3,a} ≤ coreShift v B z 0 (base 3)
    · exact h.complete_both_guards hS hJ
    · exact h.complete_S_failure hp hJ hS
  · exact h.complete_J_failure_of_D_bounds hJ ht

end Pro22TwoClans
