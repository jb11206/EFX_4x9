import Pro22TwoClans.ScalarThreeOneSoleUnpaidT

/-!
# Complete sole-S no-hard, unpaid J plain 3+1 sector

The selected original is the first physical maximum, using the fixed
Fin 9 order.  If any first-depth witness occurs at I it is handled by
the nonsource market.  Otherwise an actual T witness exists and every
I first-depth quote is paid; the T-only market then completes.  No
larger-depth veto or scalar recut is a theorem parameter.

                                                
-/

set_option maxHeartbeats 8000000
set_option maxRecDepth 4000

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo

section

variable {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
  {lower : Agent → ℝ} {X : Agent → Finset Good}
variable (h : NoHardThreeOneContext w B base low lower X)

include h

theorem NoHardThreeOneContext.sole_unpaid_normalize
    (i : Agent) (hi : i = 1 ∨ i = 2)
    (hS : value w 0 (X 0) < price w base low 0 1 {4})
    (hJ : w 3 (base 3) < price w base low 3 0 {3})
    (hex : ∃ a ∈ ({0,1,2} : Finset (Fin 5)),
      value w i (X i) < price w base low i 0 {4,a}) :
    ∃ p ∈ ({0,1,2} : Finset (Fin 5)),
      (∀ a ∈ ({0,1,2} : Finset (Fin 5)), w i (low a) = w i (low p) → low p ≤ low a) ∧
      SoleUnpaidContext w B base (fun a => low (Equiv.swap 0 p a)) lower X i := by
  obtain ⟨p,hp,hmax,hfirst⟩ := exists_first_original_max w low i
  obtain ⟨a,ha,hq⟩ := hex
  have hp4 : p ≠ 4 := by fin_cases p <;> simp_all
  have ha4 : a ≠ 4 := by fin_cases a <;> simp_all
  have hqmax : value w i (X i) < price w base low i 0 {4,p} := by
    have hh := hmax a ha
    simp [price,ha4,ha4.symm,hp4,hp4.symm] at hq ⊢
    linarith
  let e : Equiv.Perm (Fin 5) := Equiv.swap 0 p
  have he3 : e 3 = 3 := original_swap_three p hp
  have he4 : e 4 = 4 := original_swap_four p hp
  have he0 : e 0 = p := by simp [e]
  have hn : NoHardThreeOneContext w B base (fun a => low (e a)) lower X :=
    ⟨⟨h.disjoint.old.permute_originals e he3 he4,h.disjoint.graph⟩,
      fun j => by simpa [price,he4] using h.free_paid j⟩
  refine ⟨p,hp,hfirst,hn,hi,?_,?_,?_,?_⟩
  · change value w 0 (X 0) < price w base (fun a => low (e a)) 0 1 {4}
    simpa [price,he4] using hS
  · change w 3 (base 3) < price w base (fun a => low (e a)) 3 0 {3}
    simpa [price,he3] using hJ
  · change value w i (X i) < price w base (fun a => low (e a)) i 0 {4,0}
    simpa [price,he4,he0,hp4,hp4.symm] using hqmax
  · exact original_max_after_swap w low i p hp hmax

/-- Entire unpaid-J-plain terminal.  The proof does not require a
sole-D-veto assumption beyond the stated actual S veto, so the same
exit is also valid if J happens to veto D+free. -/
theorem NoHardThreeOneContext.complete_sole_S_unpaid_J
    (hS : value w 0 (X 0) < price w base low 0 1 {4})
    (hJ : w 3 (base 3) < price w base low 3 0 {3}) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  classical
  by_cases happ : OldPaidHeads w X (insert (low 4) (X 0))
  · exact h.disjoint.old.append_complete 0 happ
  by_cases hI : ∃ a ∈ ({0,1,2} : Finset (Fin 5)),
      value w 2 (X 2) < price w base low 2 0 {4,a}
  · obtain ⟨p,hp,hfirst,hn⟩ := h.sole_unpaid_normalize 2 (Or.inr rfl) hS hJ hI
    exact hn.complete_I
  have hIpaid (a : Fin 5) (ha : a ∈ ({0,1,2} : Finset (Fin 5))) :
      price w base low 2 0 {4,a} ≤ w 2 (base 2) := by
    by_contra! hbad
    apply hI
    refine ⟨a,ha,?_⟩
    simpa [h.disjoint.old.old_price,threeOneTails,price] using hbad
  obtain ⟨i,hi,a,ha,hq⟩ := h.first_exists_of_S_D_veto hS happ
  have hT : ∃ a ∈ ({0,1,2} : Finset (Fin 5)),
      value w 1 (X 1) < price w base low 1 0 {4,a} := by
    rcases hi with rfl | rfl
    · exact ⟨a,ha,hq⟩
    · exact False.elim (hI ⟨a,ha,hq⟩)
  obtain ⟨p,hp,hfirst,hn⟩ := h.sole_unpaid_normalize 1 (Or.inl rfl) hS hJ hT
  apply hn.complete_T
  intro a ha
  let e : Equiv.Perm (Fin 5) := Equiv.swap 0 p
  have he4 : e 4 = 4 := original_swap_four p hp
  have heA : e a ∈ ({0,1,2} : Finset (Fin 5)) := original_swap_mem p a hp ha
  have ha4 : a ≠ 4 := by fin_cases a <;> simp_all
  have hea4 : e a ≠ 4 := fun he => ha4 (e.injective (he.trans he4.symm))
  change price w base (fun k => low (e k)) 2 0 {4,a} ≤ w 2 (base 2)
  simpa [price,he4,ha4,ha4.symm,hea4,hea4.symm] using hIpaid (e a) heA

end

end Pro22TwoClans
