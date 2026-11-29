import EFXFourThird.LowerCapBalanced

/-! Low-B scalar entrance of the exact lower detached-pair cap. Two of the
three widths close immediately; the remaining output is the literal
P | y+K scalar, with the original physical labels and head prices. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

structure LowerCapYQuartet (v : Valuation) (x y z q : Good) (P K : Finset Good) : Prop where
  pPure : P ⊆ (threeTails x y z).erase q
  kPure : K ⊆ (threeTails x y z).erase q
  pCard : P.card = 2
  kCard : K.card = 3
  stock : ScalarStock (insert y ((threeTails x y z).erase q)) P (insert y K)
  bPay : ∀ g ∈ insert y K, value v 1 ((insert y K).erase g) ≤ value v 1 P
  bFloor : v 1 y ≤ value v 1 P

set_option maxHeartbeats 2400000 in
theorem lower_cap_low_B_actual_cut
    {v : Valuation} {x y z q : Good} (ctx : OrientedThreeAnchors v x y z)
    (qL : q ∈ threeTails x y z) (qMax : ∀ t ∈ threeTails x y z, v 3 t ≤ v 3 q)
    (capD : NativePurePairCap v 3 z (threeTails x y z))
    (pureD : ∀ U : Finset Good, U ⊆ (threeTails x y z).erase q →
      U.card = 3 → value v 3 U ≤ v 3 z + v 3 q)
    (paid : ∃ T : Finset Good, T ⊆ (threeTails x y z).erase q ∧ T.card = 4 ∧
      v 1 y ≤ value v 1 T) :
    HasCompleteEFX v ∨ ∃ P K : Finset Good, LowerCapYQuartet v x y z q P K := by
  let L := threeTails x y z
  let M := L.erase q
  have mCard : M.card = 5 := by
    change ((threeTails x y z).erase q).card = 5
    rw [Finset.card_erase_of_mem qL,threeTails_card x y z ctx.xy ctx.xz ctx.yz]
  have yM : y ∉ M := fun hm => (threeTails_avoids (Finset.mem_of_mem_erase hm)).2.1 rfl
  obtain ⟨T,tSub,tc,bt⟩ := paid
  obtain ⟨A,B,stock,ya,width,ba,bb,bscalar⟩ := scalar_six_with_floor_from_paid_four
    ctx.nonnegative 1 y M T mCard yM tSub tc
    (fun g hg => ctx.pure_ceiling g (Finset.mem_of_mem_erase hg)) bt
  let K := A.erase y
  have kM : K ⊆ M := by
    intro t ht
    exact (Finset.mem_insert.mp (stock.left_subset (Finset.mem_of_mem_erase ht))).resolve_left
      (Finset.mem_erase.mp ht).1
  have bM : B ⊆ M := by
    intro g hg
    exact (Finset.mem_insert.mp (stock.right_subset hg)).resolve_left
      (fun he => Finset.disjoint_left.mp stock.disjoint ya (he ▸ hg))
  have arm : insert y K = A := Finset.insert_erase ya
  rcases width with pr | pr | pr
  · left
    obtain ⟨p,hp,hT⟩ := shifted_hall_pure_quartet_omission ctx qL B bM pr.2
    have kc : K.card = 1 := by change (A.erase y).card = 1; rw [Finset.card_erase_of_mem ya,pr.1]
    obtain ⟨p',hP⟩ := Finset.card_eq_one.mp kc
    have pK : p' ∈ K := by simp [hP]
    have pM := kM pK
    have Aeq : A = {y,p'} := by rw [← arm,hP]
    have pEq : p = p' := by
      by_contra hne
      have pp : p' ∈ B := by rw [← hT]; exact Finset.mem_erase.mpr ⟨Ne.symm hne,pM⟩
      apply Finset.disjoint_left.mp stock.disjoint _ pp
      rw [Aeq]
      simp
    subst p'
    have valA := value_physical_pair v 1 (threeTails_avoids (Finset.mem_of_mem_erase hp)).2.1.symm
    refine shifted_hall_lower_actual_2x4_cut ctx qL hp ?_ ?_ pureD
    · rw [hT]; exact bb
    · intro g hg
      rw [hT] at hg ⊢
      exact (bscalar.2 g hg).trans (le_of_eq (by rw [Aeq,valA]))
  · left
    have kc : K.card = 2 := by change (A.erase y).card = 2; rw [Finset.card_erase_of_mem ya,pr.1]
    have s : ScalarStock (insert y M) B (insert y K) := by rw [arm]; exact stock.symm
    have is : ScalarIsEFX v 1 B (insert y K) := by rw [arm]; exact bscalar.symm
    exact lower_cap_balanced_scalar_complete ctx qL qMax capD pureD B K pr.2 kc bM kM s is bb
  · right
    have kc : K.card = 3 := by change (A.erase y).card = 3; rw [Finset.card_erase_of_mem ya,pr.1]
    refine ⟨B,K,bM,kM,pr.2,kc,?_,?_,bb⟩
    · rw [arm]; exact stock.symm
    · rw [arm]; exact bscalar.1

end EFXFourThird
