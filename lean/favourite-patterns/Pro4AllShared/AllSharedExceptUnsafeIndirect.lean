import Pro4AllShared.EightUnsafeCompletionCore
import Pro4AllShared.EightSafeCompletion
import Pro4AllShared.ProgressEndpoint
import Pro4AllShared.EightSafeTwoIndirectInvoice

/-! Verified conditional checkpoint; the sole explicitly supplied theorem
is the separately inherited unsafe indirect-C graph. -/

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

private theorem eight_completion_with_indirect
    (finish : IndirectUnsafeGraphTarget) :
    HardEightCompletion := by
  intro v e f X0 r0 t0 x0 hn he hf h0 _
  obtain ⟨X,r,t,x,hm⟩ := exists_eight_maximum h0
  classical
  by_cases hr : SeedSource v X r
  · exact local_eight_bare_source_complete hn he hm.state hr
  by_cases ht : SeedSource v X t
  · by_cases hmix : ∀ i a, a ∈ X t → v i a + v i x ≤ value v i (X i)
    · exact EightMaximum.safe_triple_source_complete safeZeroOne_complete hn he hf hm ht hmix
    · by_contra hNo
      push_neg at hmix
      obtain ⟨U,m,hmT,hbad⟩ := hmix
      have hUt : U ≠ t := by
        intro hh
        subst U
        exact (not_lt_of_ge (hm.triple_cone_mixed_paid hn he hf hNo
          (Relation.ReflTransGen.refl) hmT)) hbad
      exact hNo (EightMaximum.unsafe_triple_source_complete_of_indirect finish
        hn he hf hm ht ⟨U,m,hUt,hmT,hbad⟩)
  · exact hm.triple_nonsource_complete hn he hf ht

theorem all_shared_of_unsafe_indirect
    (finish : IndirectUnsafeGraphTarget) : AllSharedTarget := by
  intro v hn e he
  exact all_shared_complete_conditional
    (local_completion_of_augmentation_and_hard_eight
      seven_augmentation (eight_completion_with_indirect finish))
    asymmetric_threshold_master hn he

#print axioms all_shared_of_unsafe_indirect

end Pro4AllShared
