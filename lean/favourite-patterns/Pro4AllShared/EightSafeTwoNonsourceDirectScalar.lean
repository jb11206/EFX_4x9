import Pro4AllShared.EightSafeTwoPairEndpointPro

/-!
# Direct nonsource Q edge: a scalar completion when the chooser can pay its local floor

In the original shape A:T, B:P, C:e, D:Q, take actual strict edges
A→C and C→D. Put A:e, C:Q, and let D choose its larger whole between
R=T−m+x and Z=P+m. B takes the other. This does not assume the
outside refund veto is paid, and it does not claim that D always
affords a whole packet. Every literal physical head is checked.
-/
namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

theorem safe_two_nonsource_direct_scalar_normal
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f)
    (hm : EightMaximum v 0 f safeOld 2 0 8)
    (hT : SeedSource v safeOld 0) (hB : SeedSource v safeOld 1)
    (hmix : SafeMixed v)
    (hAC : StrictWholeEnvy v safeOld 0 2) (hCD : StrictWholeEnvy v safeOld 2 3)
    (hcrop : value v 1 ({4,5} : Finset Good) < value v 1 {2,3,8})
    (hD : f 3 ≤ max (value v 3 ({2,3,8} : Finset Good))
      (value v 3 ({4,5,1} : Finset Good))) :
    HasCompleteEFX v := by
  classical
  have hAC' : value v 0 ({1,2,3} : Finset Good) < v 0 0 := by
    simpa [StrictWholeEnvy, safeOld, value] using hAC
  have hCD' : v 2 0 < value v 2 ({6,7} : Finset Good) := by
    simpa [StrictWholeEnvy, safeOld, value] using hCD
  have hSourceT : value v 1 ({1,2,3} : Finset Good) ≤ value v 1 {4,5} := by
    have h := le_of_not_gt (hT 1)
    simpa [StrictWholeEnvy, safeOld] using h
  have hBx4 := hm.pair_free_price_le_atom hn hf (i := 1) (a := 4)
    (by decide) (by decide) (by decide)
  have hBx5 := hm.pair_free_price_le_atom hn hf (i := 1) (a := 5)
    (by decide) (by decide) (by decide)
  have hBm : v 1 1 < v 1 8 := by
    have h := hcrop
    norm_num [value] at h hSourceT
    linarith
  have hZB : HeadBound v 1 ({4,5,1} : Finset Good) (value v 1 {4,5}) := by
    intro a ha
    fin_cases a <;> norm_num at ha <;> norm_num [value] <;> linarith
  have hA := SafeTwoPairEndpoint.a_residual_heads hn hf hm hB hmix hcrop
  have hC := SafeTwoPairEndpoint.c_residual_heads hn hf hm hB hmix hcrop hAC
  have hR (i : Agent) :
      HeadBound v i ({2,3,8} : Finset Good) (value v i (safeOld i)) := by
    have h := safe_replacement_triple_heads hm hmix (m := 1) (by decide) i
    have hs : insert (8 : Good) (({1,2,3} : Finset Good).erase 1) = {2,3,8} := by decide
    simpa only [hs] using h
  have hRB : value v 1 (safeOld 1) ≤ value v 1 ({4,5,1} : Finset Good) := by
    apply value_mono_nonnegative hn
    decide
  apply two_packet_whole_chooser_complete hn hf
    (a := 2) (b := 0) (c := 1) (d := 3)
    (Q := ({6,7} : Finset Good)) (S := ({2,3,8} : Finset Good))
    (T := ({4,5,1} : Finset Good))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by pro_pair_static_complete) (by pro_pair_static_complete) (by decide) (by decide)
    ((localFloor_below_common he hf 2).trans hCD'.le)
    (localFloor_below_common he hf 0) ((hm.state.floor 1).trans hcrop.le) ((hm.state.floor 1).trans hRB) hD
  · apply headBound_mono_budget (hR 2)
    simpa [safeOld, value] using hCD'.le
  · exact headBound_mono_budget hC hCD'.le
  · exact headBound_mono_budget (hR 0) hAC'.le
  · exact headBound_mono_budget hA hAC'.le
  · exact headBound_mono_budget hZB hcrop.le
  · exact headBound_mono_budget (hR 1) hRB

#print axioms safe_two_nonsource_direct_scalar_normal

end Pro4AllShared
