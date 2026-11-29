import Pro22TwoClans.WeakNonsourceRecuts

/-!
# Complete weak-C repair at opposite nonsources

This closes the normalized opposite-nonsource subsection of the pinned
weak-C scalar proof, including both marked orientations and either fixed
row priority.  The low choice is made with the checkpoint's physical
Fin order when its prices tie.

                                         
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

variable {w : Valuation} {priority : Equiv.Perm Agent}
  {C D F G x y t p q : Good} {X : Agent → Finset Good}

/-- Once B precedes A, either the physical crossed-double trial violates
the maximum or its failed invoices certify the direct residual cut. -/
theorem WeakNonsourceConfig.complete_after_maximum_pad
    (h : WeakNonsourceConfig w priority C D F G x y t p q X)
    (horder : priority.symm 3 < priority.symm 2)
    (k : Fin 5) (hk : k = 1 ∨ k = 2)
    (hmax : w 2 ((![x,y,t,p,q] : Fin 5 → Good) k) = max (w 2 y) (w 2 t)) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore {C,D,F,G} Y := by
  let z := (![x,y,t,p,q] : Fin 5 → Good) k
  let K : ℝ := w 2 C + max (w 2 x) (w 2 q)
  let R : ℝ := w 2 D + w 2 z
  by_cases htests : K ≤ R ∧ w 2 F ≤ R
  · exact False.elim (h.no_cross_double_trial horder k hk htests.1 htests.2)
  have hDle : w 2 D ≤ R := by
    dsimp [R]
    linarith [h.nonnegative 2 z]
  have residual : R ≤ K ∧ w 2 F ≤ K := by
    rcases h.ends with he | he
    · have hFR : w 2 F ≤ R := (h.marked_A_d_gt_f he.1).le.trans hDle
      have hRK : R < K := lt_of_not_ge (fun hKR => htests ⟨hKR,hFR⟩)
      exact ⟨hRK.le,hFR.trans hRK.le⟩
    · by_cases hKF : K ≤ w 2 F
      · have hRF : R < w 2 F := by
          apply lt_of_not_ge
          intro hFR
          exact htests ⟨hKF.trans hFR,hFR⟩
        exact False.elim (h.no_bare_F_trial horder he.1 hKF (hDle.trans hRF.le))
      · have hFK : w 2 F ≤ K := le_of_not_ge hKF
        have hRK : R < K := by
          apply lt_of_not_ge
          intro hKR
          exact htests ⟨hKR,hFK.trans hKR⟩
        exact ⟨hRK.le,hFK⟩
  apply h.complete_of_residual
  · have hh := residual.1
    change w 2 D + w 2 ((![x,y,t,p,q] : Fin 5 → Good) k) ≤
      w 2 C + max (w 2 x) (w 2 q) at hh
    rw [hmax] at hh
    exact hh
  · exact residual.2

/-- The whole normalized weak-C opposite-nonsource component, with no
unfinished scalar or repair callback.  Its hypotheses are the actual
old scalar maximum, physical stock, source arcs, and two strict quotes. -/
theorem complete_scalar_weak_C_opposite_nonsources
    (h : WeakNonsourceConfig w priority C D F G x y t p q X) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore {C,D,F,G} Y := by
  classical
  have hne : priority.symm (2 : Agent) ≠ priority.symm (3 : Agent) := by
    intro he
    have hh := priority.symm.injective he
    norm_num at hh
  have horder : priority.symm (3 : Agent) < priority.symm (2 : Agent) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact False.elim (h.not_A_before_B hlt)
    · exact hgt
  obtain ⟨z,hz,hmax,_hfirst⟩ := exists_first_max_pair w 2 y t
  rcases hz with rfl | rfl
  · exact h.complete_after_maximum_pad horder 1 (Or.inl rfl) hmax
  · exact h.complete_after_maximum_pad horder 2 (Or.inr rfl) hmax

end Pro22TwoClans
