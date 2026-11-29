import EFXFourThird.ShiftedHallComplete

/-!
# The higher-cap weak-D cross-paid two-scalar hinge

Source: `three-anchors-weak-d-ordinary-two-scalar-hinge.md` at
`21ec19824fc1bc2f7b8c2d1597c4aaee30ecfc24`.

This module uses the definitions of checkpoint
`e0352b41ca42c8fd1c59106c1cd0d36727fd04b2`. It proves only the
C-capped hinge. It contains no lower-detached-cap implementation.

All guards quantify over actual physical deletions. In particular a
zero-valued deleted good is still tested. The physical labels supplied
to the theorem may have tied prices, and no uniqueness of a favorite
or of a greatest outside label is assumed.

Replay status: source not yet checked in Lean 4.36.0 / Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` in this environment.
-/

namespace Pro211HigherCap

open EFXFourThird EFXThirdMethod.Foundation

theorem complete_permute_packets
    {X Y : Agent → Finset Good} (h : Complete X) (e : Agent ≃ Agent)
    (he : ∀ i, Y i = X (e i)) : Complete Y := by
  intro g
  obtain ⟨i, hi, hu⟩ := h g
  refine ⟨e.symm i, ?_, ?_⟩
  · change g ∈ Y (e.symm i)
    rwa [he, Equiv.apply_symm_apply]
  · intro j hj
    change g ∈ Y j at hj
    apply e.injective
    rw [Equiv.apply_symm_apply]
    rw [he] at hj
    exact hu (e j) hj

/-- Literal verification for three actual packets opposite a bare x.
The six cross-comparisons, the bare observer's three guards, and
nonnegativity suffice; self-comparisons and deletion of x are explicit. -/
theorem finish_three_packets
    {v : Valuation} {x : Good} (hn : Nonnegative v)
    (B C D : Finset Good)
    (stock : Complete (![{x}, B, C, D] : Agent → Finset Good))
    (aB : ∀ g ∈ B, value v 0 (B.erase g) ≤ v 0 x)
    (aC : ∀ g ∈ C, value v 0 (C.erase g) ≤ v 0 x)
    (aD : ∀ g ∈ D, value v 0 (D.erase g) ≤ v 0 x)
    (bC : ∀ g ∈ C, value v 1 (C.erase g) ≤ value v 1 B)
    (bD : ∀ g ∈ D, value v 1 (D.erase g) ≤ value v 1 B)
    (cB : ∀ g ∈ B, value v 2 (B.erase g) ≤ value v 2 C)
    (cD : ∀ g ∈ D, value v 2 (D.erase g) ≤ value v 2 C)
    (dB : ∀ g ∈ B, value v 3 (B.erase g) ≤ value v 3 D)
    (dC : ∀ g ∈ C, value v 3 (C.erase g) ≤ value v 3 D) :
    HasCompleteEFX v := by
  let X : Agent → Finset Good := ![{x}, B, C, D]
  refine ⟨X, stock, ?_⟩
  intro i j g hg
  fin_cases j
  · have h : g = x := by simpa [X] using hg
    subst g
    simpa [X, value] using value_nonnegative v hn i (X i)
  · change g ∈ B at hg
    fin_cases i
    · simpa [X, value] using aB g hg
    · exact value_erase_le v hn 1 B g hg
    · exact cB g hg
    · exact dB g hg
  · change g ∈ C at hg
    fin_cases i
    · simpa [X, value] using aC g hg
    · exact bC g hg
    · exact value_erase_le v hn 2 C g hg
    · exact dC g hg
  · change g ∈ D at hg
    fin_cases i
    · simpa [X, value] using aD g hg
    · exact bD g hg
    · exact cD g hg
    · exact value_erase_le v hn 3 D g hg

/-- The precise chooser mechanism of the weak-D hinge. C cuts T/W,
D cuts T/N, and each cutter guards the third packet. If B's greater
whole among T/W buys N's heads, B chooses it. Otherwise B receives N,
C receives W and D receives T. No favorite-price assumption at B
is needed for this purely packet-level implication. -/
theorem cross_scalar_three_packets_complete
    {v : Valuation} {x : Good} (hn : Nonnegative v)
    (T W N : Finset Good)
    (stock : Complete (![{x}, N, W, T] : Agent → Finset Good))
    (aT : ∀ g ∈ T, value v 0 (T.erase g) ≤ v 0 x)
    (aW : ∀ g ∈ W, value v 0 (W.erase g) ≤ v 0 x)
    (aN : ∀ g ∈ N, value v 0 (N.erase g) ≤ v 0 x)
    (cScalar : ScalarIsEFX v 2 T W)
    (cNT : ∀ g ∈ N, value v 2 (N.erase g) ≤ value v 2 T)
    (cNW : ∀ g ∈ N, value v 2 (N.erase g) ≤ value v 2 W)
    (dScalar : ScalarIsEFX v 3 T N)
    (dWT : ∀ g ∈ W, value v 3 (W.erase g) ≤ value v 3 T)
    (dWN : ∀ g ∈ W, value v 3 (W.erase g) ≤ value v 3 N) :
    HasCompleteEFX v := by
  classical
  by_cases hChoice : ∀ g ∈ N, value v 1 (N.erase g) ≤
      max (value v 1 T) (value v 1 W)
  · rcases le_total (value v 1 W) (value v 1 T) with hWT | hTW
    · have physical : Complete (![{x}, T, W, N] : Agent → Finset Good) := by
        apply complete_permute_packets stock (Equiv.swap (1 : Agent) 3)
        intro i
        fin_cases i <;> rfl
      refine finish_three_packets hn T W N physical aT aW aN
        (fun g hg => (value_erase_le v hn 1 W g hg).trans hWT)
        ?_ cScalar.1 cNW dScalar.1 dWN
      intro g hg
      simpa only [max_eq_left hWT] using hChoice g hg
    · have physical : Complete (![{x}, W, T, N] : Agent → Finset Good) := by
        apply complete_permute_packets stock
          ((Equiv.swap (1 : Agent) 2).trans (Equiv.swap (1 : Agent) 3))
        intro i
        fin_cases i <;> rfl
      refine finish_three_packets hn W T N physical aW aT aN
        (fun g hg => (value_erase_le v hn 1 T g hg).trans hTW)
        ?_ cScalar.2 cNT dWN dScalar.1
      intro g hg
      simpa only [max_eq_right hTW] using hChoice g hg
  · push Not at hChoice
    obtain ⟨g, hg, hDebt⟩ := hChoice
    have hWhole : max (value v 1 T) (value v 1 W) < value v 1 N :=
      hDebt.trans_le (value_erase_le v hn 1 N g hg)
    have hT : value v 1 T ≤ value v 1 N :=
      (le_max_left _ _).trans hWhole.le
    have hW : value v 1 W ≤ value v 1 N :=
      (le_max_right _ _).trans hWhole.le
    exact finish_three_packets hn N W T stock aN aW aT
      (fun t ht => (value_erase_le v hn 1 W t ht).trans hW)
      (fun t ht => (value_erase_le v hn 1 T t ht).trans hT)
      cNW cScalar.1 dScalar.2 dWT

/-- The exact weak-D two-scalar hinge from the pinned hand proof.

P is the physical native D-top pair {p,q}. The two physical pairs
{a,f} and {d,e} partition S = L − P. C's outside maximum is a;
e is C-guarding. D needs only the displayed two actual prices:

* max(a_D,f_D) ≤ (P_D − z_D) + d_D;
* P_D − z_D ≤ a_D + f_D.

In particular there is no blanket one-pad surplus, no D pure-three
cap, no raw-P purchase at B, and no y/z price ordering at A.
The resulting allocation assigns all nine goods. -/
theorem two_scalar_hinge_complete
    {v : Valuation} {x y z p q a d e f : Good}
    (ctx : OrientedThreeAnchors v x y z)
    (capC : NativePurePairCap v 2 y (threeTails x y z))
    (native : TopTwo v 3 (threeTails x y z) p q)
    (nativePaid : v 3 z ≤ value v 3 ({p,q} : Finset Good))
    (outside : ScalarStock (threeTails x y z \ ({p,q} : Finset Good))
      ({a,f} : Finset Good) ({d,e} : Finset Good))
    (af : a ≠ f) (de : d ≠ e)
    (aMax : ∀ t ∈ threeTails x y z \ ({p,q} : Finset Good), v 2 t ≤ v 2 a)
    (smallGap : v 2 y - v 2 z < v 2 a)
    (cGuard : v 2 a - (v 2 y - v 2 z) ≤ v 2 e)
    (dForward : max (v 3 a) (v 3 f) ≤
      value v 3 ({p,q} : Finset Good) - v 3 z + v 3 d)
    (dReverse : value v 3 ({p,q} : Finset Good) - v 3 z ≤ v 3 a + v 3 f) :
    HasCompleteEFX v := by
  classical
  let L := threeTails x y z
  let P : Finset Good := {p,q}
  let S := L \ P
  let U : Finset Good := {a,f}
  let V : Finset Good := {d,e}
  let T := insert z U
  let W : Finset Good := {y,e}
  let N := insert d P
  have outside' : ScalarStock S U V := outside
  have pSub : P ⊆ L := native.pair_subset
  have pCard : P.card = 2 := native.pair_size
  have uCard : U.card = 2 := by simp [U, Finset.card_insert_of_notMem, af]
  have aS : a ∈ S := outside'.left_subset (by simp [U])
  have fS : f ∈ S := outside'.left_subset (by simp [U])
  have dS : d ∈ S := outside'.right_subset (by simp [V])
  have eS : e ∈ S := outside'.right_subset (by simp [V])
  have uSub : U ⊆ L := fun t ht => (Finset.mem_sdiff.mp (outside'.left_subset ht)).1
  have aL : a ∈ L := (Finset.mem_sdiff.mp aS).1
  have fL : f ∈ L := (Finset.mem_sdiff.mp fS).1
  have dL : d ∈ L := (Finset.mem_sdiff.mp dS).1
  have eL : e ∈ L := (Finset.mem_sdiff.mp eS).1
  have dNoP : d ∉ P := (Finset.mem_sdiff.mp dS).2
  have eNoP : e ∉ P := (Finset.mem_sdiff.mp eS).2
  have dNoU : d ∉ U := Finset.disjoint_left.mp outside'.disjoint.symm (by simp [V])
  have eNoU : e ∉ U := Finset.disjoint_left.mp outside'.disjoint.symm (by simp [V])
  have zNoU : z ∉ U := fun ht => (threeTails_avoids (uSub ht)).2.2 rfl
  have ye : y ≠ e := (threeTails_avoids eL).2.1.symm
  have wCard : W.card = 2 := by simp [W, Finset.card_insert_of_notMem, ye]
  have nCard : N.card = 3 := by rw [Finset.card_insert_of_notMem dNoP, pCard]
  have nSub : N ⊆ L := by
    intro t ht
    rcases Finset.mem_insert.mp ht with he | hp
    · rw [he]
      exact dL
    · exact pSub hp
  have neDisjoint : Disjoint N ({e} : Finset Good) := by
    apply Finset.disjoint_left.mpr
    intro t ht he
    have htEq : t = e := Finset.mem_singleton.mp he
    subst t
    rcases Finset.mem_insert.mp ht with hed | hp
    · exact de hed.symm
    · exact eNoP hp
  have nuDisjoint : Disjoint N U := by
    apply Finset.disjoint_left.mpr
    intro t ht hu
    rcases Finset.mem_insert.mp ht with htd | hp
    · exact dNoU (htd ▸ hu)
    · exact (Finset.mem_sdiff.mp (outside'.left_subset hu)).2 hp
  have euDisjoint : Disjoint ({e} : Finset Good) U :=
    Finset.disjoint_singleton_left.mpr eNoU
  have physical : Complete (![{x}, N, W, T] : Agent → Finset Good) := by
    apply complete_three_anchor_layout ctx.xy ctx.xz ctx.yz N ({e} : Finset Good) U
      nSub (Finset.singleton_subset_iff.mpr eL) uSub
      neDisjoint nuDisjoint euDisjoint
    rw [nCard, uCard]
    simp
  have wValue (i : Agent) : value v i W = v i y + v i e :=
    value_physical_pair v i ye
  have tValue (i : Agent) : value v i T = v i z + (v i a + v i f) := by
    rw [value_insert v i z U zNoU, value_physical_pair v i af]
  have nValue (i : Agent) : value v i N = v i d + value v i P :=
    value_insert v i d P dNoP
  have sharedPair (i : Agent) (hi : i = 0 ∨ i = 1)
      (Q : Finset Good) (hQ : Q ⊆ L) (hQc : Q.card = 2) :
      value v i Q ≤ v i x :=
    (three_anchors_shared_pure_pair_caps ctx.nonnegative x y z ctx.xy ctx.xz ctx.yz
      ctx.no_seed i hi Q hQ hQc).le
  have outsideMixed (i : Agent) (hi : i = 0 ∨ i = 1)
      (t : Good) (ht : t ∈ S) : v i z + v i t ≤ v i x := by
    obtain ⟨htL, htP⟩ := Finset.mem_sdiff.mp ht
    by_contra! hCost
    exact htP (three_anchors_paid_pair_contains_paid_pad ctx.nonnegative x y z
      ctx.xy ctx.xz ctx.yz ctx.no_seed hi (Or.inr rfl) htL hCost.le
      P pSub pCard nativePaid)
  have aT : ∀ g ∈ T, value v 0 (T.erase g) ≤ v 0 x := by
    apply literal_insert_pair_heads 0 U z (v 0 x) uCard zNoU
      (sharedPair 0 (Or.inl rfl) U uSub uCard)
    intro t ht
    exact outsideMixed 0 (Or.inl rfl) t (outside'.left_subset ht)
  have aW : ∀ g ∈ W, value v 0 (W.erase g) ≤ v 0 x :=
    small_bundle_head_le_favorite v ctx.nonnegative 0 x (ctx.favorites 0) W wCard.le
  have aN : ∀ g ∈ N, value v 0 (N.erase g) ≤ v 0 x := by
    intro g hg
    apply sharedPair 0 (Or.inl rfl) (N.erase g)
      ((Finset.erase_subset _ _).trans nSub)
    rw [Finset.card_erase_of_mem hg, nCard]
  have cTfloor : v 2 y ≤ value v 2 T := by
    rw [tValue]
    linarith [ctx.nonnegative 2 f]
  have cWfloor : v 2 y ≤ value v 2 W := by
    rw [wValue]
    linarith [ctx.nonnegative 2 e]
  have cNhead : ∀ g ∈ N, value v 2 (N.erase g) ≤ v 2 y := by
    intro g hg
    apply capC (N.erase g) ((Finset.erase_subset _ _).trans nSub)
    rw [Finset.card_erase_of_mem hg, nCard]
  have cScalar : ScalarIsEFX v 2 T W := by
    constructor
    · apply literal_insert_pair_heads 2 U z (value v 2 W) uCard zNoU
        ((capC U uSub uCard).trans cWfloor)
      intro t ht
      have hMax := aMax t (outside'.left_subset ht)
      rw [wValue]
      linarith
    · intro g hg
      exact (small_bundle_head_le_favorite v ctx.nonnegative 2 y (ctx.favorites 2)
        W wCard.le g hg).trans cTfloor
  have pN : value v 3 P ≤ value v 3 N := by
    rw [nValue]
    linarith [ctx.nonnegative 3 d]
  have pT : value v 3 P ≤ value v 3 T := by
    rw [tValue]
    change value v 3 P - v 3 z ≤ v 3 a + v 3 f at dReverse
    linarith
  have dTfloor : v 3 z ≤ value v 3 T := by
    rw [tValue]
    linarith [ctx.nonnegative 3 a, ctx.nonnegative 3 f]
  have dNfloor : v 3 z ≤ value v 3 N := nativePaid.trans pN
  have dScalar : ScalarIsEFX v 3 T N := by
    constructor
    · apply literal_insert_pair_heads 3 U z (value v 3 N) uCard zNoU
        ((native.value_maximal uSub uCard).trans pN)
      intro t ht
      have hMax : v 3 t ≤ max (v 3 a) (v 3 f) := by
        rcases Finset.mem_insert.mp ht with he | he
        · rw [he]
          exact le_max_left _ _
        · rw [Finset.mem_singleton.mp he]
          exact le_max_right _ _
      have hForward := hMax.trans dForward
      change v 3 t ≤ value v 3 P - v 3 z + v 3 d at hForward
      rw [nValue]
      linarith
    · intro g hg
      have hSize : (N.erase g).card = 2 := by
        rw [Finset.card_erase_of_mem hg, nCard]
      exact (native.value_maximal ((Finset.erase_subset _ _).trans nSub) hSize).trans pT
  apply cross_scalar_three_packets_complete ctx.nonnegative T W N physical
    aT aW aN cScalar
    (fun g hg => (cNhead g hg).trans cTfloor)
    (fun g hg => (cNhead g hg).trans cWfloor) dScalar
  · intro g hg
    exact (small_bundle_head_le_favorite v ctx.nonnegative 3 z (ctx.favorites 3)
      W wCard.le g hg).trans dTfloor
  · intro g hg
    exact (small_bundle_head_le_favorite v ctx.nonnegative 3 z (ctx.favorites 3)
      W wCard.le g hg).trans dNfloor

end Pro211HigherCap
