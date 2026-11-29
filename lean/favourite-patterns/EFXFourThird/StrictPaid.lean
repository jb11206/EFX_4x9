import EFXFourThird.RoleNormal

/-! Strict paid support for the pinned two-clan proof. The finite limit
step is written as a positive finite minimum of actual failed comparisons. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

/-- A uniform positive lower bound over finitely many coordinates. -/
private theorem finite_positive_minimum {A : Type*} [Finite A]
    (f : A → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ f i := by
  classical
  let : Fintype A := Fintype.ofFinite A
  by_cases h : Nonempty A
  · obtain ⟨j, _, hj⟩ := Finset.exists_min_image (Finset.univ : Finset A) f
        ⟨Classical.choice h, Finset.mem_univ _⟩
    exact ⟨f j, hf j, fun i => hj i (Finset.mem_univ i)⟩
  · exact ⟨1, by norm_num, fun i => False.elim (h ⟨i⟩)⟩

/-- Perturb only each row's designated native atom, not physical custody. -/
def liftNative (v : Valuation) (p : Agent → Good) (ε : ℝ) : Valuation :=
  fun i g => v i g + if g = p i then ε else 0

theorem liftNative_favorite_strict
    {v : Valuation} {p : Agent → Good} {ε : ℝ}
    (hp : ∀ i, Favorite v i (p i)) (hε : 0 < ε) :
    ∀ i g, g ≠ p i → liftNative v p ε i g < liftNative v p ε i (p i) := by
  intro i g h
  have hf := hp i g
  simp [liftNative, h]
  linarith

theorem liftNative_nonnegative
    {v : Valuation} {p : Agent → Good} {ε : ℝ}
    (hn : Nonnegative v) (hε : 0 ≤ ε) : Nonnegative (liftNative v p ε) := by
  intro i g
  unfold liftNative
  split
  · exact add_nonneg (hn i g) hε
  · simp [hn i g]

theorem liftNative_bundle
    (v : Valuation) (p : Agent → Good) (ε : ℝ) (i : Agent) (T : Finset Good) :
    value (liftNative v p ε) i T =
      value v i T + if p i ∈ T then ε else 0 := by
  classical
  unfold liftNative value
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']

/-- Stable support: for small changes, the new weak-paid pure pairs are
exactly the original strict-paid pure pairs. All prices and ties are exact. -/
theorem liftNative_stable_paid_support
    (v : Valuation) (p : Agent → Good) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε, 0 < ε → ε < δ →
      ∀ (i : Agent) (T : Finset Good), p i ∉ T →
        ((liftNative v p ε) i (p i) ≤ value (liftNative v p ε) i T ↔
          v i (p i) < value v i T) ∧
        ((liftNative v p ε) i (p i) < value (liftNative v p ε) i T ↔
          v i (p i) < value v i T) := by
  classical
  let S : Type := Agent × Finset Good
  let f (j : S) : ℝ := if v j.1 (p j.1) < value v j.1 j.2 then
    value v j.1 j.2 - v j.1 (p j.1) else 1
  have hf (j : S) : 0 < f j := by
    unfold f
    split <;> linarith
  obtain ⟨δ, hδ, hmin⟩ := finite_positive_minimum f hf
  refine ⟨δ,hδ,?_⟩
  intro ε hε heδ i T hT
  rw [liftNative_bundle, ite_eq_right hT, add_zero]
  simp only [liftNative, eq_self, ite_true]
  have strong (h : v i (p i) < value v i T) :
      v i (p i) + ε < value v i T := by
    have hg := hmin (i,T)
    change δ ≤ (if v i (p i) < value v i T then value v i T - v i (p i) else 1) at hg
    rw [ite_eq_left h] at hg
    linarith
  exact ⟨⟨fun h => by linarith, fun h => (strong h).le⟩,
    ⟨fun h => by linarith, strong⟩⟩

/-- Finite-limit recovery for literal EFX: if every sufficiently small
native perturbation has a complete allocation, one persists at the original
prices. The proof uses the uniform minimum of actual physical veto margins. -/
theorem complete_efx_of_small_native_lifts
    (v : Valuation) (p : Agent → Good) (δ : ℝ) (hδ : 0 < δ)
    (h : ∀ ε, 0 < ε → ε < δ → HasCompleteEFX (liftNative v p ε)) :
    HasCompleteEFX v := by
  classical
  by_contra hn
  let A := {X : Agent → Finset Good // Complete X}
  have hd : ∀ X : A, ∃ i j a, a ∈ X.val j ∧
      value v i (X.val i) < value v i ((X.val j).erase a) := by
    intro X
    by_contra hh
    apply hn
    refine ⟨X.val, X.property, ?_⟩
    intro i j a ha
    by_contra! hf
    exact hh ⟨i,j,a,ha,hf⟩
  choose i j a hmem hveto using hd
  let gap (X : A) : ℝ := value v (i X) ((X.val (j X)).erase (a X))
    - value v (i X) (X.val (i X))
  have hpos (X : A) : 0 < gap X := sub_pos.mpr (hveto X)
  obtain ⟨η, hη, hmin⟩ := finite_positive_minimum gap hpos
  let ε := min (δ / 2) (η / 2)
  have he : 0 < ε := lt_min (by linarith) (by linarith)
  have heδ : ε < δ := (min_le_left _ _).trans_lt (by linarith)
  have heη : ε < η := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨X,hX,hE⟩ := h ε he heδ
  let Z : A := ⟨X,hX⟩
  have hpay := hE (i Z) (j Z) (a Z) (hmem Z)
  rw [liftNative_bundle, liftNative_bundle] at hpay
  have hre : gap Z ≤ ε := by
    change value v (i Z) ((X (j Z)).erase (a Z)) - value v (i Z) (X (i Z)) ≤ ε
    split at hpay <;> split at hpay <;> linarith
  exact (not_lt_of_ge ((hmin Z).trans hre)) heη


/-- The strict-graph reduction for a fixed selected favorite profile.
The argument parameter is the as-yet separate strict-support case proof;
this lemma is only the tie reduction, not an existence theorem. -/
theorem reduce_to_strict_paid_support
    (v : Valuation) (p : Agent → Good)
    (hn : Nonnegative v) (hp : ∀ i, Favorite v i (p i))
    (strict_case : ∀ w : Valuation, Nonnegative w →
      (∀ i g, g ≠ p i → w i g < w i (p i)) →
      (∀ i (T : Finset Good), p i ∉ T → w i (p i) ≠ value w i T) →
      HasCompleteEFX w) : HasCompleteEFX v := by
  obtain ⟨δ, hδ, hs⟩ := liftNative_stable_paid_support v p
  apply complete_efx_of_small_native_lifts v p δ hδ
  intro ε hε hε'
  apply strict_case _ (liftNative_nonnegative hn hε.le) (liftNative_favorite_strict hp hε)
  intro i T hT he
  obtain ⟨hweak, hstrict⟩ := hs ε hε hε' i T hT
  exact (ne_of_lt (hstrict.mpr (hweak.mp he.le))) he

end EFXFourThird
