import Pro4AllShared.EightGraphSafeTwoRemaining
import Pro4AllShared.EightGraphSafeTwoReduce
import Pro4AllShared.EightGraphSafeTwoTiedRefund

/-! The exact remaining field after total reduction into the actual
outside-pair holder with a weakly dearer physical zero-path refund.
Equality is sent to the same checked allocations, not an unsafe callback. -/
namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

def UnsafeTCompletionTarget : Prop :=
  ∀ {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t : Agent} {x : Good},
    Nonnegative v → (∀ i, Favorite v i e) → IsLocalFloor v e f →
    EightMaximum v e f X r t x → SeedSource v X t →
    (∃ U a, MarkDebt v X x t U a) → HasCompleteEFX v

def SafeTwoWeakQTarget : Prop :=
  ∀ {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B K : Agent} {x p q m : Good},
    Nonnegative v → (∀ i, Favorite v i e) → IsLocalFloor v e f →
    EightMaximum v e f X r t x → SeedSource v X t →
    B ≠ r → B ≠ t → SeedSource v X B →
    X B = {p,q} → p ≠ q → v B x ≤ v B q →
    (∀ i a, a ∈ X t → v i a + v i x ≤ value v i (X i)) →
    m ∈ X t →
    value v B (X B) < value v B (insert x ((X t).erase m)) →
    MarkDebt v X x B K p →
    Relation.TransGen (StrictWholeEnvy v X) t K →
    ∀ (σ : Equiv.Perm Agent), σ K = t → σ B = B →
    (∀ i, i ≠ K → σ i ≠ i → StrictWholeEnvy v X i (σ i)) →
    ∀ (i : Agent), i ≠ B → i ≠ K → i ≠ σ.symm r →
    ∀ a ∈ (X t).erase m,
      value v i (X (σ i)) < v i q + v i a → HasCompleteEFX v

theorem safeTwo_of_weak_q
    (finish : SafeTwoWeakQTarget) : SafeTwoTarget := by
  intro v e f X r t B K x p m hn he hf hm hT hBr hBt hB hmix hmT hcrop hp hpath
  have hCard : (X B).card = 2 := by simpa [hBt] using hm.state.sizes B hBr
  obtain ⟨q, hpq, hP⟩ := Seven.pair_repr (X B) hCard hp.2.1
  have hq : q ∈ X B := by simp [hP]
  apply hm.complete_safe_two_of_q_holder_refund hn he hf hBr hBt hP hpq hB hmT
    hcrop hp hpath hmix
  intro σ hσK hσB hguard i hiB hiK hiE a ha hdebt
  have hqx := hm.pair_free_price_le_atom hn hf hBr hBt hq
  exact finish hn he hf hm hT hBr hBt hB hP hpq hqx hmix hmT hcrop
    hp hpath σ hσK hσB hguard i hiB hiK hiE a ha hdebt

#print axioms safeTwo_of_weak_q

end Pro4AllShared
