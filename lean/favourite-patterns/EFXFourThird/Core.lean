import ThirdMethodPartial

/-!
  Shared interface for the independent 4 × 9 third-method Lean port.
  Source: 02-four-agents-nine-goods/04-third-method-extension/complete-4x9.md
  at commit 21ec19824fc1bc2f7b8c2d1597c4aaee30ecfc24.
-/

namespace EFXFourThird

open EFXThirdMethod.Foundation

abbrev Agent := Fin 4
abbrev Good := Fin 9
abbrev Valuation := Agent → Good → ℝ

/-- Temporary type of the exact same-method 3 × 8 theorem. A proof of this type
  must be passed explicitly to any later module requiring it. -/
abbrev ThreeEndpoint : Prop :=
  ∀ v : Fin 3 → Fin 8 → ℝ, Nonnegative v → HasCompleteEFX v

/-- Select the first maximizing label under the fixed physical Fin order. -/
def Canonical (v : Valuation) (i : Agent) (p : Good) : Prop :=
  Favorite v i p ∧ ∀ g : Good, Favorite v i g → p ≤ g

theorem exists_canonical (v : Valuation) (i : Agent) : ∃ p, Canonical v i p := by
  classical
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset Good)
    (v i) Finset.univ_nonempty
  let S := (Finset.univ : Finset Good).filter (fun g => v i g = v i p)
  have hS : S.Nonempty := by
    exact ⟨p, by simp [S]⟩
  obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image S (fun g : Good => g) hS
  have hvq : v i q = v i p := (Finset.mem_filter.mp hq).2
  refine ⟨q, ?_, ?_⟩
  · intro g
    rw [hvq]
    exact hmax g (Finset.mem_univ g)
  · intro g hg
    apply hmin g
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ g, le_antisymm (hmax g (Finset.mem_univ g)) (hg p)⟩

theorem exists_canonical_profile (v : Valuation) :
    ∃ p : Agent → Good, ∀ i, Canonical v i (p i) := by
  classical
  choose p hp using exists_canonical v
  exact ⟨p, hp⟩

def imageCard (p : Agent → Good) : ℕ :=
  ((Finset.univ : Finset Agent).image p).card

def hasTripleFiber (p : Agent → Good) : Prop :=
  ∃ g : Good, ((Finset.univ : Finset Agent).filter (fun i => p i = g)).card = 3

/-- Fixed five-pattern denominator. The two-favorite splits use the physical
  fiber of size three to distinguish 3+1 from 2+2. -/
inductive Pattern (p : Agent → Good) : Prop
  | distinct : imageCard p = 4 → Pattern p
  | pairAndTwo : imageCard p = 3 → Pattern p
  | twoPairs : imageCard p = 2 → ¬ hasTripleFiber p → Pattern p
  | tripleAndOne : imageCard p = 2 → hasTripleFiber p → Pattern p
  | allShared : imageCard p = 1 → Pattern p

theorem classify (p : Agent → Good) : Pattern p := by
  classical
  have hlo : 0 < imageCard p := by
    apply Finset.card_pos.mpr
    exact ⟨p 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩⟩
  have hhi : imageCard p ≤ 4 := by
    unfold imageCard
    simpa using (Finset.card_image_le (s := (Finset.univ : Finset Agent)) (f := p))
  by_cases h4 : imageCard p = 4
  · exact Pattern.distinct h4
  by_cases h3 : imageCard p = 3
  · exact Pattern.pairAndTwo h3
  by_cases h2 : imageCard p = 2
  · by_cases ht : hasTripleFiber p
    · exact Pattern.tripleAndOne h2 ht
    · exact Pattern.twoPairs h2 ht
  · exact Pattern.allShared (by omega)

end EFXFourThird
