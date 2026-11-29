import Pro22TwoClans.ScalarThreeOneCrossCollisionLayoutsAstra

set_option maxHeartbeats 12000000
set_option maxRecDepth 4000

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo

section

variable {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
  {lower : Agent → ℝ} {X : Agent → Finset Good}
variable (h : CrossCollisionPrices w B base low lower X)

include h

/-- Complete the last collision by spending its actual greatest
physical deletion head. Ties use the fixed physical deletion-label
order; no positivity of a deleted low is assumed. -/
theorem CrossCollisionPrices.complete :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  classical
  by_cases hF : ∀ i, i = 1 ∨ i = 2 → price w base low i 0 {3,4} ≤ w i (base 2)
  · by_cases hG : ∀ k : Fin 5, collisionHead w base low 2 k ≤ w 2 (base 3)
    · exact h.complete_G_guard (hF 1 (Or.inl rfl)) hG
    let A : Finset (Fin 5) := Finset.univ
    obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image A (collisionHead w base low 2) (by simp [A])
    let T := A.filter (fun k => collisionHead w base low 2 k = collisionHead w base low 2 m)
    let label : Fin 5 → Good := fun k => low (![4,0,3,2,1] k)
    have hT : T.Nonempty := ⟨m,by simp [T,hm]⟩
    obtain ⟨k,hk,_⟩ := Finset.exists_min_image T label hT
    have he := (Finset.mem_filter.mp hk).2
    have hmax' (l : Fin 5) : collisionHead w base low 2 l ≤ collisionHead w base low 2 k := by
      rw [he]
      exact hmax l (by simp [A])
    have hgain : w 2 (base 3) < collisionHead w base low 2 k := by
      by_contra! hn
      exact hG (fun l => (hmax' l).trans hn)
    have h0 := hmax' 0
    have h1 := hmax' 1
    have h2 := hmax' 2
    have h3 := hmax' 3
    have h4 := hmax' 4
    fin_cases k
    · exact h.spend_C_head 3 0 4 (Or.inl ⟨rfl,rfl,rfl⟩)
        (by simpa [collisionHead] using hgain)
        (by simpa [collisionHead] using h3) (by simpa [collisionHead] using h4)
    · exact h.spend_C_head 3 4 0 (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))
        (by simpa [collisionHead] using hgain)
        (by simpa [collisionHead] using h3) (by simpa [collisionHead] using h4)
    · exact h.spend_C_head 0 4 3 (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩))
        (by simpa [collisionHead] using hgain)
        (by simpa [collisionHead] using h3) (by simpa [collisionHead] using h4)
    · exact h.spend_D_head 1 2 (Or.inl ⟨rfl,rfl⟩) (hF 1 (Or.inl rfl))
        (by simpa [collisionHead] using hgain) (by simpa [collisionHead] using h0)
        (by simpa [collisionHead] using h1) (by simpa [collisionHead] using h2)
    · exact h.spend_D_head 2 1 (Or.inr ⟨rfl,rfl⟩) (hF 1 (Or.inl rfl))
        (by simpa [collisionHead] using hgain) (by simpa [collisionHead] using h0)
        (by simpa [collisionHead] using h1) (by simpa [collisionHead] using h2)
  · push_neg at hF
    obtain ⟨i,hi,hbad⟩ := hF
    exact h.spend_plain_free i hi hbad

end

end Pro22TwoClans
