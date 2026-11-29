import EFXFourThird.PaddedNativePWideBalanced

/-! The three exhaustive actual deletions used for the B-price comparison
on the P-wide side of the pinned padded-native manuscript. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem padded_native_p_wide_actual_head_shapes
    {v : Valuation} (i : Agent) {P : Finset Good} {f e : Good}
    (hP : P.card = 2) (hf : f ∉ P) (he : e ∉ P) (hef : e ≠ f)
    (W : Finset Good) (hw : W = insert e (insert f P)) :
    ∀ g ∈ W, value v i (W.erase g) = value v i (insert f P) ∨
      value v i (W.erase g) = value v i (insert e P) ∨
      ∃ p ∈ P, value v i (W.erase g) = v i e + v i f + v i p := by
  subst W
  intro g hg
  by_cases hge : g = e
  · subst g
    have heP : e ∉ insert f P := by simp [hef,he]
    rw [Finset.erase_insert heP]
    exact Or.inl rfl
  rw [Finset.erase_insert_of_ne (Ne.symm hge)]
  have hg' := (Finset.mem_insert.mp hg).resolve_left hge
  by_cases hgf : g = f
  · subst g
    rw [Finset.erase_insert hf]
    exact Or.inr (Or.inl rfl)
  rw [Finset.erase_insert_of_ne (Ne.symm hgf)]
  have gP := (Finset.mem_insert.mp hg').resolve_left hgf
  have pc : (P.erase g).card = 1 := by rw [Finset.card_erase_of_mem gP,hP]
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp pc
  have pm : p ∈ P := Finset.mem_of_mem_erase (show p ∈ P.erase g by simp [hp])
  have eN : e ∉ insert f (P.erase g) :=
    fun h => (Finset.mem_insert.mp h).elim hef (fun h => he (Finset.mem_of_mem_erase h))
  have fN : f ∉ P.erase g := fun h => hf (Finset.mem_of_mem_erase h)
  refine Or.inr (Or.inr ⟨p,pm,?_⟩)
  rw [value_insert _ _ _ _ eN,value_insert _ _ _ _ fN,hp]
  simp only [value,Finset.sum_singleton]
  ring

end EFXFourThird

/-! The actual B-maximum head and the two receipts required by the
opposite balanced orientation of the pinned P-wide proof. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem padded_native_p_wide_B_low_short_price
    {v : Valuation} {y a f e : Good} {P : Finset Good}
    (hn : Nonnegative v) (hP : P.card = 2) (hf : f ∉ P) (he : e ∉ P) (hef : e ≠ f)
    (order : v 1 e ≤ v 1 f) (ceiling : ∀ p ∈ P, v 1 p ≤ v 1 y)
    (tariff : v 1 y + v 1 e + v 1 f < value v 1 P ∨ v 1 e + v 1 f < v 1 a)
    (W : Finset Good) (hw : W = insert e (insert f P))
    (low : ∃ g ∈ W, v 1 y + v 1 a < value v 1 (W.erase g)) :
    v 1 y + v 1 a < value v 1 (insert f P) ∧
    v 1 y + v 1 e ≤ value v 1 (insert f P) ∧
    ∀ g ∈ W, value v 1 (W.erase g) ≤ value v 1 (insert f P) := by
  have hF := value_insert v 1 f P hf
  have hE := value_insert v 1 e P he
  have cheap : value v 1 (insert e P) ≤ value v 1 (insert f P) := by linarith
  have shapes := padded_native_p_wide_actual_head_shapes (v := v) 1 hP hf he hef W hw
  obtain ⟨g,hg,hg'⟩ := low
  rcases tariff with raw | mixed
  · have cover : ∀ t ∈ W, value v 1 (W.erase t) ≤ value v 1 (insert f P) := by
      intro t ht
      rcases shapes t ht with h | h | ⟨p,hp,h⟩
      · rw [h]
      · rw [h]; exact cheap
      · rw [h]; linarith [ceiling p hp,hn 1 f]
    exact ⟨lt_of_lt_of_le hg' (cover g hg),by linarith [hn 1 f],cover⟩
  · have strong : v 1 y + v 1 a < value v 1 (insert f P) := by
      rcases shapes g hg with h | h | ⟨p,hp,h⟩
      · rwa [h] at hg'
      · rw [h] at hg'; exact hg'.trans_le cheap
      · rw [h] at hg'; linarith [ceiling p hp]
    refine ⟨strong,by linarith [hn 1 f],?_⟩
    intro t ht
    rcases shapes t ht with h | h | ⟨p,hp,h⟩
    · rw [h]
    · rw [h]; exact cheap
    · rw [h]; linarith [ceiling p hp]

end EFXFourThird
