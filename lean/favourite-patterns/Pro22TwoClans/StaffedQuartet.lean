import Pro22TwoClans.StaffedSetup

/-!
The literal pure-quartet spend and chooser in the staffed hand route.
All actual deletion heads, including zero-valued deleted labels, are tested.
                                                
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

/-- Spend a native Y debt on an actual three-head of the quartet.
The omitted physical good is assigned with the other native y anchor. -/
theorem staffed_quartet_actual_head_spend
    {v : Valuation} (hn : Nonnegative v) (x y : Good)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    (A B Q : Finset Good)
    (hc : Complete (![A,B,Q,{y}] : Agent → Finset Good))
    (hAc : A.card ≤ 2) (hBc : B.card ≤ 2) (hQc : Q.card = 4)
    (hA : v 0 x ≤ value v 0 A) (hB : v 1 x ≤ value v 1 B)
    (hAQ : ∀ g ∈ Q, Buys v 0 A (Q.erase g))
    (hBQ : ∀ g ∈ Q, Buys v 1 B (Q.erase g))
    (hY : ∀ i : Agent, i = 2 ∨ i = 3 → ∀ T : Finset Good,
      T ⊆ Q → T.card = 2 → value v i T ≤ v i y)
    (j : Agent) (hj : j = 2 ∨ j = 3) (g : Good) (hg : g ∈ Q)
    (hpay : v j y ≤ value v j (Q.erase g)) : HasCompleteEFX v := by
  classical
  let R := Q.erase g
  let D : Finset Good := insert g {y}
  have hRc : R.card = 3 := by rw [Finset.card_erase_of_mem hg,hQc]
  have hDc : D.card ≤ 2 := Finset.card_le_two
  have hDy (i : Agent) : v i y ≤ value v i D :=
    Finset.single_le_sum (fun a _ => hn i a) (by simp [D])
  have hRhead (i : Agent) (hi : i = 2 ∨ i = 3) :
      HeadBound v i R (v i y) := by
    intro a ha
    apply hY i hi (R.erase a) ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
    rw [Finset.card_erase_of_mem ha,hRc]
  have mk (X : Agent → Finset Good) (k : Agent)
      (hstock : Complete X) (hX0 : X 0 = A) (hX1 : X 1 = B)
      (hXk : X k = R)
      (hsmall : ∀ i, i ≠ k → (X i).card ≤ 2)
      (hfloor : ∀ i, v i (twoClanAnchors x y i) ≤ value v i (X i)) :
      HasCompleteEFX v := by
    refine ⟨X,hstock,?_⟩
    intro i l a ha
    by_cases hl : l = k
    · subst l
      rw [hXk] at ha ⊢
      fin_cases i
      · change value v 0 (R.erase a) ≤ value v 0 (X 0)
        rw [hX0]
        exact hAQ g hg a ha
      · change value v 1 (R.erase a) ≤ value v 1 (X 1)
        rw [hX1]
        exact hBQ g hg a ha
      · exact (hRhead 2 (Or.inl rfl) a ha).trans (hfloor 2)
      · exact (hRhead 3 (Or.inr rfl) a ha).trans (hfloor 3)
    · exact (small_bundle_head_le_favorite v hn i (twoClanAnchors x y i)
        (hp i) (X l) (hsmall l hl) a ha).trans (hfloor i)
  have hstock := complete_move_last_atom hc hg
  rcases hj with rfl | rfl
  · apply mk (![A,B,R,D]) 2 hstock rfl rfl rfl
    · intro i hi
      fin_cases i
      · exact hAc
      · exact hBc
      · exact False.elim (hi rfl)
      · exact hDc
    · intro i
      fin_cases i
      · exact hA
      · exact hB
      · exact hpay
      · exact hDy 3
  · apply mk (![A,B,D,R]) 3 (complete_swap_last hstock) rfl rfl rfl
    · intro i hi
      fin_cases i
      · exact hAc
      · exact hBc
      · exact hDc
      · exact False.elim (hi rfl)
    · intro i
      fin_cases i
      · exact hA
      · exact hB
      · exact hDy 2
      · exact hpay

/-- The stronger whole-three-head guards specialize the actual-head
spend without excluding any physical deletion. -/
theorem staffed_quartet_head_spend
    {v : Valuation} (hn : Nonnegative v) (x y : Good)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    (A B Q : Finset Good)
    (hc : Complete (![A,B,Q,{y}] : Agent → Finset Good))
    (hAc : A.card ≤ 2) (hBc : B.card ≤ 2) (hQc : Q.card = 4)
    (hA : v 0 x ≤ value v 0 A) (hB : v 1 x ≤ value v 1 B)
    (hAQ : Buys v 0 A Q) (hBQ : Buys v 1 B Q)
    (hY : ∀ i : Agent, i = 2 ∨ i = 3 → ∀ T : Finset Good,
      T ⊆ Q → T.card = 2 → value v i T ≤ v i y)
    (j : Agent) (hj : j = 2 ∨ j = 3) (g : Good) (hg : g ∈ Q)
    (hpay : v j y ≤ value v j (Q.erase g)) : HasCompleteEFX v := by
  exact staffed_quartet_actual_head_spend hn x y hp A B Q hc hAc hBc hQc hA hB
    (fun a ha b hb => (value_erase_le v hn 0 (Q.erase a) b hb).trans (hAQ a ha))
    (fun a ha b hb => (value_erase_le v hn 1 (Q.erase a) b hb).trans (hBQ a ha))
    hY j hj g hg hpay

/-- Complete the staffed pure-quartet chooser with the actual head spend.
The quartet need not pay row 1's native floor: failure of that floor
assigns the native paid pair to row 1 and the quartet to row 0. -/
theorem staffed_guarded_quartet_market
    {v : Valuation} (hn : Nonnegative v) (x y : Good)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    (A Q N : Finset Good)
    (hc : Complete (![A,Q,N,{y}] : Agent → Finset Good))
    (hAc : A.card ≤ 2) (hNc : N.card ≤ 2) (hQc : Q.card = 4)
    (hA0 : v 0 x ≤ value v 0 A) (hA1 : v 1 x ≤ value v 1 A)
    (hQ0 : v 0 x ≤ value v 0 Q) (hN1 : v 1 x ≤ value v 1 N)
    (h0AQ : Buys v 0 A Q) (h1NQ : Buys v 1 N Q)
    (hY : ∀ i : Agent, i = 2 ∨ i = 3 → ∀ T : Finset Good,
      T ⊆ Q → T.card = 2 → value v i T ≤ v i y) : HasCompleteEFX v := by
  classical
  by_contra hno
  have hYQ (i : Agent) (hi : i = 2 ∨ i = 3) : HeadBound v i Q (v i y) := by
    intro g hg
    by_contra! hdebt
    exact hno (staffed_quartet_head_spend hn x y hp A N Q
      (complete_swap_middle hc) hAc hNc hQc hA0 hN1 h0AQ h1NQ hY
      i hi g hg hdebt.le)
  have h0AN : Buys v 0 A N := buys_pair_from_native_floor hn 0 x (hp 0) hNc hA0
  have h0QN : Buys v 0 Q N := buys_pair_from_native_floor hn 0 x (hp 0) hNc hQ0
  have h0QA : Buys v 0 Q A := buys_pair_from_native_floor hn 0 x (hp 0) hAc hQ0
  have h1NA : Buys v 1 N A := buys_pair_from_native_floor hn 1 x (hp 1) hAc hN1
  have h1AN : Buys v 1 A N := buys_pair_from_native_floor hn 1 x (hp 1) hNc hA1
  apply hno
  apply three_packet_market hn A Q N y hc
  · exact Or.inl ⟨h0QN,h0QA,h1NQ,h1NA⟩
  · exact Or.inl ⟨h0AN,h0AQ,h1NA,h1NQ⟩
  · by_cases hQ1 : v 1 x ≤ value v 1 Q
    · exact Or.inl ⟨h0AQ,h0AN,
        buys_pair_from_native_floor hn 1 x (hp 1) hAc hQ1,
        buys_pair_from_native_floor hn 1 x (hp 1) hNc hQ1⟩
    · have hQA : value v 1 Q ≤ value v 1 A := (lt_of_not_ge hQ1).le.trans hA1
      exact Or.inr ⟨h0QA,h0QN,buys_of_whole_le hn 1 hQA,h1AN⟩
  · exact small_bundle_head_le_favorite v hn 3 y (hp 3) A hAc
  · exact hYQ 3 (Or.inr rfl)
  · exact small_bundle_head_le_favorite v hn 3 y (hp 3) N hNc

end Pro22TwoClans
