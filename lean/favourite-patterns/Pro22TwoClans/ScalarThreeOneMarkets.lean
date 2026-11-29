import Pro22TwoClans.ScalarThreeOneTurnover

/-! Literal two-active-packet markets, with the remaining physical
cores bare.  A whole chooser pays every actual deletion of the other
packet, including deletion of an observer-zero good.
                                          -/

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo

section

variable {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
  {lower : Agent → ℝ} {X : Agent → Finset Good}
variable (h : ScalarThreeOneContext w B base low lower X)

include h

theorem ScalarThreeOneContext.turnover_blocks
    (i j : Agent) (e : Equiv.Perm Agent) (hei : e i = 0) (hej : e j = 1)
    (K L : Finset (Fin 5)) (r : Agent) :
    pooledTurnover X e i j (packet base low 0 K) (packet base low 1 L) r = packet base low 0 K ∨
    pooledTurnover X e i j (packet base low 0 K) (packet base low 1 L) r = packet base low 1 L ∨
    pooledTurnover X e i j (packet base low 0 K) (packet base low 1 L) r = {base 2} ∨
    pooledTurnover X e i j (packet base low 0 K) (packet base low 1 L) r = {base 3} := by
  by_cases hri : r = i
  · exact Or.inl (by simp [pooledTurnover,hri])
  by_cases hrj : r = j
  · subst r
    exact Or.inr (Or.inl (by simp [pooledTurnover,hri]))
  have h0 : e r ≠ 0 := fun he => hri (e.injective (he.trans hei.symm))
  have h1 : e r ≠ 1 := fun he => hrj (e.injective (he.trans hej.symm))
  have hb : e r = 2 ∨ e r = 3 := by
    have hcases (k : Agent) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
      fin_cases k <;> decide
    rcases hcases (e r) with q0 | q1 | q2 | q3
    · exact False.elim (h0 q0)
    · exact False.elim (h1 q1)
    · exact Or.inl q2
    · exact Or.inr q3
  rcases hb with hb | hb
  · have heq := h.bare_packet 2 (by decide) (by decide)
    exact Or.inr (Or.inr (Or.inl (by simp [pooledTurnover,hri,hrj,hb,heq])))
  · have heq := h.bare_packet 3 (by decide) (by decide)
    exact Or.inr (Or.inr (Or.inr (by simp [pooledTurnover,hri,hrj,hb,heq])))

theorem ScalarThreeOneContext.finish_active_pair
    (i j : Agent) (hij : i ≠ j) (e : Equiv.Perm Agent) (hei : e i = 0) (hej : e j = 1)
    (K L : Finset (Fin 5)) (hd : Disjoint K L) (hc : K.card + L.card = 5)
    (hiQ : HeadBound w i (packet base low 1 L) (price w base low i 0 K))
    (hjP : HeadBound w j (packet base low 0 K) (price w base low j 1 L))
    (hP : ∀ r, r ≠ i → r ≠ j → HeadBound w r (packet base low 0 K) (value w r (X r)))
    (hQ : ∀ r, r ≠ i → r ≠ j → HeadBound w r (packet base low 1 L) (value w r (X r)))
    (hother : ∀ r, r ≠ i → r ≠ j → value w r (X r) ≤ value w r (X (e r))) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  let Y := pooledTurnover X e i j (packet base low 0 K) (packet base low 1 L)
  have hY := h.turnover_state i j e hei hej K L hd
  have hload : physicalLoad Y = 9 := by rw [h.turnover_load i j hij e hei hej,hc]
  refine ⟨Y,hY.complete hload,?_,hY.cores⟩
  apply h.turnover_efx i j e hei hej K L
  · intro r g hg
    by_cases hri : r = i
    · subst r
      simpa [pooledTurnover] using value_erase_le w h.nonnegative i _ g hg
    by_cases hrj : r = j
    · subst r
      simpa [pooledTurnover,hij.symm,packet_value h.inventory] using hjP g hg
    · simpa [pooledTurnover,hri,hrj] using (hP r hri hrj g hg).trans (hother r hri hrj)
  · intro r g hg
    by_cases hri : r = i
    · subst r
      simpa [pooledTurnover,packet_value h.inventory] using hiQ g hg
    by_cases hrj : r = j
    · subst r
      simpa [pooledTurnover,hij.symm] using value_erase_le w h.nonnegative j _ g hg
    · simpa [pooledTurnover,hri,hrj] using (hQ r hri hrj g hg).trans (hother r hri hrj)

theorem ScalarThreeOneContext.choose_active_pair
    (i j : Agent) (hij : i ≠ j) (e : Equiv.Perm Agent) (hei : e i = 0) (hej : e j = 1)
    (K L : Finset (Fin 5)) (hd : Disjoint K L) (hc : K.card + L.card = 5)
    (hiQ : HeadBound w i (packet base low 1 L) (price w base low i 0 K))
    (hiP : HeadBound w i (packet base low 0 K) (price w base low i 1 L))
    (hP : ∀ r, r ≠ i → r ≠ j → HeadBound w r (packet base low 0 K) (value w r (X r)))
    (hQ : ∀ r, r ≠ i → r ≠ j → HeadBound w r (packet base low 1 L) (value w r (X r)))
    (hother : ∀ r, r ≠ i → r ≠ j → value w r (X r) ≤ value w r (X (e r))) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  classical
  by_cases hchoice : price w base low j 0 K ≤ price w base low j 1 L
  · apply h.finish_active_pair i j hij e hei hej K L hd hc hiQ ?_ hP hQ hother
    intro g hg
    have hh := value_erase_le w h.nonnegative j (packet base low 0 K) g hg
    rw [packet_value h.inventory] at hh
    exact hh.trans hchoice
  have hchoice' : price w base low j 1 L ≤ price w base low j 0 K := (lt_of_not_ge hchoice).le
  let Y := pooledTurnover X e i j (packet base low 0 K) (packet base low 1 L)
  let Z : Agent → Finset Good := fun r => Y (Equiv.swap i j r)
  have hY := h.turnover_state i j e hei hej K L hd
  have hZ := hY.permute (Equiv.swap i j)
  have hload : physicalLoad Z = 9 := by
    rw [physicalLoad_permute,h.turnover_load i j hij e hei hej,hc]
  have hZi : Z i = packet base low 1 L := by simp [Z,Y,pooledTurnover,hij.symm]
  have hZj : Z j = packet base low 0 K := by simp [Z,Y,pooledTurnover]
  have hZother (r : Agent) (hri : r ≠ i) (hrj : r ≠ j) : Z r = X (e r) := by
    simp [Z,Y,Equiv.swap_apply_of_ne_of_ne hri hrj,pooledTurnover,hri,hrj]
  refine ⟨Z,hZ.complete hload,?_,hZ.cores⟩
  apply two_packets_two_bare_literalEFX w h.nonnegative _ _ (base 2) (base 3) Z
    (fun r => h.turnover_blocks i j e hei hej K L (Equiv.swap i j r))
  · intro r g hg
    by_cases hri : r = i
    · subst r
      rw [hZi,packet_value h.inventory]
      exact hiP g hg
    by_cases hrj : r = j
    · subst r
      rw [hZj]
      exact value_erase_le w h.nonnegative j _ g hg
    · rw [hZother r hri hrj]
      exact (hP r hri hrj g hg).trans (hother r hri hrj)
  · intro r g hg
    by_cases hri : r = i
    · subst r
      rw [hZi]
      exact value_erase_le w h.nonnegative i _ g hg
    by_cases hrj : r = j
    · subst r
      rw [hZj,packet_value h.inventory]
      have hh := value_erase_le w h.nonnegative j (packet base low 1 L) g hg
      rw [packet_value h.inventory] at hh
      exact hh.trans hchoice'
    · rw [hZother r hri hrj]
      exact (hQ r hri hrj g hg).trans (hother r hri hrj)

end

end Pro22TwoClans
