import Pro22TwoClans.ScalarThreeOneSetup
import Pro22TwoClans.ScalarTwoTwoTurnover

/-! Pooled two-source recuts for the 3+1 occupancy.  New packets may
trade old physical lows across the source boundary.  The other two
actual cores stay bare, including along nontrivial old paths.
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

theorem ScalarThreeOneContext.cross_paths (i j : Agent)
    (hi : ¬ Relation.ReflTransGen (StrictWholeEnvy w X) 0 i)
    (hj : ¬ Relation.ReflTransGen (StrictWholeEnvy w X) 1 j) :
    i ≠ j ∧ ∃ e : Equiv.Perm Agent, e i = 0 ∧ e j = 1 ∧
      ∀ k, k ≠ i → k ≠ j → value w k (X k) ≤ value w k (X (e k)) := by
  have hTi := (h.source_reach i).resolve_left hi
  have hSj := (h.source_reach j).resolve_right hj
  have hij : i ≠ j := by intro he; exact hi (he.symm ▸ hSj)
  obtain ⟨L,hL,hcL,hlast⟩ := scalar_simple_path_of_reach hSj
  obtain ⟨M,hM,hcM,mlast⟩ := scalar_simple_path_of_reach hTi
  have hdis : ∀ k, k ∈ 0 :: L → k ∉ 1 :: M := by
    intro k hk hk'
    have hleft := (scalar_path_reaches_member (StrictWholeEnvy w X) 0 L hcL k hk).1
    have hright := (scalar_path_reaches_member (StrictWholeEnvy w X) 1 M hcM k hk').2
    apply hi
    simpa only [mlast] using hleft.trans hright
  obtain ⟨e,hej,hei,hother⟩ := crossed_scalar_path_permutation w X 0 1 L M hL hM hcL hcM hdis
  refine ⟨hij,e,by simpa only [mlast] using hei,by simpa only [hlast] using hej,?_⟩
  intro k hki hkj
  exact hother k (by simpa only [hlast] using hkj) (by simpa only [mlast] using hki)

theorem ScalarThreeOneContext.cross_T_root (i : Agent)
    (hr : Relation.ReflTransGen (StrictWholeEnvy w X) 1 i) :
    i ≠ 0 ∧ ∃ e : Equiv.Perm Agent, e i = 0 ∧ e 0 = 1 ∧
      ∀ k, k ≠ i → k ≠ 0 → value w k (X k) ≤ value w k (X (e k)) := by
  have hi0 : i ≠ 0 := by
    intro hi
    exact (by decide : (1 : Agent) ≠ 0)
      (source_reachable_only_itself w X 1 0 h.source_zero (hi ▸ hr))
  obtain ⟨M,hnd,hchain,hlast⟩ := scalar_simple_path_of_reach hr
  have hzero : (0 : Agent) ∉ 1 :: M := by
    intro hz
    have hh := (scalar_path_reaches_member (StrictWholeEnvy w X) 1 M hchain 0 hz).1
    exact (by decide : (1 : Agent) ≠ 0)
      (source_reachable_only_itself w X 1 0 h.source_zero hh)
  have hd : ∀ k, k ∈ (0 :: ([] : List Agent)) → k ∉ 1 :: M := by
    intro k hk
    have he : k = 0 := by simpa using hk
    simpa [he] using hzero
  obtain ⟨e,he0,hei,hother⟩ := crossed_scalar_path_permutation w X 0 1 [] M
    (by simp) hnd (by simp) hchain hd
  refine ⟨hi0,e,by simpa only [hlast] using hei,by simpa using he0,?_⟩
  intro k hki hk0
  exact hother k (by simpa using hk0) (by simpa only [hlast] using hki)

theorem ScalarThreeOneContext.cross_S_root (j : Agent)
    (hr : Relation.ReflTransGen (StrictWholeEnvy w X) 0 j) :
    (1 : Agent) ≠ j ∧ ∃ e : Equiv.Perm Agent, e 1 = 0 ∧ e j = 1 ∧
      ∀ k, k ≠ 1 → k ≠ j → value w k (X k) ≤ value w k (X (e k)) := by
  have hj1 : j ≠ 1 := by
    intro hj
    exact (by decide : (0 : Agent) ≠ 1)
      (source_reachable_only_itself w X 0 1 h.source_one (hj ▸ hr))
  obtain ⟨L,hnd,hchain,hlast⟩ := scalar_simple_path_of_reach hr
  have hone : (1 : Agent) ∉ 0 :: L := by
    intro ho
    have hh := (scalar_path_reaches_member (StrictWholeEnvy w X) 0 L hchain 1 ho).1
    exact (by decide : (0 : Agent) ≠ 1)
      (source_reachable_only_itself w X 0 1 h.source_one hh)
  have hd : ∀ k, k ∈ 0 :: L → k ∉ (1 :: ([] : List Agent)) := by
    intro k hk hk'
    have he : k = 1 := by simpa using hk'
    exact hone (he ▸ hk)
  obtain ⟨e,hej,he1,hother⟩ := crossed_scalar_path_permutation w X 0 1 L []
    hnd (by simp) hchain (by simp) hd
  refine ⟨hj1.symm,e,by simpa using he1,by simpa only [hlast] using hej,?_⟩
  intro k hk1 hkj
  exact hother k (by simpa only [hlast] using hkj) (by simpa using hk1)

theorem ScalarThreeOneContext.turnover_eq_layout
    (i j : Agent) (e : Equiv.Perm Agent) (hei : e i = 0) (hej : e j = 1)
    (K L : Finset (Fin 5)) :
    pooledTurnover X e i j (packet base low 0 K) (packet base low 1 L) =
      scalarLayoutBy base low e (turnPads i j K L) := by
  funext k
  by_cases hki : k = i
  · subst k
    simp [pooledTurnover,scalarLayoutBy,turnPads,packet,hei]
  by_cases hkj : k = j
  · subst k
    simp [pooledTurnover,scalarLayoutBy,turnPads,packet,hki,hej]
  have h0 : e k ≠ 0 := fun he => hki (e.injective (he.trans hei.symm))
  have h1 : e k ≠ 1 := fun he => hkj (e.injective (he.trans hej.symm))
  simp [pooledTurnover,scalarLayoutBy,turnPads,hki,hkj,h.bare_packet (e k) h0 h1]

theorem ScalarThreeOneContext.turnover_state
    (i j : Agent) (e : Equiv.Perm Agent) (hei : e i = 0) (hej : e j = 1)
    (K L : Finset (Fin 5)) (hd : Disjoint K L) :
    PartialCoreState B (pooledTurnover X e i j (packet base low 0 K) (packet base low 1 L)) := by
  rw [h.turnover_eq_layout i j e hei hej]
  exact h.inventory.layoutBy e e.bijective _ (turnPads_disjoint i j K L hd)

theorem ScalarThreeOneContext.turnover_load
    (i j : Agent) (hij : i ≠ j) (e : Equiv.Perm Agent) (hei : e i = 0) (hej : e j = 1)
    (K L : Finset (Fin 5)) :
    physicalLoad (pooledTurnover X e i j (packet base low 0 K) (packet base low 1 L)) =
      K.card + L.card + 4 := by
  rw [h.turnover_eq_layout i j e hei hej,h.inventory.layoutBy_load e e.bijective,
    turnPads_count i j hij]

theorem ScalarThreeOneContext.turnover_efx
    (i j : Agent) (e : Equiv.Perm Agent) (hei : e i = 0) (hej : e j = 1)
    (K L : Finset (Fin 5))
    (hP : ∀ r, HeadBound w r (packet base low 0 K)
      (value w r (pooledTurnover X e i j (packet base low 0 K) (packet base low 1 L) r)))
    (hQ : ∀ r, HeadBound w r (packet base low 1 L)
      (value w r (pooledTurnover X e i j (packet base low 0 K) (packet base low 1 L) r))) :
    LiteralEFX w (pooledTurnover X e i j (packet base low 0 K) (packet base low 1 L)) := by
  apply two_packets_two_bare_literalEFX w h.nonnegative _ _ (base 2) (base 3) _ _ hP hQ
  intro r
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

theorem ScalarThreeOneContext.no_turnover_gain
    (i j : Agent) (hij : i ≠ j) (e : Equiv.Perm Agent) (hei : e i = 0) (hej : e j = 1)
    (K L : Finset (Fin 5)) (hd : Disjoint K L) (hc : K.card + L.card ≤ 4)
    (hE : LiteralEFX w (pooledTurnover X e i j (packet base low 0 K) (packet base low 1 L)))
    (hi : value w i (X i) ≤ price w base low i 0 K)
    (hj : value w j (X j) ≤ price w base low j 1 L)
    (hstrict : value w i (X i) < price w base low i 0 K ∨
      value w j (X j) < price w base low j 1 L)
    (hother : ∀ k, k ≠ i → k ≠ j → value w k (X k) ≤ value w k (X (e k))) : False := by
  let Y := pooledTurnover X e i j (packet base low 0 K) (packet base low 1 L)
  have gains (r : Agent) : value w r (X r) ≤ value w r (Y r) := by
    by_cases hri : r = i
    · subst r
      simpa [Y,pooledTurnover,packet_value h.inventory] using hi
    by_cases hrj : r = j
    · subst r
      simpa [Y,pooledTurnover,hij.symm,packet_value h.inventory] using hj
    · simpa [Y,pooledTurnover,hri,hrj] using hother r hri hrj
  apply h.maximum.no_strict_receipt (h.turnover_state i j e hei hej K L hd) hE
    (by rw [h.turnover_load i j hij e hei hej]; omega) gains
  rcases hstrict with hh | hh
  · exact ⟨i,by simpa [Y,pooledTurnover,packet_value h.inventory] using hh⟩
  · exact ⟨j,by simpa [Y,pooledTurnover,hij.symm,packet_value h.inventory] using hh⟩

theorem ScalarThreeOneContext.no_old_paid_turnover_gain
    (i j : Agent) (hij : i ≠ j) (e : Equiv.Perm Agent) (hei : e i = 0) (hej : e j = 1)
    (K L : Finset (Fin 5)) (hd : Disjoint K L) (hc : K.card + L.card ≤ 4)
    (hP : OldPaidHeads w X (packet base low 0 K))
    (hQ : OldPaidHeads w X (packet base low 1 L))
    (hi : value w i (X i) ≤ price w base low i 0 K)
    (hj : value w j (X j) ≤ price w base low j 1 L)
    (hstrict : value w i (X i) < price w base low i 0 K ∨
      value w j (X j) < price w base low j 1 L)
    (hother : ∀ k, k ≠ i → k ≠ j → value w k (X k) ≤ value w k (X (e k))) : False := by
  apply h.no_turnover_gain i j hij e hei hej K L hd hc ?_ hi hj hstrict hother
  apply pooled_turnover_literalEFX w X h.maximum.eligible.2.1 e i j _ _ hP hQ
  intro r
  by_cases hri : r = i
  · subst r
    simpa [pooledTurnover,packet_value h.inventory] using hi
  by_cases hrj : r = j
  · subst r
    simpa [pooledTurnover,hij.symm,packet_value h.inventory] using hj
  · simpa [pooledTurnover,hri,hrj] using hother r hri hrj

end

end Pro22TwoClans
