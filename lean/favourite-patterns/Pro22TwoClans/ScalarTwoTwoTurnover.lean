import Pro22TwoClans.ScalarTwoTwoContext

/-!
# Actual crossed paths and two-packet physical turnovers

Source cores are delivered to the specified opposite endpoints.  Every
remaining row receives its successor's old bare physical core.  The
low sets may be recut across the original source boundary.

                                         
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

namespace ScalarTwoTwo

variable {w : Valuation} {priority : Equiv.Perm Agent}
  {C D F G a b c d q : Good} {X : Agent → Finset Good}

/-- A fixed S-exclusive witness can cross every actual T-cone path,
including a path whose endpoint is also reachable from S. -/
theorem Config.cross_reaches (h : Config w priority C D F G a b c d q X)
    (i j : Agent)
    (hTi : Relation.ReflTransGen (StrictWholeEnvy w X) 1 i)
    (hSj : Relation.ReflTransGen (StrictWholeEnvy w X) 0 j)
    (hnoTj : ¬ Relation.ReflTransGen (StrictWholeEnvy w X) 1 j) :
    i ≠ j ∧ ∃ e : Equiv.Perm Agent, e i = 0 ∧ e j = 1 ∧
      ∀ k, k ≠ i → k ≠ j → value w k (X k) ≤ value w k (X (e k)) := by
  have hij : i ≠ j := by
    intro he
    exact hnoTj (he ▸ hTi)
  obtain ⟨L,hL,hcL,hlast⟩ := scalar_simple_path_of_reach hSj
  obtain ⟨M,hM,hcM,mlast⟩ := scalar_simple_path_of_reach hTi
  have hdis : ∀ k, k ∈ 0 :: L → k ∉ 1 :: M := by
    intro k hk hk'
    have hleft := (scalar_path_reaches_member (StrictWholeEnvy w X) 1 M hcM k hk').1
    have hright := (scalar_path_reaches_member (StrictWholeEnvy w X) 0 L hcL k hk).2
    apply hnoTj
    simpa only [hlast] using hleft.trans hright
  obtain ⟨e,hej,hei,hother⟩ := crossed_scalar_path_permutation w X 0 1 L M hL hM hcL hcM hdis
  refine ⟨hij,e,by simpa only [mlast] using hei,by simpa only [hlast] using hej,?_⟩
  intro k hki hkj
  exact hother k (by simpa only [hlast] using hkj) (by simpa only [mlast] using hki)

theorem Config.cross_paths (h : Config w priority C D F G a b c d q X)
    (i j : Agent)
    (hi : ¬ Relation.ReflTransGen (StrictWholeEnvy w X) 0 i)
    (hj : ¬ Relation.ReflTransGen (StrictWholeEnvy w X) 1 j) :
    i ≠ j ∧ ∃ e : Equiv.Perm Agent, e i = 0 ∧ e j = 1 ∧
      ∀ k, k ≠ i → k ≠ j → value w k (X k) ≤ value w k (X (e k)) := by
  have hTi := h.opposite_reach i hi
  have hSj := h.opposite_reach' j hj
  have hij : i ≠ j := by
    intro he
    exact hi (he.symm ▸ hSj)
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

theorem Config.cross_T_root (h : Config w priority C D F G a b c d q X)
    (i : Agent) (hr : Relation.ReflTransGen (StrictWholeEnvy w X) 1 i) :
    i ≠ 0 ∧ ∃ e : Equiv.Perm Agent, e i = 0 ∧ e 0 = 1 ∧
      ∀ k, k ≠ i → k ≠ 0 → value w k (X k) ≤ value w k (X (e k)) := by
  have hi0 : i ≠ 0 := by
    intro hi
    have hh := source_reachable_only_itself w X 1 0 h.sourceS (hi ▸ hr)
    exact (by decide : (1 : Agent) ≠ 0) hh
  obtain ⟨M,hnd,hchain,hlast⟩ := scalar_simple_path_of_reach hr
  have hzero : (0 : Agent) ∉ 1 :: M := by
    intro hz
    have hh := (scalar_path_reaches_member (StrictWholeEnvy w X) 1 M hchain 0 hz).1
    exact (by decide : (1 : Agent) ≠ 0)
      (source_reachable_only_itself w X 1 0 h.sourceS hh)
  have hd : ∀ k, k ∈ (0 :: ([] : List Agent)) → k ∉ 1 :: M := by
    intro k hk
    have he : k = 0 := by simpa using hk
    simpa [he] using hzero
  obtain ⟨e,he0,hei,hother⟩ := crossed_scalar_path_permutation w X 0 1 [] M
    (by simp) hnd (by simp) hchain hd
  refine ⟨hi0,e,by simpa only [hlast] using hei,by simpa using he0,?_⟩
  intro k hki hk0
  exact hother k (by simpa using hk0) (by simpa only [hlast] using hki)

def turnPads (i j : Agent) (K L : Finset (Fin 5)) : Agent → Finset (Fin 5) :=
  fun k => if k = i then K else if k = j then L else ∅

theorem turnPads_disjoint (i j : Agent) (K L : Finset (Fin 5))
    (hKL : Disjoint K L) :
    ∀ r s, r ≠ s → Disjoint (turnPads i j K L r) (turnPads i j K L s) := by
  intro r s hrs
  by_cases hri : r = i
  · subst r
    by_cases hsj : s = j
    · subst s
      simpa [turnPads,hrs.symm] using hKL
    · simp [turnPads,hrs.symm,hsj]
  by_cases hrj : r = j
  · subst r
    by_cases hsi : s = i
    · subst s
      simpa [turnPads,hri,hrs.symm] using hKL.symm
    · simp [turnPads,hri,hsi,hrs.symm]
  · simp [turnPads,hri,hrj]

theorem turnPads_count (i j : Agent) (hij : i ≠ j) (K L : Finset (Fin 5)) :
    (∑ k : Agent, (turnPads i j K L k).card) = K.card + L.card := by
  fin_cases i <;> fin_cases j <;>
    simp_all [turnPads,Fin.sum_univ_four,add_comm,add_left_comm,add_assoc]

theorem Config.turnover_eq_layout (h : Config w priority C D F G a b c d q X)
    (i j : Agent) (e : Equiv.Perm Agent) (hei : e i = 0) (hej : e j = 1)
    (K L : Finset (Fin 5)) :
    pooledTurnover X e i j (packet (bases C D F G) (lows a b c d q) 0 K)
      (packet (bases C D F G) (lows a b c d q) 1 L) =
      scalarLayoutBy (bases C D F G) (lows a b c d q) e (turnPads i j K L) := by
  funext k
  by_cases hki : k = i
  · subst k
    simp [pooledTurnover,scalarLayoutBy,turnPads,packet,hei]
  by_cases hkj : k = j
  · subst k
    simp [pooledTurnover,scalarLayoutBy,turnPads,packet,hki,hej]
  have h0 : e k ≠ 0 := fun he => hki (e.injective (he.trans hei.symm))
  have h1 : e k ≠ 1 := fun he => hkj (e.injective (he.trans hej.symm))
  have hnil : oldPads (e k) = ∅ := by
    generalize heq : e k = t at *
    fin_cases t <;> simp_all [oldPads]
  simp [pooledTurnover,scalarLayoutBy,turnPads,hki,hkj,h.old_packet,hnil,packet]

theorem Config.turnover_state (h : Config w priority C D F G a b c d q X)
    (i j : Agent) (e : Equiv.Perm Agent) (hei : e i = 0) (hej : e j = 1)
    (K L : Finset (Fin 5)) (hd : Disjoint K L) :
    PartialCoreState {C,D,F,G}
      (pooledTurnover X e i j (packet (bases C D F G) (lows a b c d q) 0 K)
        (packet (bases C D F G) (lows a b c d q) 1 L)) := by
  rw [h.turnover_eq_layout i j e hei hej]
  exact h.inventory.layoutBy e e.bijective _ (turnPads_disjoint i j K L hd)

theorem Config.turnover_load (h : Config w priority C D F G a b c d q X)
    (i j : Agent) (hij : i ≠ j) (e : Equiv.Perm Agent) (hei : e i = 0) (hej : e j = 1)
    (K L : Finset (Fin 5)) :
    physicalLoad
      (pooledTurnover X e i j (packet (bases C D F G) (lows a b c d q) 0 K)
        (packet (bases C D F G) (lows a b c d q) 1 L)) = K.card + L.card + 4 := by
  rw [h.turnover_eq_layout i j e hei hej,h.inventory.layoutBy_load e e.bijective,
    turnPads_count i j hij]

/-- No other positive invoice survives a crossed source turnover: the
remaining two physical cores are genuinely bare. -/
theorem Config.turnover_efx (h : Config w priority C D F G a b c d q X)
    (i j : Agent) (e : Equiv.Perm Agent) (hei : e i = 0) (hej : e j = 1)
    (K L : Finset (Fin 5))
    (hP : ∀ r, HeadBound w r (packet (bases C D F G) (lows a b c d q) 0 K)
      (value w r (pooledTurnover X e i j
        (packet (bases C D F G) (lows a b c d q) 0 K)
        (packet (bases C D F G) (lows a b c d q) 1 L) r)))
    (hQ : ∀ r, HeadBound w r (packet (bases C D F G) (lows a b c d q) 1 L)
      (value w r (pooledTurnover X e i j
        (packet (bases C D F G) (lows a b c d q) 0 K)
        (packet (bases C D F G) (lows a b c d q) 1 L) r))) :
    LiteralEFX w (pooledTurnover X e i j
      (packet (bases C D F G) (lows a b c d q) 0 K)
      (packet (bases C D F G) (lows a b c d q) 1 L)) := by
  apply two_packets_two_bare_literalEFX w h.nonnegative _ _ F G _ _ hP hQ
  intro r
  by_cases hri : r = i
  · exact Or.inl (by simp [pooledTurnover,hri])
  by_cases hrj : r = j
  · subst r
    exact Or.inr (Or.inl (by simp [pooledTurnover,hri]))
  have h0 : e r ≠ 0 := fun he => hri (e.injective (he.trans hei.symm))
  have h1 : e r ≠ 1 := fun he => hrj (e.injective (he.trans hej.symm))
  have hb : X (e r) = {F} ∨ X (e r) = {G} := by
    generalize heq : e r = t at *
    fin_cases t <;> simp_all [h.shape]
  rcases hb with hb | hb
  · exact Or.inr (Or.inr (Or.inl (by simp [pooledTurnover,hri,hrj,hb])))
  · exact Or.inr (Or.inr (Or.inr (by simp [pooledTurnover,hri,hrj,hb])))

/-- A crossed desired C packet and desired D packet cannot both retain
all literal old budgets at an at-most-four-used turnover. -/
theorem Config.no_cross_gain (h : Config w priority C D F G a b c d q X)
    (i j : Agent) (hij : i ≠ j) (e : Equiv.Perm Agent) (hei : e i = 0) (hej : e j = 1)
    (K L : Finset (Fin 5)) (hd : Disjoint K L) (hc : K.card + L.card ≤ 4)
    (hP : OldPaidHeads w X (packet (bases C D F G) (lows a b c d q) 0 K))
    (hQ : OldPaidHeads w X (packet (bases C D F G) (lows a b c d q) 1 L))
    (hi : value w i (X i) < price w (bases C D F G) (lows a b c d q) i 0 K)
    (hj : value w j (X j) < price w (bases C D F G) (lows a b c d q) j 1 L)
    (hother : ∀ k, k ≠ i → k ≠ j → value w k (X k) ≤ value w k (X (e k))) : False := by
  let Y := pooledTurnover X e i j
    (packet (bases C D F G) (lows a b c d q) 0 K)
    (packet (bases C D F G) (lows a b c d q) 1 L)
  have gains (r : Agent) : value w r (X r) ≤ value w r (Y r) := by
    by_cases hri : r = i
    · subst r
      simpa [Y,pooledTurnover,packet_value h.inventory] using hi.le
    by_cases hrj : r = j
    · subst r
      simpa [Y,pooledTurnover,hij.symm,packet_value h.inventory] using hj.le
    · simpa [Y,pooledTurnover,hri,hrj] using hother r hri hrj
  have he := pooled_turnover_literalEFX w X h.maximum.efx e i j _ _ hP hQ gains
  apply h.bounded.no_strict_receipt (h.turnover_state i j e hei hej K L hd) he
    (by rw [h.turnover_load i j hij e hei hej]; omega) gains
  exact ⟨i,by simpa [Y,pooledTurnover,packet_value h.inventory] using hi⟩

/-- Only one endpoint may lose.  Its actual new receipt is checked
against both active packets, and the earlier fixed-priority winner
survives coordinatewise restoration from any smaller physical seed. -/
theorem Config.no_turnover_later_loss (h : Config w priority C D F G a b c d q X)
    (i j : Agent) (hij : i ≠ j) (e : Equiv.Perm Agent) (hei : e i = 0) (hej : e j = 1)
    (K L : Finset (Fin 5)) (hd : Disjoint K L) (hc : K.card + L.card ≤ 4)
    (hP : OldPaidHeads w X (packet (bases C D F G) (lows a b c d q) 0 K))
    (hQ : OldPaidHeads w X (packet (bases C D F G) (lows a b c d q) 1 L))
    (winner later : Agent) (horder : priority.symm winner < priority.symm later)
    (hgains : ∀ r, r ≠ later → value w r (X r) ≤ value w r
      (pooledTurnover X e i j (packet (bases C D F G) (lows a b c d q) 0 K)
        (packet (bases C D F G) (lows a b c d q) 1 L) r))
    (hstrict : value w winner (X winner) < value w winner
      (pooledTurnover X e i j (packet (bases C D F G) (lows a b c d q) 0 K)
        (packet (bases C D F G) (lows a b c d q) 1 L) winner))
    (hlP : HeadBound w later (packet (bases C D F G) (lows a b c d q) 0 K)
      (value w later (pooledTurnover X e i j
        (packet (bases C D F G) (lows a b c d q) 0 K)
        (packet (bases C D F G) (lows a b c d q) 1 L) later)))
    (hlQ : HeadBound w later (packet (bases C D F G) (lows a b c d q) 1 L)
      (value w later (pooledTurnover X e i j
        (packet (bases C D F G) (lows a b c d q) 0 K)
        (packet (bases C D F G) (lows a b c d q) 1 L) later))) : False := by
  have he := h.turnover_efx i j e hei hej K L
    (fun r => by
      by_cases hr : r = later
      · subst r; exact hlP
      · intro g hg; exact (hP r g hg).trans (hgains r hr))
    (fun r => by
      by_cases hr : r = later
      · subst r; exact hlQ
      · intro g hg; exact (hQ r g hg).trans (hgains r hr))
  exact h.maximum.no_gain_before_later_loss h.nonnegative h.premium _
    (h.turnover_state i j e hei hej K L hd) he
    (by rw [h.turnover_load i j hij e hei hej]; omega)
    winner later horder hgains hstrict

end ScalarTwoTwo

end Pro22TwoClans
