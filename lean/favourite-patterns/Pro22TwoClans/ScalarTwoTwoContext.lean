import Pro22TwoClans.ScalarTwoTwoPackets
import Pro22TwoClans.OppositeRoot

/-!
# The exact two-source two-plus-two scalar state

The fixed priority was selected before this source shape is observed.
All members of the context are physical stock or explicit inequalities;
there is no completion or recut theorem among its fields.

                                         
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

namespace ScalarTwoTwo

abbrev bases (C D F G : Good) : Agent → Good := ![C,D,F,G]
abbrev lows (a b c d q : Good) : Fin 5 → Good := ![a,b,c,d,q]

def oldPads : Agent → Finset (Fin 5) := ![{0,1},{2,3},∅,∅]

structure Config (w : Valuation) (priority : Equiv.Perm Agent)
    (C D F G a b c d q : Good) (X : Agent → Finset Good) : Prop where
  nonnegative : Nonnegative w
  inventory : ScalarInventory {C,D,F,G} (bases C D F G) (lows a b c d q)
  maximum : ScalarLexMaximum w {C,D,F,G} priority X
  shape : X = ![{C,a,b},{D,c,d},{F},{G}]
  premium : ∀ i k, k ∈ ({C,D,F,G} : Finset Good) →
    ∀ l, l ∉ ({C,D,F,G} : Finset Good) → w i l ≤ w i k
  sourceS : SeedSource w X 0
  sourceT : SeedSource w X 1
  onlySources : ∀ s, SeedSource w X s → s = 0 ∨ s = 1
  free : ∀ i, q ∉ X i

variable {w : Valuation} {priority : Equiv.Perm Agent}
  {C D F G a b c d q : Good} {X : Agent → Finset Good}

theorem Config.bounded (h : Config w priority C D F G a b c d q X) :
    CoreBoundedMaximum w {C,D,F,G} (fun i => value w i (X i)) 8 X :=
  h.maximum.toCoreBoundedMaximum h.nonnegative h.premium

theorem Config.old_packet (h : Config w priority C D F G a b c d q X) (i : Agent) :
    X i = packet (bases C D F G) (lows a b c d q) i (oldPads i) := by
  fin_cases i <;> simp [h.shape,packet,oldPads,bases,lows]

theorem Config.old_value (h : Config w priority C D F G a b c d q X) (i : Agent) :
    value w i (X i) = price w (bases C D F G) (lows a b c d q) i i (oldPads i) := by
  rw [h.old_packet,packet_value h.inventory]

theorem Config.sourceC (h : Config w priority C D F G a b c d q X) (i : Agent) :
    w i C + w i a + w i b ≤ value w i (X i) := by
  have hh : value w i (X 0) ≤ value w i (X i) := le_of_not_gt (h.sourceS i)
  rw [h.old_packet,packet_value h.inventory] at hh
  simpa [price,bases,lows,oldPads,add_assoc] using hh

theorem Config.sourceD (h : Config w priority C D F G a b c d q X) (i : Agent) :
    w i D + w i c + w i d ≤ value w i (X i) := by
  have hh : value w i (X 1) ≤ value w i (X i) := le_of_not_gt (h.sourceT i)
  rw [h.old_packet,packet_value h.inventory] at hh
  simpa [price,bases,lows,oldPads,add_assoc] using hh

theorem Config.rawC (h : Config w priority C D F G a b c d q X) (i : Agent) :
    w i C ≤ value w i (X i) := by
  linarith [h.sourceC i,h.nonnegative i a,h.nonnegative i b]

theorem Config.rawD (h : Config w priority C D F G a b c d q X) (i : Agent) :
    w i D ≤ value w i (X i) := by
  linarith [h.sourceD i,h.nonnegative i c,h.nonnegative i d]

theorem Config.nativeC (h : Config w priority C D F G a b c d q X)
    (i : Agent) (p : Good) (hp : p = a ∨ p = b) :
    w i C + w i p ≤ value w i (X i) := by
  have hnA := h.nonnegative i a
  have hnB := h.nonnegative i b
  rcases hp with rfl | rfl <;> linarith [h.sourceC i]

theorem Config.nativeD (h : Config w priority C D F G a b c d q X)
    (i : Agent) (p : Good) (hp : p = c ∨ p = d) :
    w i D + w i p ≤ value w i (X i) := by
  have hnA := h.nonnegative i c
  have hnB := h.nonnegative i d
  rcases hp with rfl | rfl <;> linarith [h.sourceD i]

theorem Config.rawC_heads (h : Config w priority C D F G a b c d q X) :
    OldPaidHeads w X ({C,q} : Finset Good) := by
  have hh := layout_old_paid h.inventory w h.nonnegative h.premium X 0 {4}
    (by intro i k hk; have hk' : k = 4 := by simpa using hk
        subst k; simpa [price,bases,lows] using h.rawC i)
  simpa [packet,bases,lows] using hh

theorem Config.rawD_heads (h : Config w priority C D F G a b c d q X) :
    OldPaidHeads w X ({D,q} : Finset Good) := by
  have hh := layout_old_paid h.inventory w h.nonnegative h.premium X 1 {4}
    (by intro i k hk; have hk' : k = 4 := by simpa using hk
        subst k; simpa [price,bases,lows] using h.rawD i)
  simpa [packet,bases,lows] using hh

theorem Config.mixedC_heads (h : Config w priority C D F G a b c d q X)
    (hweak : ∀ i, w i C + w i q ≤ value w i (X i))
    (p : Good) (hp : p = a ∨ p = b) :
    OldPaidHeads w X ({C,p,q} : Finset Good) := by
  intro i
  have hCp : C ≠ p := by
    rcases hp with rfl | rfl
    · exact h.inventory.base_ne_low 0 0
    · exact h.inventory.base_ne_low 0 1
  have hpq : p ≠ q := by
    rcases hp with rfl | rfl
    · exact h.inventory.low_ne 0 4 (by decide)
    · exact h.inventory.low_ne 1 4 (by decide)
  exact opposite_triple_heads w i C p q hCp (h.inventory.base_ne_low 0 4) hpq _
    (h.premium i C (by simp) q (h.inventory.low 4)) (h.nativeC i p hp) (hweak i)

theorem Config.mixedD_heads (h : Config w priority C D F G a b c d q X)
    (hweak : ∀ i, w i D + w i q ≤ value w i (X i))
    (p : Good) (hp : p = c ∨ p = d) :
    OldPaidHeads w X ({D,p,q} : Finset Good) := by
  intro i
  have hDp : D ≠ p := by
    rcases hp with rfl | rfl
    · exact h.inventory.base_ne_low 1 2
    · exact h.inventory.base_ne_low 1 3
  have hpq : p ≠ q := by
    rcases hp with rfl | rfl
    · exact h.inventory.low_ne 2 4 (by decide)
    · exact h.inventory.low_ne 3 4 (by decide)
  exact opposite_triple_heads w i D p q hDp (h.inventory.base_ne_low 1 4) hpq _
    (h.premium i D (by simp) q (h.inventory.low 4)) (h.nativeD i p hp) (hweak i)

theorem Config.no_S_raw (h : Config w priority C D F G a b c d q X)
    (i : Agent) (hbad : value w i (X i) < w i C + w i q) :
    ¬ Relation.ReflTransGen (StrictWholeEnvy w X) 0 i := by
  intro hr
  have hbaseA : C ≠ a := h.inventory.base_ne_low 0 0
  have hbaseB : C ≠ b := h.inventory.base_ne_low 0 1
  have hbaseQ : C ≠ q := h.inventory.base_ne_low 0 4
  have hab : a ≠ b := h.inventory.low_ne 0 1 (by decide)
  exact h.bounded.no_reachable_reset 0 i C q {a,b} ∅
    (by simp [h.shape])
    (by simp [hbaseA,hbaseB])
    (h.inventory.base_ne_low 0 4).symm (by simp) h.free (h.inventory.low 4)
    (by simp) (by simp [hab])
    (by simpa [value,hbaseQ] using hbad)
    (by simpa using h.rawC_heads) hr

theorem Config.no_T_raw (h : Config w priority C D F G a b c d q X)
    (i : Agent) (hbad : value w i (X i) < w i D + w i q) :
    ¬ Relation.ReflTransGen (StrictWholeEnvy w X) 1 i := by
  intro hr
  have hbaseA : D ≠ c := h.inventory.base_ne_low 1 2
  have hbaseB : D ≠ d := h.inventory.base_ne_low 1 3
  have hbaseQ : D ≠ q := h.inventory.base_ne_low 1 4
  have hab : c ≠ d := h.inventory.low_ne 2 3 (by decide)
  exact h.bounded.no_reachable_reset 1 i D q {c,d} ∅
    (by simp [h.shape])
    (by simp [hbaseA,hbaseB])
    (h.inventory.base_ne_low 1 4).symm (by simp) h.free (h.inventory.low 4)
    (by simp) (by simp [hab])
    (by simpa [value,hbaseQ] using hbad)
    (by simpa using h.rawD_heads) hr

theorem Config.no_S_mixed (h : Config w priority C D F G a b c d q X)
    (hweak : ∀ i, w i C + w i q ≤ value w i (X i))
    (p : Good) (hp : p = a ∨ p = b)
    (i : Agent) (hbad : value w i (X i) < w i C + w i p + w i q) :
    ¬ Relation.ReflTransGen (StrictWholeEnvy w X) 0 i := by
  intro hr
  have hbaseA : C ≠ a := h.inventory.base_ne_low 0 0
  have hbaseB : C ≠ b := h.inventory.base_ne_low 0 1
  have hbaseQ : C ≠ q := h.inventory.base_ne_low 0 4
  have hab : a ≠ b := h.inventory.low_ne 0 1 (by decide)
  have hCp : C ≠ p := by
    rcases hp with rfl | rfl
    · exact h.inventory.base_ne_low 0 0
    · exact h.inventory.base_ne_low 0 1
  have hpq : p ≠ q := by
    rcases hp with rfl | rfl
    · exact h.inventory.low_ne 0 4 (by decide)
    · exact h.inventory.low_ne 1 4 (by decide)
  have hpacket : insert C (insert q ({p} : Finset Good)) = ({C,p,q} : Finset Good) := by
    ext g
    simp [or_comm,or_left_comm,or_assoc]
  exact h.bounded.no_reachable_reset 0 i C q {a,b} {p}
    (by simp [h.shape])
    (by simp [hbaseA,hbaseB])
    (h.inventory.base_ne_low 0 4).symm (by simp) h.free (h.inventory.low 4)
    (by rcases hp with rfl | rfl <;> simp)
    (by simp [hab])
    (by simpa [hpacket,value,hCp,hbaseQ,hpq,add_assoc] using hbad)
    (by simpa [hpacket] using h.mixedC_heads hweak p hp) hr

theorem Config.no_T_mixed (h : Config w priority C D F G a b c d q X)
    (hweak : ∀ i, w i D + w i q ≤ value w i (X i))
    (p : Good) (hp : p = c ∨ p = d)
    (i : Agent) (hbad : value w i (X i) < w i D + w i p + w i q) :
    ¬ Relation.ReflTransGen (StrictWholeEnvy w X) 1 i := by
  intro hr
  have hbaseA : D ≠ c := h.inventory.base_ne_low 1 2
  have hbaseB : D ≠ d := h.inventory.base_ne_low 1 3
  have hbaseQ : D ≠ q := h.inventory.base_ne_low 1 4
  have hab : c ≠ d := h.inventory.low_ne 2 3 (by decide)
  have hDp : D ≠ p := by
    rcases hp with rfl | rfl
    · exact h.inventory.base_ne_low 1 2
    · exact h.inventory.base_ne_low 1 3
  have hpq : p ≠ q := by
    rcases hp with rfl | rfl
    · exact h.inventory.low_ne 2 4 (by decide)
    · exact h.inventory.low_ne 3 4 (by decide)
  have hpacket : insert D (insert q ({p} : Finset Good)) = ({D,p,q} : Finset Good) := by
    ext g
    simp [or_comm,or_left_comm,or_assoc]
  exact h.bounded.no_reachable_reset 1 i D q {c,d} {p}
    (by simp [h.shape])
    (by simp [hbaseA,hbaseB])
    (h.inventory.base_ne_low 1 4).symm (by simp) h.free (h.inventory.low 4)
    (by rcases hp with rfl | rfl <;> simp)
    (by simp [hab])
    (by simpa [hpacket,value,hDp,hbaseQ,hpq,add_assoc] using hbad)
    (by simpa [hpacket] using h.mixedD_heads hweak p hp) hr

theorem Config.opposite_reach (h : Config w priority C D F G a b c d q X)
    (i : Agent) (hno : ¬ Relation.ReflTransGen (StrictWholeEnvy w X) 0 i) :
    Relation.ReflTransGen (StrictWholeEnvy w X) 1 i := by
  obtain ⟨s,hs,hr⟩ := h.bounded.some_source_reaches i
  rcases h.onlySources s hs with rfl | rfl
  · exact False.elim (hno hr)
  · exact hr

theorem Config.opposite_reach' (h : Config w priority C D F G a b c d q X)
    (i : Agent) (hno : ¬ Relation.ReflTransGen (StrictWholeEnvy w X) 1 i) :
    Relation.ReflTransGen (StrictWholeEnvy w X) 0 i := by
  obtain ⟨s,hs,hr⟩ := h.bounded.some_source_reaches i
  rcases h.onlySources s hs with rfl | rfl
  · exact hr
  · exact False.elim (hno hr)

theorem Config.C_paid_on_S (h : Config w priority C D F G a b c d q X)
    (i : Agent) (hr : Relation.ReflTransGen (StrictWholeEnvy w X) 0 i) :
    w i C + w i q ≤ value w i (X i) := by
  by_contra! hb
  exact h.no_S_raw i hb hr

theorem Config.D_paid_on_T (h : Config w priority C D F G a b c d q X)
    (i : Agent) (hr : Relation.ReflTransGen (StrictWholeEnvy w X) 1 i) :
    w i D + w i q ≤ value w i (X i) := by
  by_contra! hb
  exact h.no_T_raw i hb hr

theorem Config.nativeS_ge_free (h : Config w priority C D F G a b c d q X)
    (hweak : ∀ i, w i C + w i q ≤ value w i (X i)) :
    w 0 q ≤ w 0 a ∧ w 0 q ≤ w 0 b := by
  constructor
  · by_contra! hb
    have hold := h.old_value 0
    simp [price,bases,lows,oldPads,add_assoc] at hold
    exact h.no_S_mixed hweak b (Or.inr rfl) 0 (by linarith) Relation.ReflTransGen.refl
  · by_contra! hb
    have hold := h.old_value 0
    simp [price,bases,lows,oldPads,add_assoc] at hold
    exact h.no_S_mixed hweak a (Or.inl rfl) 0 (by linarith) Relation.ReflTransGen.refl

theorem Config.nativeT_ge_free (h : Config w priority C D F G a b c d q X)
    (hweak : ∀ i, w i D + w i q ≤ value w i (X i)) :
    w 1 q ≤ w 1 c ∧ w 1 q ≤ w 1 d := by
  constructor
  · by_contra! hb
    have hold := h.old_value 1
    simp [price,bases,lows,oldPads,add_assoc] at hold
    exact h.no_T_mixed hweak d (Or.inr rfl) 1 (by linarith) Relation.ReflTransGen.refl
  · by_contra! hb
    have hold := h.old_value 1
    simp [price,bases,lows,oldPads,add_assoc] at hold
    exact h.no_T_mixed hweak c (Or.inl rfl) 1 (by linarith) Relation.ReflTransGen.refl

/-- An old-paid append uses the ninth physical good, even if its price
is zero at every observer. -/
theorem Config.complete_append (h : Config w priority C D F G a b c d q X)
    (s : Agent) (hheads : OldPaidHeads w X (insert q (X s))) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore {C,D,F,G} Y := by
  let Y := appendFree X s q
  have hs := h.maximum.state.append s q h.free
  have hl : physicalLoad Y = 9 := by
    rw [physicalLoad_append X s q (h.free s),h.maximum.load]
  exact ⟨Y,hs.complete hl,
    append_literalEFX_of_old_paid_heads w h.nonnegative X h.maximum.efx s q (h.free s) hheads,
    hs.cores⟩

end ScalarTwoTwo

end Pro22TwoClans
