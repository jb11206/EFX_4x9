import Pro22TwoClans.DoubleSingleComplete

/-!
# Two singleton sources and a doubled nonsource

The old literal packets are C+x, D+y, F+t+p, and bare G.  Only actual
source and literal-head prices are recorded; no raw G floor is inferred.

                                         
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

structure SingletonSourcesConfig (w : Valuation) (priority : Equiv.Perm Agent)
    (C D F G x y t p q : Good) (X : Agent → Finset Good) : Prop where
  nonnegative : Nonnegative w
  inventory : ScalarInventory {C,D,F,G} (![C,D,F,G] : Agent → Good)
    (![x,y,t,p,q] : Fin 5 → Good)
  maximum : ScalarLexMaximum w {C,D,F,G} priority X
  shape : X = ![{C,x},{D,y},{F,t,p},{G}]
  premium : ∀ i c, c ∈ ({C,D,F,G} : Finset Good) →
    ∀ l, l ∉ ({C,D,F,G} : Finset Good) → w i l ≤ w i c
  sourceS : SeedSource w X 0
  sourceT : SeedSource w X 1
  onlySources : ∀ s, SeedSource w X s → s = 0 ∨ s = 1
  free : ∀ i, q ∉ X i

variable {w : Valuation} {priority : Equiv.Perm Agent}
  {C D F G x y t p q : Good} {X : Agent → Finset Good}

theorem SingletonSourcesConfig.bounded
    (h : SingletonSourcesConfig w priority C D F G x y t p q X) :
    CoreBoundedMaximum w {C,D,F,G} (fun i => value w i (X i)) 8 X :=
  h.maximum.toCoreBoundedMaximum h.nonnegative h.premium

theorem SingletonSourcesConfig.sourceC
    (h : SingletonSourcesConfig w priority C D F G x y t p q X) (i : Agent) :
    w i C + w i x ≤ value w i (X i) := by
  have hh : value w i (X 0) ≤ value w i (X i) := le_of_not_gt (h.sourceS i)
  simpa [h.shape,value,(show C≠x from h.inventory.base_ne_low 0 0)] using hh

theorem SingletonSourcesConfig.sourceD
    (h : SingletonSourcesConfig w priority C D F G x y t p q X) (i : Agent) :
    w i D + w i y ≤ value w i (X i) := by
  have hh : value w i (X 1) ≤ value w i (X i) := le_of_not_gt (h.sourceT i)
  simpa [h.shape,value,(show D≠y from h.inventory.base_ne_low 1 1)] using hh

theorem SingletonSourcesConfig.rawC
    (h : SingletonSourcesConfig w priority C D F G x y t p q X) (i : Agent) :
    w i C ≤ value w i (X i) := by linarith [h.sourceC i,h.nonnegative i x]

theorem SingletonSourcesConfig.rawD
    (h : SingletonSourcesConfig w priority C D F G x y t p q X) (i : Agent) :
    w i D ≤ value w i (X i) := by linarith [h.sourceD i,h.nonnegative i y]

def doubledHead (w : Valuation) (F t p : Good) (i : Agent) : ℝ :=
  w i F + max (w i t) (w i p)

theorem SingletonSourcesConfig.marked_head_paid
    (h : SingletonSourcesConfig w priority C D F G x y t p q X) (i : Agent) :
    doubledHead w F t p i ≤ value w i (X i) := by
  have hFt : F ≠ t := h.inventory.base_ne_low 2 2
  have hFp : F ≠ p := h.inventory.base_ne_low 2 3
  have htp : t ≠ p := h.inventory.low_ne 2 3 (by decide)
  have h1 := h.maximum.efx i 2 p (by simp [h.shape])
  have h2 := h.maximum.efx i 2 t (by simp [h.shape])
  have shape : X 2=({F,t,p}:Finset Good) := by rw [h.shape];rfl
  have erP : ({F,t,p}:Finset Good).erase p={F,t} := by
    rw [Finset.erase_insert_of_ne hFp,Finset.erase_insert_of_ne htp]
    simp
  have erT : ({F,t,p}:Finset Good).erase t={F,p} := by
    rw [Finset.erase_insert_of_ne hFt,Finset.erase_insert]
    simp [htp]
  have ht : w i F + w i t ≤ value w i (X i) := by
    rw [shape,erP,value_physical_pair w i hFt] at h1
    exact h1
  have hp : w i F + w i p ≤ value w i (X i) := by
    rw [shape,erT,value_physical_pair w i hFp] at h2
    exact h2
  unfold doubledHead
  rcases le_total (w i t) (w i p) with he | he
  · simpa [max_eq_right he] using hp
  · simpa [max_eq_left he] using ht

theorem SingletonSourcesConfig.marked_whole_ge_head
    (h : SingletonSourcesConfig w priority C D F G x y t p q X) (i : Agent) :
    doubledHead w F t p i ≤ value w i ({F,t,p} : Finset Good) := by
  have hv : value w i ({F,t,p} : Finset Good) = w i F + w i t + w i p := by
    simp [value,(show F≠t from h.inventory.base_ne_low 2 2),(show F≠p from h.inventory.base_ne_low 2 3),
      (show t≠p from h.inventory.low_ne 2 3 (by decide)),add_assoc]
  rw [hv]
  unfold doubledHead
  have hm : max (w i t) (w i p) ≤ w i t + w i p :=
    max_le (by linarith [h.nonnegative i p]) (by linarith [h.nonnegative i t])
  linarith

theorem SingletonSourcesConfig.marked_heads
    (h : SingletonSourcesConfig w priority C D F G x y t p q X)
    (i : Agent) (floor : ℝ) (hh : doubledHead w F t p i ≤ floor) :
    ∀ g, g ∈ ({F,t,p} : Finset Good) → value w i (({F,t,p} : Finset Good).erase g) ≤ floor := by
  apply opposite_triple_heads w i F t p (h.inventory.base_ne_low 2 2)
    (h.inventory.base_ne_low 2 3) (h.inventory.low_ne 2 3 (by decide)) floor
    (h.premium i F (by simp) p (h.inventory.low 3))
  · unfold doubledHead at hh
    linarith only [le_max_left (w i t) (w i p),hh]
  · unfold doubledHead at hh
    linarith only [le_max_right (w i t) (w i p),hh]

theorem SingletonSourcesConfig.raw_pair_heads
    (h : SingletonSourcesConfig w priority C D F G x y t p q X)
    (c : Good) (hc : c = C ∨ c = D) (k : Fin 5) :
    OldPaidHeads w X ({c,(![x,y,t,p,q] : Fin 5 → Good) k} : Finset Good) := by
  rcases hc with e|e
  · subst c
    exact fun i => opposite_pair_heads w i C _ (h.inventory.base_ne_low 0 k) _
      (h.premium i C (by simp) _ (h.inventory.low k)) (h.rawC i)
  · subst c
    exact fun i => opposite_pair_heads w i D _ (h.inventory.base_ne_low 1 k) _
      (h.premium i D (by simp) _ (h.inventory.low k)) (h.rawD i)

theorem SingletonSourcesConfig.unchanged_head_packets
    (h : SingletonSourcesConfig w priority C D F G x y t p q X)
    (Y : Agent → Finset Good)
    (hblocks : ∀ j, Y j = ({F,t,p} : Finset Good) ∨ Y j = {G} ∨
      (∃ k : Fin 5, Y j = {C,(![x,y,t,p,q] : Fin 5 → Good) k}) ∨
      (∃ k : Fin 5, Y j = {D,(![x,y,t,p,q] : Fin 5 → Good) k})) :
    ∀ j, OldPaidHeads w X (Y j) := by
  intro j
  rcases hblocks j with he | he | ⟨k,he⟩ | ⟨k,he⟩
  · rw [he]
    intro i g hg
    have hh := h.maximum.efx i 2 g (by simpa [h.shape] using hg)
    simpa [h.shape] using hh
  · rw [he]
    intro i g hg
    have heq : g = G := Finset.mem_singleton.mp hg
    subst g
    simpa [value] using value_nonnegative w h.nonnegative i (X i)
  · rw [he]
    exact h.raw_pair_heads C (Or.inl rfl) k
  · rw [he]
    exact h.raw_pair_heads D (Or.inr rfl) k

theorem SingletonSourcesConfig.no_S_reaches_C_quote
    (h : SingletonSourcesConfig w priority C D F G x y t p q X)
    (i : Agent) (hh : value w i (X i) < w i C + w i q) :
    ¬ Relation.ReflTransGen (StrictWholeEnvy w X) 0 i := by
  apply h.bounded.no_reachable_single_quote h.premium 0 i C x q (by simp)
    (h.inventory.low 0) (by simp [h.shape]) h.free
  simpa [value,(show C≠q from h.inventory.base_ne_low 0 4)] using hh

theorem SingletonSourcesConfig.no_T_reaches_D_quote
    (h : SingletonSourcesConfig w priority C D F G x y t p q X)
    (i : Agent) (hh : value w i (X i) < w i D + w i q) :
    ¬ Relation.ReflTransGen (StrictWholeEnvy w X) 1 i := by
  apply h.bounded.no_reachable_single_quote h.premium 1 i D y q (by simp)
    (h.inventory.low 1) (by simp [h.shape]) h.free
  simpa [value,(show D≠q from h.inventory.base_ne_low 1 4)] using hh

theorem SingletonSourcesConfig.T_reaches_C_quote
    (h : SingletonSourcesConfig w priority C D F G x y t p q X)
    (i : Agent) (hh : value w i (X i) < w i C + w i q) :
    Relation.ReflTransGen (StrictWholeEnvy w X) 1 i := by
  obtain ⟨s,hs,hr⟩ := h.bounded.some_source_reaches i
  rcases h.onlySources s hs with rfl | rfl
  · exact False.elim (h.no_S_reaches_C_quote i hh hr)
  · exact hr

theorem SingletonSourcesConfig.S_reaches_D_quote
    (h : SingletonSourcesConfig w priority C D F G x y t p q X)
    (i : Agent) (hh : value w i (X i) < w i D + w i q) :
    Relation.ReflTransGen (StrictWholeEnvy w X) 0 i := by
  obtain ⟨s,hs,hr⟩ := h.bounded.some_source_reaches i
  rcases h.onlySources s hs with rfl | rfl
  · exact hr
  · exact False.elim (h.no_T_reaches_D_quote i hh hr)

theorem SingletonSourcesConfig.source_x_ge_free
    (h : SingletonSourcesConfig w priority C D F G x y t p q X) : w 0 q ≤ w 0 x :=
  h.bounded.single_pad_ge_free h.premium 0 C x q (by simp) (h.inventory.low 0)
    (by simp [h.shape]) h.free

theorem SingletonSourcesConfig.source_y_ge_free
    (h : SingletonSourcesConfig w priority C D F G x y t p q X) : w 1 q ≤ w 1 y :=
  h.bounded.single_pad_ge_free h.premium 1 D y q (by simp) (h.inventory.low 1)
    (by simp [h.shape]) h.free

structure SingletonHardConfig (w : Valuation) (priority : Equiv.Perm Agent)
    (C D F G x y t p q : Good) (X : Agent → Finset Good) : Prop where
  old : SingletonSourcesConfig w priority C D F G x y t p q X
  hardD : value w 2 (X 2) < w 2 D + w 2 q
  hardC : value w 3 (X 3) < w 3 C + w 3 q

end Pro22TwoClans
