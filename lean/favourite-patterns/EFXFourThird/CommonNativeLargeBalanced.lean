import EFXFourThird.CommonNativeSmallComplete

/-! Balanced B/D configuration in the large-C common-native envelope. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

structure TailPairSplitBD (v : Valuation) (S U V : Finset Good) : Prop where
  stock : ScalarStock S U V
  widthU : U.card = 2
  widthV : V.card = 2
  capB : ∀ t ∈ V, v 1 t ≤ value v 1 U
  capD : ∀ t ∈ U, v 3 t ≤ value v 3 V

/-- The pinned two-tail classifier, with B and D in the actual price slots. -/
theorem tail_split_BD_or_dominant
    {v : Valuation} (hn : Nonnegative v) (S : Finset Good) (hS : S.card = 4) :
    (∃ U V : Finset Good, TailPairSplitBD v S U V) ∨
      ∃ h : Good, TailPeak v S 1 h ∧ TailPeak v S 3 h ∧
        (∀ H ⊆ S.erase h, (H : Finset Good).card = 2 → value v 1 H < v 1 h) ∧
        (∀ H ⊆ S.erase h, (H : Finset Good).card = 2 → value v 3 H < v 3 h) := by
  let σ := Equiv.swap (1 : Agent) 2
  let w : Valuation := fun i g => v (σ i) g
  have h2 : σ 2 = 1 := by decide
  have h3 : σ 3 = 3 := by decide
  rcases tails_pair_split_or_common_strict (v := w) (fun i g => hn (σ i) g) S hS with h | h
  · left
    obtain ⟨U,V,h⟩ := h
    refine ⟨U,V,h.stock,h.card_left,h.card_right,?_,?_⟩
    · intro t ht
      have hb := h.cap_left t ht
      simpa [w,value,h2] using hb
    · intro t ht
      have hd := h.cap_right t ht
      simpa [w,value,h3] using hd
  · right
    obtain ⟨d,hc,hd,hcl,hdl⟩ := h
    refine ⟨d,?_,?_,?_,?_⟩
    · exact ⟨hc.1,fun t ht => by simpa [w,h2] using hc.2 t ht⟩
    · exact ⟨hd.1,fun t ht => by simpa [w,h3] using hd.2 t ht⟩
    · intro T ht hh
      simpa [w,value,h2] using hcl T ht hh
    · intro T ht hh
      simpa [w,value,h3] using hdl T ht hh

theorem pair_head_cap_from_atom_cap
    {v : Valuation} (i : Agent) (P : Finset Good) (hP : P.card = 2)
    (r : ℝ) (hcap : ∀ a ∈ P, v i a ≤ r) : LiteralHeadCap v i P r := by
  intro a ha
  have hOne : (P.erase a).card = 1 := by rw [Finset.card_erase_of_mem ha,hP]
  obtain ⟨b,hb⟩ := Finset.card_eq_one.mp hOne
  have hbP := Finset.mem_of_mem_erase (show b ∈ P.erase a by simp [hb])
  simpa [hb,value] using hcap b hbP

theorem proper_pair_of_complement
    {L P Q : Finset Good} (hQ : Q ⊆ L \ P) (hc : Q.card = 2) : Q ≠ P := by
  intro he
  obtain ⟨g,hg⟩ := Finset.card_pos.mp (by rw [hc]; decide)
  exact (Finset.mem_sdiff.mp (hQ hg)).2 (he ▸ hg)

theorem complete_Y_mount_swap
    (A B C D : Finset Good) (h : Complete (![A,B,C,D] : Agent → Finset Good)) :
    Complete (![A,C,B,D] : Agent → Finset Good) := by
  have he : (fun i => (![A,B,C,D] : Agent → Finset Good) (Equiv.swap (1 : Agent) 2 i)) =
      (![A,C,B,D] : Agent → Finset Good) := by
    funext i
    fin_cases i
    · change (![A,B,C,D] : Agent → Finset Good) (Equiv.swap (1 : Agent) 2 0) = A
      rw [show Equiv.swap (1 : Agent) 2 0 = 0 by decide]; rfl
    · change (![A,B,C,D] : Agent → Finset Good) (Equiv.swap (1 : Agent) 2 1) = C
      rw [show Equiv.swap (1 : Agent) 2 1 = 2 by decide]; rfl
    · change (![A,B,C,D] : Agent → Finset Good) (Equiv.swap (1 : Agent) 2 2) = B
      rw [show Equiv.swap (1 : Agent) 2 2 = 1 by decide]; rfl
    · change (![A,B,C,D] : Agent → Finset Good) (Equiv.swap (1 : Agent) 2 3) = D
      rw [show Equiv.swap (1 : Agent) 2 3 = 3 by decide]; rfl
  rw [← he]
  exact Complete.permute_agents h _

/-- Exact balanced large-C exit: B and D add y and z to the native
literal two-tail allocation and C owns P. -/
theorem common_native_large_c_balanced_finish
    {v : Valuation} {x y z : Good} (ctx : OrientedThreeAnchors v x y z)
    {P : Finset Good} (hPL : P ⊆ threeTails x y z) (hPc : P.card = 2)
    (hCaps : CommonNativeCaps v x y z (threeTails x y z) P)
    (cMixed : ∀ t ∈ threeTails x y z \ P, v 2 y + v 2 t ≤ value v 2 P)
    (U V : Finset Good) (hSplit : TailPairSplitBD v (threeTails x y z \ P) U V) :
    HasCompleteEFX v := by
  let L := threeTails x y z
  let S := L \ P
  let B := insert y U
  let D := insert z V
  let X : Agent → Finset Good := ![{x},B,P,D]
  have hUS : U ⊆ S := hSplit.stock.left_subset
  have hVS : V ⊆ S := hSplit.stock.right_subset
  have hUL : U ⊆ L := fun _ h => (Finset.mem_sdiff.mp (hUS h)).1
  have hVL : V ⊆ L := fun _ h => (Finset.mem_sdiff.mp (hVS h)).1
  have hPU : Disjoint P U := Finset.disjoint_left.mpr (fun {_} hP hU => (Finset.mem_sdiff.mp (hUS hU)).2 hP)
  have hPV : Disjoint P V := Finset.disjoint_left.mpr (fun {_} hP hV => (Finset.mem_sdiff.mp (hVS hV)).2 hP)
  have hyU : y ∉ U := fun h => (threeTails_avoids (hUL h)).2.1 rfl
  have hzV : z ∉ V := fun h => (threeTails_avoids (hVL h)).2.2 rfl
  have bf : value v 1 B = v 1 y + value v 1 U := value_insert v 1 y U hyU
  have df : value v 3 D = v 3 z + value v 3 V := value_insert v 3 z V hzV
  have bFloor : v 1 y ≤ value v 1 B := by rw [bf]; exact le_add_of_nonneg_right (value_nonnegative v ctx.nonnegative 1 U)
  have dFloor : v 3 z ≤ value v 3 D := by rw [df]; exact le_add_of_nonneg_right (value_nonnegative v ctx.nonnegative 3 V)
  have favA : Favorite v 0 x := ctx.favorites 0
  have favC : Favorite v 2 y := ctx.favorites 2
  have favD : Favorite v 3 z := ctx.favorites 3
  have gpC (K : Finset Good) (hS : K ⊆ S) (hK : K.card = 2) : value v 2 K ≤ value v 2 P := by
    have hL : K ⊆ L := fun _ h => (Finset.mem_sdiff.mp (hS h)).1
    exact ((hCaps.c_ordinary_pair K hL hK (proper_pair_of_complement hS hK)).trans hCaps.c_native_strict).le
  have capB (a : Good) (ha : a ∈ B) (i : Agent) : value v i (B.erase a) ≤ value v i (X i) := by
    fin_cases i
    · change value v 0 (B.erase a) ≤ value v 0 ({x} : Finset Good)
      rw [show value v 0 ({x} : Finset Good) = v 0 x by simp [value]]
      exact literal_insert_pair_heads 0 U y _ hSplit.widthU hyU
        (hCaps.shared_pure 0 (Or.inl rfl) U hUL hSplit.widthU)
        (fun t ht => (hCaps.shared_y_tail 0 (Or.inl rfl) t (hUS ht)).le) a ha
    · exact value_erase_le v ctx.nonnegative 1 B a ha
    · exact literal_insert_pair_heads 2 U y (value v 2 P) hSplit.widthU hyU
        (gpC U hUS hSplit.widthU) (fun t ht => cMixed t (hUS ht)) a ha
    · change value v 3 (B.erase a) ≤ value v 3 D
      rw [df]
      exact literal_insert_pair_heads 3 U y _ hSplit.widthU hyU
        (two_atom_budgets 3 U hSplit.widthU _ _ (fun t _ => favD t) hSplit.capD)
        (fun t ht => add_le_add (favD y) (hSplit.capD t ht)) a ha
  have capD (a : Good) (ha : a ∈ D) (i : Agent) : value v i (D.erase a) ≤ value v i (X i) := by
    fin_cases i
    · change value v 0 (D.erase a) ≤ value v 0 ({x} : Finset Good)
      rw [show value v 0 ({x} : Finset Good) = v 0 x by simp [value]]
      exact literal_insert_pair_heads 0 V z _ hSplit.widthV hzV
        (hCaps.shared_pure 0 (Or.inl rfl) V hVL hSplit.widthV)
        (fun t ht => (hCaps.shared_z_tail 0 (Or.inl rfl) t (hVS ht)).le) a ha
    · change value v 1 (D.erase a) ≤ value v 1 B
      rw [bf]
      exact literal_insert_pair_heads 1 V z _ hSplit.widthV hzV
        (two_atom_budgets 1 V hSplit.widthV _ _ (fun t ht => ctx.pure_ceiling t (hVL ht)) hSplit.capB)
        (fun t ht => add_le_add ctx.anchor_order (hSplit.capB t ht)) a ha
    · exact literal_insert_pair_heads 2 V z (value v 2 P) hSplit.widthV hzV
        (gpC V hVS hSplit.widthV) (fun t ht => by linarith [favC z,cMixed t (hVS ht)]) a ha
    · exact value_erase_le v ctx.nonnegative 3 D a ha
  have hStock : Complete X := complete_Y_mount_swap {x} P B D
    (complete_three_anchor_layout ctx.xy ctx.xz ctx.yz P U V hPL hUL hVL
      hPU hPV hSplit.stock.disjoint (by rw [hPc,hSplit.widthU,hSplit.widthV]))
  refine ⟨X,hStock,?_⟩
  intro i j g hg
  fin_cases j
  · have he : g = x := by simpa [X] using hg
    subst g
    simpa [X,value] using value_nonnegative v ctx.nonnegative i (X i)
  · exact capB g hg i
  · fin_cases i
    · simpa [X,value] using small_bundle_head_le_favorite v ctx.nonnegative 0 x favA P hPc.le g hg
    · exact (pair_head_cap_from_atom_cap 1 P hPc (v 1 y)
        (fun t ht => ctx.pure_ceiling t (hPL ht)) g hg).trans bFloor
    · exact value_erase_le v ctx.nonnegative 2 P g hg
    · exact (small_bundle_head_le_favorite v ctx.nonnegative 3 z favD P hPc.le g hg).trans dFloor
  · exact capD g hg i

end EFXFourThird
