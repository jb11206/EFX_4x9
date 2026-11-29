import Pro211HigherCap.WeakDGuards
import Pro211HigherCap.OpposedTools
import Pro211HigherCap.OpposedLow

/-! Literal stocks and guards for the corrected common-maximum no-funded
branch. No C-wide-poverty or two-outside-atom D-surplus assumption occurs.
                                                           -/

namespace Pro211HigherCap
open EFXFourThird EFXThirdMethod.Foundation

def nfF (x y z a : Good) : Finset Good := (threeTails x y z).erase a
def nfK (z a : Good) : Finset Good := {z,a}

structure NoFundedData (v : Valuation) (x y z p q a : Good) : Prop where
  native : HigherCapNative v x y z p q
  a_mem : a ∈ higherOutside x y z p q
  a_cmax : ∀ t ∈ higherOutside x y z p q, v 2 t ≤ v 2 a
  a_dmax : ∀ t ∈ higherOutside x y z p q, v 3 t ≤ v 3 a
  weak : higherDelta v z p q < v 3 a
  small : higherGamma v y z < v 2 a
  unfunded : ∀ d ∈ (higherOutside x y z p q).erase a,
    higherDelta v z p q + v 3 d < v 3 a

theorem nf_value_mono {v : Valuation} (hn : Nonnegative v) (i : Agent)
    {U V : Finset Good} (sub : U ⊆ V) : value v i U ≤ value v i V := by
  unfold value
  exact Finset.sum_le_sum_of_subset_of_nonneg sub (fun t _ _ => hn i t)

theorem nf_insert_heads {v : Valuation} (i : Agent) (U : Finset Good)
    (u : Good) (b : ℝ) (fresh : u ∉ U) (whole : value v i U ≤ b)
    (replacement : ∀ t ∈ U, v i u + value v i (U.erase t) ≤ b) :
    ∀ t ∈ insert u U, value v i ((insert u U).erase t) ≤ b := by
  intro t ht
  by_cases he : t = u
  · subst t
    rw [Finset.erase_insert fresh]
    exact whole
  · have hu : t ∈ U := (Finset.mem_insert.mp ht).resolve_left he
    rw [Finset.erase_insert_of_ne (Ne.symm he),
      value_insert v i u (U.erase t) (fun hm => fresh (Finset.mem_of_mem_erase hm))]
    exact replacement t hu

theorem nf_remainder_stock (F U : Finset Good) (sub : U ⊆ F) :
    ScalarStock F U (F \ U) := by
  classical
  constructor
  · apply Finset.disjoint_left.mpr
    intro t ht hu
    exact (Finset.mem_sdiff.mp hu).2 ht
  · ext t
    constructor
    · intro ht
      rcases Finset.mem_union.mp ht with ht | ht
      · exact sub ht
      · exact (Finset.mem_sdiff.mp ht).1
    · intro ht
      by_cases hu : t ∈ U
      · exact Finset.mem_union.mpr (Or.inl hu)
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨ht,hu⟩))

theorem nf_erase_stock (F : Finset Good) {t : Good} (ht : t ∈ F) :
    ScalarStock F (F.erase t) ({t} : Finset Good) := by
  constructor
  · simp
  · ext u
    by_cases eq : u = t
    · subst u; simp [ht]
    · simp [eq]

/-- Order a physical pair by its row price; tied maxima use the fixed Fin
order through FirstMax. The other physical label is retained explicitly. -/
theorem nf_order_pair (v : Valuation) (i : Agent) (t e : Good) (te : t ≠ e) :
    ∃ m n : Good, ({t,e} : Finset Good) = {m,n} ∧ m ≠ n ∧
      ∀ u ∈ ({t,e} : Finset Good), v i u ≤ v i m := by
  classical
  let O : Finset Good := {t,e}
  have oc : O.card = 2 := by simp [O,Finset.card_insert_of_notMem,te]
  obtain ⟨m,first⟩ := exists_firstMax v i O ⟨t,by simp [O]⟩
  have one : (O.erase m).card = 1 := by rw [Finset.card_erase_of_mem first.mem,oc]
  obtain ⟨n,hn⟩ := Finset.card_eq_one.mp one
  have nm : n ∈ O.erase m := by rw [hn]; simp
  have mn : m ≠ n := (Finset.mem_erase.mp nm).1.symm
  have eq : O = ({m,n} : Finset Good) := by
    calc
      O = insert m (O.erase m) := (Finset.insert_erase first.mem).symm
      _ = {m,n} := by rw [hn]
  exact ⟨m,n,eq,mn,first.greatest⟩

namespace NoFundedData

variable {v : Valuation} {x y z p q a : Good}

theorem a_pure (h : NoFundedData v x y z p q a) : a ∈ threeTails x y z :=
  (Finset.mem_sdiff.mp h.a_mem).1

theorem f_card (h : NoFundedData v x y z p q a) : (nfF x y z a).card = 5 := by
  unfold nfF
  rw [Finset.card_erase_of_mem h.a_pure,
    threeTails_card x y z h.native.ctx.xy h.native.ctx.xz h.native.ctx.yz]

theorem f_sub (_h : NoFundedData v x y z p q a) :
    nfF x y z a ⊆ threeTails x y z := Finset.erase_subset _ _

theorem a_not_f (_h : NoFundedData v x y z p q a) : a ∉ nfF x y z a := by
  simp [nfF]

theorem za (h : NoFundedData v x y z p q a) : z ≠ a :=
  (threeTails_avoids h.a_pure).2.2.symm

theorem k_card (h : NoFundedData v x y z p q a) : (nfK z a).card = 2 := by
  simp [nfK,Finset.card_insert_of_notMem,h.za]

theorem k_value (h : NoFundedData v x y z p q a) (i : Agent) :
    value v i (nfK z a) = v i z + v i a := value_physical_pair v i h.za

theorem c_floor (h : NoFundedData v x y z p q a) :
    v 2 y ≤ value v 2 (nfK z a) := by
  have gap : v 2 y - v 2 z < v 2 a := h.small
  rw [h.k_value]
  linarith

theorem p_lt_k (h : NoFundedData v x y z p q a) :
    value v 3 ({p,q} : Finset Good) < value v 3 (nfK z a) := by
  have gap : value v 3 ({p,q} : Finset Good) - v 3 z < v 3 a := h.weak
  rw [h.k_value]
  linarith

theorem d_floor (h : NoFundedData v x y z p q a) :
    v 3 z ≤ value v 3 (nfK z a) := h.native.paidD.le.trans h.p_lt_k.le

theorem p_sub_f (h : NoFundedData v x y z p q a) :
    ({p,q} : Finset Good) ⊆ nfF x y z a := by
  intro t ht
  apply Finset.mem_erase.mpr
  refine ⟨?_,h.native.topD.pair_subset ht⟩
  intro he
  exact (Finset.mem_sdiff.mp h.a_mem).2 (he ▸ ht)

theorem d_pair (h : NoFundedData v x y z p q a)
    {T : Finset Good} (sub : T ⊆ threeTails x y z) (two : T.card = 2) :
    value v 3 T ≤ value v 3 (nfK z a) :=
  (h.native.topD.value_maximal sub two).trans h.p_lt_k.le

theorem d_three (h : NoFundedData v x y z p q a)
    {T : Finset Good} (sub : T ⊆ nfF x y z a) (three : T.card = 3) :
    value v 3 T ≤ value v 3 (nfK z a) := by
  rw [h.k_value]
  apply (weak_D_no_funded_pure_three h.native.topD ?_ T sub three).le
  intro d hd hda
  exact h.unfunded d (Finset.mem_erase.mpr ⟨hda,hd⟩)

theorem d_outside_y (h : NoFundedData v x y z p q a)
    {t : Good} (ht : t ∈ higherOutside x y z p q) :
    v 3 y + v 3 t ≤ value v 3 (nfK z a) := by
  rw [h.k_value]
  exact add_le_add (h.native.ctx.favorites 3 y) (h.a_dmax t ht)

theorem a_k_heads (h : NoFundedData v x y z p q a) :
    ∀ t ∈ nfK z a, value v 0 ((nfK z a).erase t) ≤ v 0 x :=
  small_bundle_head_le_favorite v h.native.ctx.nonnegative 0 x
    (h.native.ctx.favorites 0) _ h.k_card.le

theorem b_k_heads (h : NoFundedData v x y z p q a) :
    ∀ t ∈ nfK z a, value v 1 ((nfK z a).erase t) ≤ v 1 y := by
  apply literal_small_packet_head_from_atom_caps h.native.ctx.nonnegative 1 _ _ h.k_card.le
    (h.native.ctx.nonnegative 1 y)
  intro t ht
  rcases Finset.mem_insert.mp ht with he | he
  · rw [he]; exact h.native.ctx.anchor_order
  · rw [Finset.mem_singleton.mp he]
    exact h.native.ctx.pure_ceiling a h.a_pure

theorem shared_three_heads (h : NoFundedData v x y z p q a)
    (i : Agent) (hi : i = 0 ∨ i = 1) {W : Finset Good}
    (sub : W ⊆ threeTails x y z) (wc : W.card = 3) :
    ∀ t ∈ W, value v i (W.erase t) ≤ v i x := by
  intro t ht
  apply (h.native.shared_pure i hi _ ((Finset.erase_subset _ _).trans sub) ?_).le
  rw [Finset.card_erase_of_mem ht,wc]

theorem c_three_heads (h : NoFundedData v x y z p q a)
    {W : Finset Good} (sub : W ⊆ threeTails x y z) (wc : W.card = 3) :
    ∀ t ∈ W, value v 2 (W.erase t) ≤ v 2 y := by
  intro t ht
  apply h.native.capC _ ((Finset.erase_subset _ _).trans sub)
  rw [Finset.card_erase_of_mem ht,wc]

theorem d_three_heads (h : NoFundedData v x y z p q a)
    {W : Finset Good} (sub : W ⊆ threeTails x y z) (wc : W.card = 3) :
    ∀ t ∈ W, value v 3 (W.erase t) ≤ value v 3 ({p,q} : Finset Good) := by
  intro t ht
  apply h.native.topD.value_maximal ((Finset.erase_subset _ _).trans sub)
  rw [Finset.card_erase_of_mem ht,wc]

theorem complete_cut (h : NoFundedData v x y z p q a)
    {U V : Finset Good} (stock : ScalarStock (nfF x y z a) U V) :
    Complete (![{x},U,insert y V,nfK z a] : Agent → Finset Good) := by
  have hy : y ∉ nfF x y z a := fun ht => (threeTails_avoids (h.f_sub ht)).2.1 rfl
  have lifted : ScalarStock (insert y (nfF x y z a)) U (insert y V) := by
    constructor
    · apply Finset.disjoint_left.mpr
      intro t ht hu
      rcases Finset.mem_insert.mp hu with he | he
      · exact hy (stock.left_subset (he ▸ ht))
      · exact Finset.disjoint_left.mp stock.disjoint ht he
    · rw [← stock.union_eq]
      ext t
      simp only [Finset.mem_union,Finset.mem_insert]
      tauto
  exact complete_padded_native_cut h.native.ctx.xy h.native.ctx.xz h.native.ctx.yz
    h.a_pure lifted

theorem complete_bare_y (h : NoFundedData v x y z p q a) :
    Complete (![{x},nfF x y z a,{y},nfK z a] : Agent → Finset Good) := by
  have stock : ScalarStock (nfF x y z a) (nfF x y z a) ∅ := ⟨by simp,by simp⟩
  simpa using h.complete_cut stock

end NoFundedData

/-- C cuts two actual packets while D retains K. B's y-dominance pays
K's exposed atoms from the option containing y. -/
theorem nf_scalar_choose
    {v : Valuation} {x y z p q a : Good}
    (h : NoFundedData v x y z p q a) (U V : Finset Good)
    (physical : Complete (![{x},U,V,nfK z a] : Agent → Finset Good))
    (aU : ∀ t ∈ U, value v 0 (U.erase t) ≤ v 0 x)
    (aV : ∀ t ∈ V, value v 0 (V.erase t) ≤ v 0 x)
    (scalar : ScalarIsEFX v 2 U V)
    (cU : v 2 y ≤ value v 2 U) (cV : v 2 y ≤ value v 2 V)
    (dU : ∀ t ∈ U, value v 3 (U.erase t) ≤ value v 3 (nfK z a))
    (dV : ∀ t ∈ V, value v 3 (V.erase t) ≤ value v 3 (nfK z a))
    (bV : v 1 y ≤ value v 1 V) : HasCompleteEFX v := by
  have permuted : Complete (![{x},nfK z a,V,U] : Agent → Finset Good) := by
    apply complete_permute_packets physical (Equiv.swap (1 : Agent) 3)
    intro i
    fin_cases i <;> rfl
  apply opposed_scalar_choice_complete h.native.ctx.nonnegative U V (nfK z a)
    permuted aU aV h.a_k_heads scalar
    (fun t ht => (small_bundle_head_le_favorite v h.native.ctx.nonnegative 2 y
      (h.native.ctx.favorites 2) _ h.k_card.le t ht).trans cU)
    (fun t ht => (small_bundle_head_le_favorite v h.native.ctx.nonnegative 2 y
      (h.native.ctx.favorites 2) _ h.k_card.le t ht).trans cV) dU dV
  intro t ht
  exact (h.b_k_heads t ht).trans (bV.trans (le_max_right _ _))

/-- A physical pure triple, in any row, with original favorite floors
and an actual D receipt paying P. This verifies every deletion directly. -/
theorem nf_finish_pure_three
    {v : Valuation} {x y z p q : Good}
    (h : HigherCapNative v x y z p q)
    (X : Agent → Finset Good) (physical : Complete X) (wide : Agent)
    (small : ∀ j, j ≠ wide → (X j).card ≤ 2)
    (floors : ∀ i, v i (threeAnchors x y z i) ≤ value v i (X i))
    (sub : X wide ⊆ threeTails x y z) (three : (X wide).card = 3)
    (dPaid : value v 3 ({p,q} : Finset Good) ≤ value v 3 (X 3)) :
    HasCompleteEFX v := by
  apply higher_cap_finish_one_wide h.ctx X physical wide small floors
  intro i hi t ht
  have hs : (X wide).erase t ⊆ threeTails x y z :=
    (Finset.erase_subset _ _).trans sub
  have hc : ((X wide).erase t).card = 2 := by
    rw [Finset.card_erase_of_mem ht,three]
  fin_cases i
  · exact (h.shared_pure 0 (Or.inl rfl) _ hs hc).le.trans (floors 0)
  · exact (h.shared_pure 1 (Or.inr rfl) _ hs hc).le.trans (floors 1)
  · exact (h.capC _ hs hc).trans (floors 2)
  · exact (h.topD.value_maximal hs hc).trans dPaid

end Pro211HigherCap
