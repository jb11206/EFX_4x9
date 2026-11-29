import Pro22TwoClans.ScalarClanContext
import Pro22TwoClans.ScalarThreeOneQuotes

/-!
# Original two-clan geometry at disjoint scalar sources

Both bare rows are genuine sinks here, so their physical strict natives
are their own bare cores.  The two strict source arcs then identify the
other two natives.  Actual paid pure pairs give the original-price caps
used by the pinned crossed and sole-veto recuts.

`NativePaidPair` uses a weak funding inequality in the pinned checkpoint;
therefore an actual disjoint paid pair excludes equality as well and
gives the strict caps proved below.

                                         
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo

structure DisjointScalarClanContext (v : Valuation) (native : Agent → Good) (x y : Good)
    (B : Finset Good) (z : Agent → ℝ) (priority : Equiv.Perm Agent)
    (base : Agent → Good) (low : Fin 5 → Good) (lower : Agent → ℝ)
    (X : Agent → Finset Good) : Prop where
  clans : ScalarClanContext v native x y B z priority X
  old : ScalarThreeOneContext (coreShift v B z) B base low lower X
  graph : ∀ i j, StrictWholeEnvy (coreShift v B z) X i j ↔
    (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2)

section

variable {v : Valuation} {native : Agent → Good} {x y : Good} {B : Finset Good}
  {z : Agent → ℝ} {priority : Equiv.Perm Agent} {base : Agent → Good} {low : Fin 5 → Good}
  {lower : Agent → ℝ} {X : Agent → Finset Good}
variable (h : DisjointScalarClanContext v native x y B z priority base low lower X)

include h

theorem DisjointScalarClanContext.raw_old_budget (i j : Agent)
    (hij : ¬ ((i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2))) :
    value v i (X j) ≤ value v i (X i) := by
  have hh : value (coreShift v B z) i (X j) ≤ value (coreShift v B z) i (X i) :=
    le_of_not_gt (fun he => hij ((h.graph i j).mp he))
  rw [coreShift_value v B z i (X j) (h.old.maximum.eligible.1.cores j),
    coreShift_value v B z i (X i) (h.old.maximum.eligible.1.cores i)] at hh
  linarith

theorem DisjointScalarClanContext.raw_arrow (i j : Agent)
    (hij : (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2)) :
    value v i (X i) < value v i (X j) := by
  have hh := (h.graph i j).mpr hij
  change value (coreShift v B z) i (X i) < value (coreShift v B z) i (X j) at hh
  rw [coreShift_value v B z i (X j) (h.old.maximum.eligible.1.cores j),
    coreShift_value v B z i (X i) (h.old.maximum.eligible.1.cores i)] at hh
  linarith

theorem DisjointScalarClanContext.native_sink (i : Agent) (hi : i = 2 ∨ i = 3) :
    native i = base i := by
  obtain ⟨j,hj⟩ := h.old.maximum.eligible.1.coreOwned (native i) (h.clans.native_core i)
  have hpay : v i (native i) ≤ value v i (X j) :=
    Finset.single_le_sum (fun g _ => h.clans.nonnegative i g) hj
  have hbud : value v i (X j) ≤ value v i (X i) := by
    apply h.raw_old_budget
    rcases hi with rfl | rfl <;> simp
  have hi0 : i ≠ 0 := by rcases hi with rfl | rfl <;> decide
  have hi1 : i ≠ 1 := by rcases hi with rfl | rfl <;> decide
  have hnative : v i (native i) ≤ v i (base i) := by
    simpa [h.old.bare_packet i hi0 hi1,value] using hpay.trans hbud
  by_contra hne
  exact (not_lt_of_ge hnative) (h.clans.strict i (base i) (fun h => hne h.symm))

theorem DisjointScalarClanContext.native_I : native 2 = base 2 := h.native_sink 2 (Or.inl rfl)

theorem DisjointScalarClanContext.native_J : native 3 = base 3 := h.native_sink 3 (Or.inr rfl)

theorem DisjointScalarClanContext.favorite_set : ({x,y} : Finset Good) = {base 2,base 3} := by
  have hf : base 2 = x ∨ base 2 = y := by simpa only [h.native_I] using h.clans.choice 2
  have hg : base 3 = x ∨ base 3 = y := by simpa only [h.native_J] using h.clans.choice 3
  have hfg : base 2 ≠ base 3 := h.old.inventory.core_ne 2 3 (by decide)
  rcases hf with hf | hf <;> rcases hg with hg | hg
  · exact False.elim (hfg (hf.trans hg.symm))
  · rw [← hf,← hg]
  · rw [← hg,← hf]
    ext g
    simp [or_comm]
  · exact False.elim (hfg (hf.trans hg.symm))

theorem DisjointScalarClanContext.native_choice_bare (i : Agent) :
    native i = base 2 ∨ native i = base 3 := by
  have hm : native i ∈ ({x,y} : Finset Good) := by
    rcases h.clans.choice i with he | he <;> simp [he]
  rw [h.favorite_set] at hm
  simpa using hm

theorem DisjointScalarClanContext.native_S : native 0 = base 3 := by
  rcases h.native_choice_bare 0 with he | he
  · have hF := h.raw_old_budget 0 2 (by simp)
    have hG := h.raw_arrow 0 3 (Or.inl ⟨rfl,rfl⟩)
    have hstrict := h.clans.strict 0 (base 3)
      (by rw [he]; exact h.old.inventory.core_ne 3 2 (by decide))
    rw [he] at hstrict
    simp only [h.old.bare_packet 2 (by decide) (by decide),
      h.old.bare_packet 3 (by decide) (by decide),value,Finset.sum_singleton] at hF hG
    exact False.elim (by linarith)
  · exact he

theorem DisjointScalarClanContext.native_T : native 1 = base 2 := by
  rcases h.native_choice_bare 1 with he | he
  · exact he
  · have hG := h.raw_old_budget 1 3 (by simp)
    have hF := h.raw_arrow 1 2 (Or.inr ⟨rfl,rfl⟩)
    have hstrict := h.clans.strict 1 (base 2)
      (by rw [he]; exact h.old.inventory.core_ne 2 3 (by decide))
    rw [he] at hstrict
    simp only [h.old.bare_packet 2 (by decide) (by decide),
      h.old.bare_packet 3 (by decide) (by decide),value,Finset.sum_singleton] at hF hG
    exact False.elim (by linarith)

theorem DisjointScalarClanContext.C_pure : base 0 ∈ pureGoods x y := by
  rw [pureGoods,h.favorite_set]
  simp [h.old.inventory.core_ne 0 2 (by decide),h.old.inventory.core_ne 0 3 (by decide)]

theorem DisjointScalarClanContext.D_pure : base 1 ∈ pureGoods x y := by
  rw [pureGoods,h.favorite_set]
  simp [h.old.inventory.core_ne 1 2 (by decide),h.old.inventory.core_ne 1 3 (by decide)]

theorem DisjointScalarClanContext.low_pure (a : Fin 5) : low a ∈ pureGoods x y := by
  rw [pureGoods,h.favorite_set]
  simp [(h.old.inventory.base_ne_low 2 a).symm,(h.old.inventory.base_ne_low 3 a).symm]

theorem DisjointScalarClanContext.paid_pair_of_shift_quote
    (i b : Agent) (a : Fin 5) (hb : base b ∈ pureGoods x y)
    (hq : coreShift v B z i (native i) ≤ price (coreShift v B z) base low i b {a}) :
    ({base b,low a} : Finset Good) ∈ paidSupport v native (pureGoods x y) := by
  apply mem_paidSupport.mpr
  refine ⟨i,?_,?_,?_⟩
  · intro g hg
    rcases Finset.mem_insert.mp hg with he | he
    · simpa only [he] using hb
    · have he := Finset.mem_singleton.mp he
      simpa only [he] using h.low_pure a
  · simp [h.old.inventory.base_ne_low b a]
  · have hh := hq
    simp [price,coreShift,h.clans.native_core i,h.old.inventory.core b,h.old.inventory.low a] at hh
    simp [value,h.old.inventory.base_ne_low b a]
    linarith

theorem DisjointScalarClanContext.paid_C_free
    (hc : value (coreShift v B z) 2 (X 2) < price (coreShift v B z) base low 2 0 {4}) :
    ({base 0,low 4} : Finset Good) ∈ paidSupport v native (pureGoods x y) := by
  apply h.paid_pair_of_shift_quote 2 0 4 h.C_pure
  simpa only [h.native_I,h.old.bare_packet 2 (by decide) (by decide),value,
    Finset.sum_singleton] using hc.le

theorem DisjointScalarClanContext.paid_D_free_at_J
    (hd : value (coreShift v B z) 3 (X 3) < price (coreShift v B z) base low 3 1 {4}) :
    ({base 1,low 4} : Finset Good) ∈ paidSupport v native (pureGoods x y) := by
  apply h.paid_pair_of_shift_quote 3 1 4 h.D_pure
  simpa only [h.native_J,h.old.bare_packet 3 (by decide) (by decide),value,
    Finset.sum_singleton] using hd.le

theorem DisjointScalarClanContext.core_low_pairs_disjoint
    (b c : Agent) (hbc : b ≠ c) (a d : Fin 5) (had : a ≠ d) :
    Disjoint ({base b,low a} : Finset Good) ({base c,low d} : Finset Good) := by
  apply Finset.disjoint_left.mpr
  intro g hg hg'
  simp only [Finset.mem_insert,Finset.mem_singleton] at hg hg'
  rcases hg with rfl | rfl <;> rcases hg' with he | he
  · exact h.old.inventory.core_ne b c hbc he
  · exact h.old.inventory.base_ne_low b d he
  · exact (h.old.inventory.base_ne_low c a).symm he
  · exact h.old.inventory.low_ne a d had he

/-- An actual paid pure core/free pair caps every disjoint physical
opposite-core/other-low pair at every original observer. -/
theorem DisjointScalarClanContext.opposite_pair_bound
    (b c : Agent) (hbc : b ≠ c) (hc : base c ∈ pureGoods x y)
    (hpaid : ({base b,low 4} : Finset Good) ∈ paidSupport v native (pureGoods x y))
    (i : Agent) (a : Fin 5) (ha : a ≠ 4) :
    price (coreShift v B z) base low i c {a} < coreShift v B z i (native i) := by
  by_contra! hq
  have hnew := h.paid_pair_of_shift_quote i c a hc hq
  obtain ⟨g,hg,hg'⟩ := h.clans.intersecting {base b,low 4} hpaid {base c,low a} hnew
  exact Finset.disjoint_left.mp (h.core_low_pairs_disjoint b c hbc 4 a ha.symm) hg hg'

theorem DisjointScalarClanContext.hardI_D_original_bound
    (hc : value (coreShift v B z) 2 (X 2) < price (coreShift v B z) base low 2 0 {4})
    (i : Agent) (a : Fin 5) (ha : a ≠ 4) :
    price (coreShift v B z) base low i 1 {a} < coreShift v B z i (native i) :=
  h.opposite_pair_bound 0 1 (by decide) h.D_pure (h.paid_C_free hc) i a ha

theorem DisjointScalarClanContext.hardI_D_original_T_bound
    (hc : value (coreShift v B z) 2 (X 2) < price (coreShift v B z) base low 2 0 {4}) :
    ∀ a ∈ ({0,1,2} : Finset (Fin 5)),
      price (coreShift v B z) base low 1 1 {a} ≤ coreShift v B z 1 (base 2) := by
  intro a ha
  have ha4 : a ≠ 4 := by fin_cases a <;> simp_all
  simpa only [h.native_T] using (h.hardI_D_original_bound hc 1 a ha4).le

theorem DisjointScalarClanContext.J_veto_C_original_bound
    (hd : value (coreShift v B z) 3 (X 3) < price (coreShift v B z) base low 3 1 {4})
    (i : Agent) (a : Fin 5) (ha : a ≠ 4) :
    price (coreShift v B z) base low i 0 {a} < coreShift v B z i (native i) :=
  h.opposite_pair_bound 1 0 (by decide) h.C_pure (h.paid_D_free_at_J hd) i a ha

theorem DisjointScalarClanContext.J_veto_plain_C_S_bound
    (hd : value (coreShift v B z) 3 (X 3) < price (coreShift v B z) base low 3 1 {4}) :
    price (coreShift v B z) base low 0 0 {3} ≤ coreShift v B z 0 (base 3) := by
  simpa only [h.native_S] using (h.J_veto_C_original_bound hd 0 3 (by decide)).le

end

end Pro22TwoClans
