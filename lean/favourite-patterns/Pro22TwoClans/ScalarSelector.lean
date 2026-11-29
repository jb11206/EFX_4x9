import Pro22TwoClans.ScalarClanContext

/-!
# The original two-clan scalar selector

Cash is the observer's total value of the five physical low goods.
It is nonnegative and dominates every individual low.  Genuine low
peaks are ordered before the finite exact-four-used maximum is chosen.
The four-used seed exists by the proved same-route restoration theorem.

                                         
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

def scalarCash (v : Valuation) (B : Finset Good) (i : Agent) : ℝ :=
  value v i ((Finset.univ : Finset Good) \ B)

theorem scalarCash_nonnegative (v : Valuation) (hn : Nonnegative v) (B : Finset Good) :
    ∀ i, 0 ≤ scalarCash v B i := by
  intro i
  exact Finset.sum_nonneg (fun g _ => hn i g)

theorem scalarCash_dominates_low (v : Valuation) (hn : Nonnegative v) (B : Finset Good) :
    ∀ i q, q ∉ B → v i q ≤ scalarCash v B i := by
  intro i q hq
  exact Finset.single_le_sum (fun g _ => hn i g)
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ q,hq⟩)

theorem scalarCash_premium (v : Valuation) (hn : Nonnegative v) (B : Finset Good) :
    ∀ i c, c ∈ B → ∀ q, q ∉ B →
      coreShift v B (scalarCash v B) i q ≤ coreShift v B (scalarCash v B) i c := by
  intro i c hc q hq
  have hlow := scalarCash_dominates_low v hn B i q hq
  simp only [coreShift,if_neg hq,if_pos hc,add_zero]
  linarith [hn i c]

/-- All original-price and physical hypotheses needed by the scalar
repairs are obtained before inspecting the maximum's source topology. -/
theorem exists_scalar_clan_selector
    (v : Valuation) (hn : Nonnegative v) (native : Agent → Good)
    (x y a b : Good) (hxy : x ≠ y) (hab : a ≠ b)
    (ha : a ∈ pureGoods x y) (hb : b ∈ pureGoods x y)
    (hchoice : ∀ i, native i = x ∨ native i = y)
    (hcardX : ((Finset.univ : Finset Agent).filter (fun i => native i = x)).card = 2)
    (hcardY : ((Finset.univ : Finset Agent).filter (fun i => native i = y)).card = 2)
    (hstrict : ∀ i g, g ≠ native i → v i g < v i (native i))
    (hinter : ∀ U ∈ paidSupport v native (pureGoods x y),
      ∀ V ∈ paidSupport v native (pureGoods x y), ∃ g, g ∈ U ∧ g ∈ V) :
    ∃ z : Agent → ℝ,
      (∀ i g, g ∈ (Finset.univ : Finset Good) \ {x,y,a,b} → v i g ≤ z i) ∧
      ∃ priority : Equiv.Perm Agent, ∃ X,
        ScalarClanContext v native x y {x,y,a,b} z priority X := by
  classical
  let B : Finset Good := {x,y,a,b}
  let z := scalarCash v B
  let w := coreShift v B z
  let base : Agent → Good := ![x,y,a,b]
  have hax := (mem_pureGoods.mp ha).1
  have hay := (mem_pureGoods.mp ha).2
  have hbx := (mem_pureGoods.mp hb).1
  have hby := (mem_pureGoods.mp hb).2
  have hbase (i : Agent) : base i ∈ B := by fin_cases i <;> simp [base,B]
  have hinj : Function.Injective base := by
    intro i j he
    fin_cases i <;> fin_cases j <;>
      simp_all [base,hxy,hxy.symm,hab,hab.symm,hax,hax.symm,hay,hay.symm,
        hbx,hbx.symm,hby,hby.symm]
  have hcover : ∀ g ∈ B, ∃ i, base i = g := by
    intro g hg
    simp only [B,Finset.mem_insert,Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
  have hz : ∀ i, 0 ≤ z i := scalarCash_nonnegative v hn B
  have hw : Nonnegative w := by
    intro i g
    dsimp [w,coreShift]
    split <;> linarith [hn i g,hz i]
  have hpremium : ∀ i c, c ∈ B → ∀ q, q ∉ B → w i q ≤ w i c :=
    scalarCash_premium v hn B
  obtain ⟨priority,hpeak⟩ := exists_peak_first_priority w ((Finset.univ : Finset Good) \ B)
  obtain ⟨X,hmax⟩ := exists_scalar_lex_maximum w B priority
    (exists_exact_four_scalar_state w hw B hpremium base hbase hinj hcover)
  refine ⟨z,?_,priority,X,?_⟩
  · intro i g hg
    exact scalarCash_dominates_low v hn B i g (Finset.mem_sdiff.mp hg).2
  · exact {
      nonnegative := hn
      shift_nonnegative := hz
      distinct := hxy
      choice := hchoice
      fiber_x := hcardX
      fiber_y := hcardY
      strict := hstrict
      native_core := fun i => by
        rcases hchoice i with he | he <;> simp [B,he]
      x_core := by simp [B]
      y_core := by simp [B]
      pure_cores := ⟨a,by simp [B],b,by simp [B],hab,ha,hb⟩
      intersecting := hinter
      maximum := hmax
      premium := hpremium
      peak_first := hpeak }

end Pro22TwoClans
