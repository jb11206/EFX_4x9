import Pro22TwoClans.DisjointStarMultiCompleteAstra
import Pro22TwoClans.StarResidualInterfaceAstra
import Pro22TwoClans.SharedStarLargeCutter

/-! Exact current StarResidualCase interface. The only explicit parameter is
the genuinely separate disjoint star with a singleton native leaf market. -/

namespace Pro22TwoClans
open EFXThirdMethod.Foundation EFXFourThird

abbrev SmallDisjointNativeStarCase : Prop :=
  ∀ (v : Valuation) (x y r : Good), StrictContext v x y →
    DisjointNativeStar v x y r →
    (∀ j : Agent, j = 2 ∨ j = 3 →
      ¬ ∃ P, NativePaidPair v (twoClanAnchors x y) (pureGoods x y) j P) →
    (∀ a b, ¬ DominantMarks v x y a b) →
    ((starLeaves v x y r 0).card = 1 ∨ (starLeaves v x y r 1).card = 1) →
    HasCompleteEFX v

private theorem native_paid_leaf_from_hub_astra
    {v : Valuation} {x y r : Good} {i : Agent} {E : Finset Good}
    (hi : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i E)
    (hr : r ∈ E) :
    ∃ q ∈ starLeaves v x y r i, E = ({r,q} : Finset Good) := by
  have hec : (E.erase r).card = 1 := by rw [Finset.card_erase_of_mem hr,hi.2.1]
  obtain ⟨q,hq⟩ := Finset.card_eq_one.mp hec
  have hqe : q ∈ E.erase r := by rw [hq]; simp
  have heq := Finset.insert_erase hr
  rw [hq] at heq
  refine ⟨q,mem_starLeaves.mpr ⟨hi.1 (Finset.mem_of_mem_erase hqe),
    (Finset.mem_erase.mp hqe).1,?_⟩,heq.symm⟩
  rw [heq]
  exact hi

theorem star_residual_from_only_singleton_markets_astra
    (small : SmallDisjointNativeStarCase) : StarResidualCase := by
  intro v x y ctx _ _ hn _ _ hnd hboth _ _ hnoShared hnoOne hstar'
  obtain ⟨r,hstar⟩ := hstar'
  obtain ⟨E,hE⟩ := hn
  obtain ⟨i,hi⟩ := mem_paidSupport.mp hE
  have hm : ∃ F, NativePaidPair v (twoClanAnchors x y) (pureGoods x y) (clanMate i) F := by
    by_contra none
    apply hnoOne
    refine ⟨i,?_⟩
    intro j hji hj
    obtain ⟨F,hF⟩ := hj
    by_cases hp : twoClanAnchors x y i = twoClanAnchors x y j
    · have he : j = clanMate i := same_clan_mate ctx.distinct hji.symm hp
      exact none ⟨F,he ▸ hF⟩
    · exact opposite_clan_empty_of_not_both hboth hi j hp ⟨F,hF⟩
  obtain ⟨F,hF⟩ := hm
  let ρ := cutterOrder i
  let w : Valuation := fun j g => v (ρ j) g
  let a := twoClanAnchors x y i
  let b := twoClanAnchors x y (oppositeRow i)
  have hab : a ≠ b := oppositeRow_native ctx.distinct i
  have hwn : Nonnegative w := fun j g => ctx.nonnegative (ρ j) g
  have hnat (j : Agent) : twoClanAnchors x y (ρ j) = twoClanAnchors a b j :=
    congrFun (cutterOrder_native x y i) j
  have hwp : ∀ j, Favorite w j (twoClanAnchors a b j) := by
    intro j g
    change v (ρ j) g ≤ v (ρ j) (twoClanAnchors a b j)
    rw [← hnat j]
    exact ctx.favorite (ρ j) g
  have hsupport : paidSupport w (twoClanAnchors a b) (pureGoods a b) =
      paidSupport v (twoClanAnchors x y) (pureGoods x y) := cutterOrder_support v x y i
  have hE0 : NativePaidPair w (twoClanAnchors a b) (pureGoods a b) 0 E := by
    apply (cutterOrder_paid_iff v x y i 0 E).mpr
    simpa only [cutterOrder_zero] using hi
  have hF1 : NativePaidPair w (twoClanAnchors a b) (pureGoods a b) 1 F := by
    apply (cutterOrder_paid_iff v x y i 1 F).mpr
    simpa only [cutterOrder_one] using hF
  have hrE : r ∈ E := hstar E hE
  have hrF : r ∈ F := hstar F (mem_paidSupport.mpr ⟨clanMate i,hF⟩)
  have hY : ∀ j : Agent, j = 2 ∨ j = 3 →
      ¬ ∃ P, NativePaidPair w (twoClanAnchors a b) (pureGoods a b) j P := by
    intro j hj hP
    obtain ⟨P,hP⟩ := hP
    have hjb : twoClanAnchors a b j = b := by rcases hj with rfl | rfl <;> rfl
    have hij : twoClanAnchors x y i ≠ twoClanAnchors x y (ρ j) := by
      rw [hnat j,hjb]
      exact hab
    exact opposite_clan_empty_of_not_both hboth hi (ρ j) hij
      ⟨P,(cutterOrder_paid_iff v x y i j P).mp hP⟩
  obtain ⟨u,hu,_⟩ := native_paid_leaf_from_hub_astra hE0 hrE
  obtain ⟨t,ht,_⟩ := native_paid_leaf_from_hub_astra hF1 hrF
  have hs : Disjoint (starLeaves w a b r 0) (starLeaves w a b r 1) := by
    apply Finset.disjoint_left.mpr
    intro q hq0 hq1
    obtain ⟨hqL,hqr,hQ0⟩ := mem_starLeaves.mp hq0
    obtain ⟨_,_,hQ1⟩ := mem_starLeaves.mp hq1
    have hrL : r ∈ pureGoods x y := hi.1 hrE
    have hqL' : q ∈ pureGoods x y := by simpa only [a,b,cutterOrder_pure] using hqL
    have h0 := (cutterOrder_paid_iff v x y i 0 {r,q}).mp hQ0
    have h1 := (cutterOrder_paid_iff v x y i 1 {r,q}).mp hQ1
    apply hnoShared
    exact ⟨i,r,q,hrL,hqL',hqr.symm,by simpa only [cutterOrder_zero] using h0,
      by simpa only [cutterOrder_one] using h1,hstar⟩
  have dh : DisjointNativeStar w a b r := by
    refine ⟨hwn,hab,hwp,hE0.1 hrE,?_,?_,⟨u,hu⟩,⟨t,ht⟩,hs⟩
    · simpa only [hsupport] using hstar
    · intro j hj P hP hPc
      have hjb : twoClanAnchors a b j = b := by rcases hj with rfl | rfl <;> rfl
      simpa only [hjb] using unpaid_row_pure_pair_cap hwn hab j (hY j hj) P hP hPc
  have hctx' : StrictContext w a b := by
    refine ⟨hab,hwn,?_,?_⟩
    · intro j g hg
      have hh : g ≠ twoClanAnchors x y (ρ j) := by rw [hnat j]; exact hg
      have hp := ctx.strict (ρ j) g hh
      simpa only [w,hnat j] using hp
    · intro j P hg
      have hh : twoClanAnchors x y (ρ j) ∉ P := by rw [hnat j]; exact hg
      have hp := ctx.untied (ρ j) P hh
      simpa only [w,value,hnat j] using hp
  have hnd' : ∀ u t, ¬ DominantMarks w a b u t := by
    intro u t hdom
    have hu' : u ∈ pureGoods x y := by
      simpa only [a,b,cutterOrder_pure] using hdom.left_pure
    have ht' : t ∈ pureGoods x y := by
      simpa only [a,b,cutterOrder_pure] using hdom.right_pure
    have hM : (Finset.univ : Finset Good) \ {a,b,u,t} =
        (Finset.univ : Finset Good) \ {x,y,u,t} := by
      calc
        _ = pureGoods a b \ {u,t} := by ext g; simp [pureGoods,and_assoc]
        _ = pureGoods x y \ {u,t} := by simp only [a,b,cutterOrder_pure]
        _ = _ := by ext g; simp [pureGoods,and_assoc]
    apply hnd u t
    refine ⟨hu',ht',hdom.distinct,?_⟩
    intro j
    have hj := hdom.dominance (ρ.symm j)
    simpa only [w,value,hM,Equiv.apply_symm_apply] using hj
  apply unpermute_rows_complete_efx ρ
  by_cases hmulti : 2 ≤ (starLeaves w a b r 0).card ∧ 2 ≤ (starLeaves w a b r 1).card
  · rcases dh.complete_or_dominant_multi_astra hmulti.1 hmulti.2 with hdone | ⟨u,t,hu,ht,hut,hdom⟩
    · exact hdone
    · exact False.elim (hnd' u t ⟨hu,ht,hut,hdom⟩)
  · have h0 := Finset.card_pos.mpr dh.nonempty_zero
    have h1 := Finset.card_pos.mpr dh.nonempty_one
    exact small w a b r hctx' dh hY hnd' (by omega)

end Pro22TwoClans
