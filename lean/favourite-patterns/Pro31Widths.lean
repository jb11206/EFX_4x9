import EFXFourThird.Core

/-!
Exact physical width reductions for the pinned third-method 3+1 route.
Source checkpoint: UNCHECKED in Lean 4.36.0 / pinned Mathlib.
No proof placeholder or additional theorem parameter is used.
-/
namespace Pro31ThreeAgainstOne
open EFXThirdMethod.Foundation EFXFourThird
set_option maxHeartbeats 8000000
set_option maxRecDepth 3000

private theorem width_value_mono (v : Valuation) (hn : Nonnegative v)
    (i : Agent) {S T : Finset Good} (h : S ⊆ T) :
    value v i S ≤ value v i T := by
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun g _ _ => hn i g)

private theorem width_complete_disjoint {X : Agent → Finset Good}
    (h : Complete X) {i j : Agent} (hij : i ≠ j) : Disjoint (X i) (X j) := by
  apply Finset.disjoint_left.mpr
  intro g hi hj
  obtain ⟨k, _, hk⟩ := h g
  exact hij ((hk i hi).trans (hk j hj).symm)

/-- Move one actual atom from c to b, keeping all other custody fixed. -/
def widthMove (X : Agent → Finset Good) (b c : Agent) (t : Good) :
    Agent → Finset Good :=
  fun i => if i = b then insert t (X b) else if i = c then (X c).erase t else X i

theorem width_move_complete {X : Agent → Finset Good} (hc : Complete X)
    {b c : Agent} (hbc : b ≠ c) {t : Good} (ht : t ∈ X c) :
    Complete (widthMove X b c t) := by
  classical
  have htelse : ∀ i, i ≠ c → t ∉ X i := by
    intro i hic hi
    exact Finset.disjoint_left.mp (width_complete_disjoint hc hic) hi ht
  intro g
  by_cases hgt : g = t
  · subst g
    refine ⟨b, by simp [widthMove], ?_⟩
    intro i hi
    by_cases hib : i = b
    · exact hib
    by_cases hic : i = c
    · simp [widthMove, hic, Ne.symm hbc] at hi
    · exact False.elim (htelse i hic (by simpa [widthMove, hib, hic] using hi))
  · have hm : ∀ i, g ∈ widthMove X b c t i ↔ g ∈ X i := by
      intro i
      by_cases hib : i = b
      · subst i; simp [widthMove, hgt]
      by_cases hic : i = c
      · subst i; simp [widthMove, hib, hgt]
      · simp [widthMove, hib, hic]
    obtain ⟨i, hi, hu⟩ := hc g
    exact ⟨i, (hm i).mpr hi, fun j hj => hu j ((hm j).mp hj)⟩

private theorem width_move_receipt {v : Valuation} (hn : Nonnegative v)
    (X : Agent → Finset Good) (b c : Agent) (t : Good)
    {i : Agent} (hic : i ≠ c) :
    value v i (X i) ≤ value v i (widthMove X b c t i) := by
  by_cases hib : i = b
  · subst i
    simpa [widthMove] using
      width_value_mono v hn b (Finset.subset_insert t (X b))
  · simp [widthMove, hib, hic]

/-- The donor's obligations are tested against its reduced receipt.
All new obligations are actual physical deletion heads of the enlarged packet. -/
theorem width_move_literalEFX {v : Valuation} (hn : Nonnegative v)
    {X : Agent → Finset Good} (he : LiteralEFX v X)
    {b c : Agent} (hbc : b ≠ c) (t : Good)
    (hnew : ∀ i g, g ∈ insert t (X b) →
      value v i ((insert t (X b)).erase g) ≤ value v i (widthMove X b c t i))
    (hkeep : ∀ j, j ≠ b → j ≠ c → ∀ g ∈ X j,
      value v c ((X j).erase g) ≤ value v c ((X c).erase t)) :
    LiteralEFX v (widthMove X b c t) := by
  intro i j g hg
  by_cases hjb : j = b
  · subst j
    simpa [widthMove] using hnew i g (by simpa [widthMove] using hg)
  by_cases hic : i = c
  · subst i
    by_cases hjc : j = c
    · subst j
      exact value_erase_le v hn c (widthMove X b c t c) g hg
    · have hm : g ∈ X j := by simpa [widthMove, hjb, hjc] using hg
      simpa [widthMove, hjb, hjc, hbc.symm] using hkeep j hjb hjc g hm
  · have hown := width_move_receipt hn X b c t hic
    by_cases hjc : j = c
    · subst j
      have hgerase : g ∈ (X c).erase t := by simpa [widthMove, hbc.symm] using hg
      have hgold : g ∈ X c := Finset.mem_of_mem_erase hgerase
      have hs : ((X c).erase t).erase g ⊆ (X c).erase g := by
        intro a ha
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ha).1,
          Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha)⟩
      have hh := (width_value_mono v hn i hs).trans ((he i c g hgold).trans hown)
      simpa [widthMove, hbc.symm] using hh
    · have hm : g ∈ X j := by simpa [widthMove, hjb, hjc] using hg
      simpa [widthMove, hjb, hjc] using (he i j g hm).trans hown

private theorem width_complete_relabel {X : Agent → Finset Good}
    (hc : Complete X) (e : Agent → Agent) (he : Function.Bijective e) :
    Complete (fun i => X (e i)) := by
  intro g
  obtain ⟨j, hj, hu⟩ := hc g
  obtain ⟨i, hi⟩ := he.2 j
  refine ⟨i, by simpa [hi] using hj, ?_⟩
  intro k hk
  apply he.1
  exact (hu (e k) hk).trans hi.symm

private theorem width_efx_one_large {v : Valuation} (hn : Nonnegative v)
    (p : Agent → Good) (hf : ∀ i, Favorite v i (p i))
    (X : Agent → Finset Good) (c : Agent)
    (hfloor : ∀ i, v i (p i) ≤ value v i (X i))
    (hsmall : ∀ j, j ≠ c → (X j).card ≤ 2)
    (hlarge : ∀ i, i ≠ c → ∀ g ∈ X c,
      value v i ((X c).erase g) ≤ value v i (X i)) : LiteralEFX v X := by
  intro i j g hg
  by_cases hij : i = j
  · subst j
    exact value_erase_le v hn i (X i) g hg
  by_cases hjc : j = c
  · subst j
    exact hlarge i hij g hg
  · exact (small_bundle_head_le_favorite v hn i (p i) (hf i)
      (X j) (hsmall j hjc) g hg).trans (hfloor i)

/-- A normalized bare-minority witness. Both native heads are attained
physical deletions. The pointwise price equalities specify the sole lift. -/
structure WidthWitness (v w : Valuation) (x y : Good)
    (Y P Q : Finset Good) : Prop where
  nonnegative : Nonnegative v
  favorite : ∀ i, Favorite v i ((![x,x,x,y] : Agent → Good) i)
  majority : ∀ i, i ≠ 3 → ∀ g, w i g = v i g
  other : ∀ g, g ≠ x → w 3 g = v 3 g
  raised : w 3 x = v 3 y
  complete : Complete (![Y,P,Q,({x} : Finset Good)] : Agent → Finset Good)
  efx : LiteralEFX w (![Y,P,Q,({x} : Finset Good)] : Agent → Finset Good)
  y_mem : y ∈ Y
  y_card : Y.card = 2
  y_native : v 0 x ≤ value v 0 Y
  p_deficient : value v 1 P < v 1 x
  nativeHeadA : ∃ g ∈ Q, v 0 x < value v 0 (Q.erase g)
  nativeHeadC : ∃ g ∈ Q, v 2 x < value v 2 (Q.erase g)

namespace WidthWitness
variable {v w : Valuation} {x y : Good} {Y P Q : Finset Good}

theorem nonnegative_modified (h : WidthWitness v w x y Y P Q) : Nonnegative w := by
  intro i g
  by_cases hi : i = 3
  · subst i
    by_cases hg : g = x
    · subst g; rw [h.raised]; exact h.nonnegative 3 y
    · rw [h.other g hg]; exact h.nonnegative 3 g
  · rw [h.majority i hi g]; exact h.nonnegative i g

theorem favorite_modified (h : WidthWitness v w x y Y P Q) :
    ∀ i, Favorite w i x := by
  intro i g
  by_cases hi : i = 3
  · subst i
    by_cases hg : g = x
    · subst g; exact le_rfl
    · rw [h.other g hg, h.raised]
      exact h.favorite 3 g
  · rw [h.majority i hi g, h.majority i hi x]
    have hf := h.favorite i g
    fin_cases i <;> simp_all

theorem value_majority (h : WidthWitness v w x y Y P Q)
    (i : Agent) (hi : i ≠ 3) (S : Finset Good) : value w i S = value v i S := by
  apply Finset.sum_congr rfl
  intro g _
  exact h.majority i hi g

theorem value_other (h : WidthWitness v w x y Y P Q)
    (S : Finset Good) (hx : x ∉ S) : value w 3 S = value v 3 S := by
  apply Finset.sum_congr rfl
  intro g hg
  exact h.other g (fun he => hx (he ▸ hg))

theorem disjoint_YP (h : WidthWitness v w x y Y P Q) : Disjoint Y P :=
  width_complete_disjoint h.complete (by decide : (0 : Agent) ≠ 1)

theorem disjoint_YQ (h : WidthWitness v w x y Y P Q) : Disjoint Y Q :=
  width_complete_disjoint h.complete (by decide : (0 : Agent) ≠ 2)

theorem disjoint_PQ (h : WidthWitness v w x y Y P Q) : Disjoint P Q :=
  width_complete_disjoint h.complete (by decide : (1 : Agent) ≠ 2)

theorem x_not_Y (h : WidthWitness v w x y Y P Q) : x ∉ Y := by
  have hd : Disjoint Y ({x} : Finset Good) :=
    width_complete_disjoint h.complete (by decide : (0 : Agent) ≠ 3)
  simpa using hd

theorem x_not_P (h : WidthWitness v w x y Y P Q) : x ∉ P := by
  have hd : Disjoint P ({x} : Finset Good) :=
    width_complete_disjoint h.complete (by decide : (1 : Agent) ≠ 3)
  simpa using hd

theorem x_not_Q (h : WidthWitness v w x y Y P Q) : x ∉ Q := by
  have hd : Disjoint Q ({x} : Finset Good) :=
    width_complete_disjoint h.complete (by decide : (2 : Agent) ≠ 3)
  simpa using hd

theorem head_Q (h : WidthWitness v w x y Y P Q) (i : Agent) (g : Good)
    (hg : g ∈ Q) :
    value v i (Q.erase g) ≤
      ((![value v 0 Y,value v 1 P,value v 2 Q,v 3 y] : Agent → ℝ) i) := by
  have hh := h.efx i 2 g hg
  fin_cases i
  · change value w 0 (Q.erase g) ≤ value w 0 Y at hh
    change value v 0 (Q.erase g) ≤ value v 0 Y
    simpa only [h.value_majority 0 (by decide)] using hh
  · change value w 1 (Q.erase g) ≤ value w 1 P at hh
    change value v 1 (Q.erase g) ≤ value v 1 P
    simpa only [h.value_majority 1 (by decide)] using hh
  · change value w 2 (Q.erase g) ≤ value w 2 Q at hh
    change value v 2 (Q.erase g) ≤ value v 2 Q
    simpa only [h.value_majority 2 (by decide)] using hh
  · have hx : x ∉ Q.erase g := fun he => h.x_not_Q (Finset.mem_of_mem_erase he)
    change value w 3 (Q.erase g) ≤ value w 3 ({x} : Finset Good) at hh
    change value v 3 (Q.erase g) ≤ v 3 y
    rw [h.value_other (Q.erase g) hx] at hh
    simpa [value, h.raised] using hh

theorem y_floor (h : WidthWitness v w x y Y P Q) : v 3 y ≤ value v 3 Y := by
  simpa [value] using width_value_mono v h.nonnegative 3
    (Finset.singleton_subset_iff.mpr h.y_mem)
end WidthWitness

private theorem width_max_head {v : Valuation} {i : Agent} {Q : Finset Good}
    {t : Good} (ht : t ∈ Q) (hmin : ∀ a ∈ Q, v i t ≤ v i a) :
    ∀ g ∈ Q, value v i (Q.erase g) ≤ value v i (Q.erase t) := by
  intro g hg
  have he1 := value_erase v i t Q ht
  have he2 := value_erase v i g Q hg
  have hm := hmin g hg
  linarith

private theorem width_native_max {v w : Valuation} {x y : Good}
    {Y P Q : Finset Good} (h : WidthWitness v w x y Y P Q)
    {t : Good} (ht : t ∈ Q) (hmin : ∀ a ∈ Q, v 2 t ≤ v 2 a) :
    v 2 x < value v 2 (Q.erase t) := by
  obtain ⟨g, hg, hp⟩ := h.nativeHeadC
  exact hp.trans_le (width_max_head ht hmin g hg)

private theorem width_keep_donor {v w : Valuation} {x y : Good}
    {Y P Q : Finset Good} (h : WidthWitness v w x y Y P Q)
    {t : Good} (hnative : v 2 x ≤ value v 2 (Q.erase t)) :
    ∀ j : Agent, j ≠ 1 → j ≠ 2 →
      ∀ g ∈ (![Y,P,Q,({x} : Finset Good)] : Agent → Finset Good) j,
        value w 2 (((![Y,P,Q,({x} : Finset Good)] : Agent → Finset Good) j).erase g) ≤
          value w 2 (Q.erase t) := by
  intro j hj1 hj2 g hg
  have hp : w 2 x ≤ value w 2 (Q.erase t) := by
    rw [h.majority 2 (by decide) x, h.value_majority 2 (by decide)]
    exact hnative
  apply (small_bundle_head_le_favorite w h.nonnegative_modified 2 x
    (h.favorite_modified 2) _ ?_ g hg).trans hp
  fin_cases j <;> simp_all [h.y_card]

/-- The 5/1 witness becomes 4/2 at the identical modified prices. -/
theorem width_five_one_transfer {v w : Valuation} {x y : Good}
    {Y P Q : Finset Good} (h : WidthWitness v w x y Y P Q)
    (hP : P.card = 1) (hQ : Q.card = 5) :
    ∃ t ∈ Q,
      (insert t P).card = 2 ∧ (Q.erase t).card = 4 ∧
      Complete (![Y,insert t P,Q.erase t,({x} : Finset Good)] : Agent → Finset Good) ∧
      LiteralEFX w (![Y,insert t P,Q.erase t,({x} : Finset Good)] : Agent → Finset Good) := by
  classical
  have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image Q (v 2) hne
  have htP : t ∉ P := fun hp => Finset.disjoint_left.mp h.disjoint_PQ hp ht
  have hnative := width_native_max h ht hmin
  let X : Agent → Finset Good := ![Y,P,Q,{x}]
  have heq : widthMove X 1 2 t = ![Y,insert t P,Q.erase t,({x} : Finset Good)] := by
    funext i; fin_cases i <;> simp [widthMove, X]
  have hc : Complete (widthMove X 1 2 t) :=
    width_move_complete h.complete (by decide : (1 : Agent) ≠ 2) ht
  have hnew : ∀ i g, g ∈ insert t P →
      value w i ((insert t P).erase g) ≤ value w i (widthMove X 1 2 t i) := by
    intro i g hg
    by_cases hi : i = 1
    · subst i
      simpa [widthMove, X] using
        value_erase_le w h.nonnegative_modified 1 (insert t P) g hg
    have hfloor : w i x ≤ value w i (widthMove X 1 2 t i) := by
      fin_cases i
      · simpa [widthMove, X, h.majority 0 (by decide) x,
          h.value_majority 0 (by decide)] using h.y_native
      · exact False.elim (hi rfl)
      · simpa [widthMove, X, h.majority 2 (by decide) x,
          h.value_majority 2 (by decide)] using hnative.le
      · simp [widthMove, X, value]
    exact (small_bundle_head_le_favorite w h.nonnegative_modified i x
      (h.favorite_modified i) (insert t P) (by simp [htP, hP]) g hg).trans hfloor
  have he : LiteralEFX w (widthMove X 1 2 t) :=
    width_move_literalEFX h.nonnegative_modified h.efx
      (by decide : (1 : Agent) ≠ 2) t hnew (width_keep_donor h hnative.le)
  refine ⟨t,ht,by simp [htP,hP],by simp [Finset.card_erase_of_mem ht,hQ],?_,?_⟩
  · rwa [heq] at hc
  · rwa [heq] at he

theorem width_vector_relabel {X : Agent → Finset Good}
    (hc : Complete X) {a b c d : Agent}
    (he : Function.Bijective (![a,b,c,d] : Agent → Agent)) :
    Complete (![X a,X b,X c,X d] : Agent → Finset Good) := by
  have hh := width_complete_relabel hc (![a,b,c,d] : Agent → Agent) he
  have hfun : (fun i => X ((![a,b,c,d] : Agent → Agent) i)) =
      (![X a,X b,X c,X d] : Agent → Finset Good) := by
    funext i
    fin_cases i <;> rfl
  rwa [hfun] at hh

/-- Transfer the actual refunded atom, then permute custody. -/
theorem width_recut_partitions {Y P Q : Finset Good} {x t r : Good}
    (hc : Complete (![Y,P,Q,({x} : Finset Good)] : Agent → Finset Good))
    (ht : t ∈ Q) (hr : r ∈ insert t P) :
    Complete (![(insert t P).erase r,({x,r} : Finset Good),Q.erase t,Y] :
      Agent → Finset Good) ∧
    Complete (![Y,({x,r} : Finset Good),Q.erase t,(insert t P).erase r] :
      Agent → Finset Good) ∧
    Complete (![Q.erase t,({x,r} : Finset Good),(insert t P).erase r,Y] :
      Agent → Finset Good) := by
  have hc1 := width_move_complete hc (by decide : (1 : Agent) ≠ 2) ht
  have he1 : widthMove (![Y,P,Q,({x} : Finset Good)] : Agent → Finset Good) 1 2 t =
      (![Y,insert t P,Q.erase t,({x} : Finset Good)] : Agent → Finset Good) := by
    funext i; fin_cases i <;> simp [widthMove]
  rw [he1] at hc1
  have hc2 := width_move_complete hc1 (by decide : (3 : Agent) ≠ 1) hr
  have he2 : widthMove (![Y,insert t P,Q.erase t,({x} : Finset Good)] :
      Agent → Finset Good) 3 1 r =
      (![Y,(insert t P).erase r,Q.erase t,({x,r} : Finset Good)] :
        Agent → Finset Good) := by
    funext i
    fin_cases i <;> simp [widthMove, Finset.pair_comm]
  rw [he2] at hc2
  exact ⟨width_vector_relabel hc2
      (by decide : Function.Bijective (![1,3,2,0] : Agent → Agent)),
    width_vector_relabel hc2
      (by decide : Function.Bijective (![0,3,2,1] : Agent → Agent)),
    width_vector_relabel hc2
      (by decide : Function.Bijective (![2,3,1,0] : Agent → Agent))⟩

private theorem width_small_head_Q {v w : Valuation} {x y : Good}
    {Y P Q K : Finset Good} (h : WidthWitness v w x y Y P Q)
    (hK : K ⊆ Q) (i : Agent) (g : Good) (hg : g ∈ K) :
    value v i (K.erase g) ≤
      ((![value v 0 Y,value v 1 P,value v 2 Q,v 3 y] : Agent → ℝ) i) := by
  have hs : K.erase g ⊆ Q.erase g := by
    intro a ha
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ha).1,
      hK (Finset.mem_of_mem_erase ha)⟩
  exact (width_value_mono v h.nonnegative i hs).trans (h.head_Q i g (hK hg))

private theorem width_pair_floor {v : Valuation} (hn : Nonnegative v)
    (i : Agent) (x r : Good) : v i x ≤ value v i ({x,r} : Finset Good) := by
  simpa [value] using width_value_mono v hn i
    (show ({x} : Finset Good) ⊆ {x,r} by intro a ha; simp_all)

private theorem width_recut_A {v w : Valuation} {x y : Good}
    {Y P Q : Finset Good} (h : WidthWitness v w x y Y P Q)
    (hP : P.card = 2) {t r : Good} (ht : t ∈ Q) (hr : r ∈ insert t P)
    (hnative : v 2 x ≤ value v 2 (Q.erase t))
    (hdebt : value v 0 Y < value v 0 ((insert t P).erase r)) :
    HasCompleteEFX v := by
  have htP : t ∉ P := fun hp => Finset.disjoint_left.mp h.disjoint_PQ hp ht
  have hF : ((insert t P).erase r).card = 2 := by
    rw [Finset.card_erase_of_mem hr, Finset.card_insert_of_notMem htP, hP]
  have hc := (width_recut_partitions h.complete ht hr).1
  refine ⟨![(insert t P).erase r,({x,r} : Finset Good),Q.erase t,Y],hc,?_⟩
  apply width_efx_one_large h.nonnegative ![x,x,x,y] h.favorite _ 2
  · intro i
    fin_cases i
    · exact h.y_native.trans hdebt.le
    · exact width_pair_floor h.nonnegative 1 x r
    · exact hnative
    · exact h.y_floor
  · intro j hj
    fin_cases j
    · exact hF.le
    · exact Finset.card_le_two
    · exact False.elim (hj rfl)
    · exact h.y_card.le
  · intro i hi g hg
    have hh := width_small_head_Q h (Finset.erase_subset t Q) i g hg
    fin_cases i
    · exact hh.trans hdebt.le
    · exact hh.trans (h.p_deficient.le.trans (width_pair_floor h.nonnegative 1 x r))
    · exact False.elim (hi rfl)
    · exact hh.trans h.y_floor

private theorem width_recut_D {v w : Valuation} {x y : Good}
    {Y P Q : Finset Good} (h : WidthWitness v w x y Y P Q)
    (hP : P.card = 2) {t r : Good} (ht : t ∈ Q) (hr : r ∈ insert t P)
    (hnative : v 2 x ≤ value v 2 (Q.erase t))
    (hdebt : v 3 y < value v 3 ((insert t P).erase r)) :
    HasCompleteEFX v := by
  have htP : t ∉ P := fun hp => Finset.disjoint_left.mp h.disjoint_PQ hp ht
  have hF : ((insert t P).erase r).card = 2 := by
    rw [Finset.card_erase_of_mem hr, Finset.card_insert_of_notMem htP, hP]
  have hc := (width_recut_partitions h.complete ht hr).2.1
  refine ⟨![Y,({x,r} : Finset Good),Q.erase t,(insert t P).erase r],hc,?_⟩
  apply width_efx_one_large h.nonnegative ![x,x,x,y] h.favorite _ 2
  · intro i
    fin_cases i
    · exact h.y_native
    · exact width_pair_floor h.nonnegative 1 x r
    · exact hnative
    · exact hdebt.le
  · intro j hj
    fin_cases j
    · exact h.y_card.le
    · exact Finset.card_le_two
    · exact False.elim (hj rfl)
    · exact hF.le
  · intro i hi g hg
    have hh := width_small_head_Q h (Finset.erase_subset t Q) i g hg
    fin_cases i
    · exact hh
    · exact hh.trans (h.p_deficient.le.trans (width_pair_floor h.nonnegative 1 x r))
    · exact False.elim (hi rfl)
    · exact hh.trans hdebt.le

private theorem width_recut_C {v w : Valuation} {x y : Good}
    {Y P Q : Finset Good} (h : WidthWitness v w x y Y P Q)
    (hP : P.card = 2) {t r : Good} (ht : t ∈ Q) (hr : r ∈ insert t P)
    (hA : v 0 x ≤ value v 0 (Q.erase t))
    (hC : v 2 x ≤ value v 2 ((insert t P).erase r))
    (hQheads : ∀ g ∈ Q.erase t,
      value v 2 ((Q.erase t).erase g) ≤ value v 2 ((insert t P).erase r)) :
    HasCompleteEFX v := by
  have htP : t ∉ P := fun hp => Finset.disjoint_left.mp h.disjoint_PQ hp ht
  have hF : ((insert t P).erase r).card = 2 := by
    rw [Finset.card_erase_of_mem hr, Finset.card_insert_of_notMem htP, hP]
  have hc := (width_recut_partitions h.complete ht hr).2.2
  refine ⟨![Q.erase t,({x,r} : Finset Good),(insert t P).erase r,Y],hc,?_⟩
  apply width_efx_one_large h.nonnegative ![x,x,x,y] h.favorite _ 0
  · intro i
    fin_cases i
    · exact hA
    · exact width_pair_floor h.nonnegative 1 x r
    · exact hC
    · exact h.y_floor
  · intro j hj
    fin_cases j
    · exact False.elim (hj rfl)
    · exact Finset.card_le_two
    · exact hF.le
    · exact h.y_card.le
  · intro i hi g hg
    have hh := width_small_head_Q h (Finset.erase_subset t Q) i g hg
    fin_cases i
    · exact False.elim (hi rfl)
    · exact hh.trans (h.p_deficient.le.trans (width_pair_floor h.nonnegative 1 x r))
    · exact hQheads g hg
    · exact hh.trans h.y_floor

/-- Changing the donated C-cheapest source atom to another source atom
does not decrease the C-value of the actual violating pair.  The refunded
atom is retained as a physical witness. -/
private theorem width_replace_donation {v w : Valuation} {x y : Good}
    {Y P Q : Finset Good} (h : WidthWitness v w x y Y P Q)
    {t t' r : Good} (ht : t ∈ Q) (ht' : t' ∈ Q)
    (hr : r ∈ insert t P) (hmin : v 2 t ≤ v 2 t') :
    ∃ r' ∈ insert t' P,
      value v 2 ((insert t P).erase r) ≤ value v 2 ((insert t' P).erase r') := by
  have htP : t ∉ P := fun hp => Finset.disjoint_left.mp h.disjoint_PQ hp ht
  have ht'P : t' ∉ P := fun hp => Finset.disjoint_left.mp h.disjoint_PQ hp ht'
  by_cases hrt : r = t
  · subst r
    exact ⟨t',Finset.mem_insert_self _ _,by simp [Finset.erase_insert,htP,ht'P]⟩
  · have hrP : r ∈ P := (Finset.mem_insert.mp hr).resolve_left hrt
    have ht'r : t' ≠ r := fun he => ht'P (he.symm ▸ hrP)
    refine ⟨r,Finset.mem_insert_of_mem hrP,?_⟩
    rw [Finset.erase_insert_of_ne (Ne.symm hrt), Finset.erase_insert_of_ne ht'r]
    rw [value_insert _ _ _ _ (fun he => htP (Finset.mem_of_mem_erase he)),
      value_insert _ _ _ _ (fun he => ht'P (Finset.mem_of_mem_erase he))]
    linarith

/-- Full exact 4/2 reduction: either a displayed physical recut completes
the original prices, or the same modified profile has a 3/3 witness. -/
theorem width_four_two_return_or_balanced {v w : Valuation} {x y : Good}
    {Y P Q : Finset Good} (h : WidthWitness v w x y Y P Q)
    (hP : P.card = 2) (hQ : Q.card = 4) :
    HasCompleteEFX v ∨
      ∃ t ∈ Q,
        (insert t P).card = 3 ∧ (Q.erase t).card = 3 ∧
        Complete (![Y,insert t P,Q.erase t,({x} : Finset Good)] : Agent → Finset Good) ∧
        LiteralEFX w (![Y,insert t P,Q.erase t,({x} : Finset Good)] : Agent → Finset Good) := by
  classical
  have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image Q (v 2) hne
  have htP : t ∉ P := fun hp => Finset.disjoint_left.mp h.disjoint_PQ hp ht
  have hnative := width_native_max h ht hmin
  let X : Agent → Finset Good := ![Y,P,Q,{x}]
  have heq : widthMove X 1 2 t = ![Y,insert t P,Q.erase t,({x} : Finset Good)] := by
    funext i; fin_cases i <;> simp [widthMove, X]
  by_cases hguard : ∀ i r, r ∈ insert t P →
      value w i ((insert t P).erase r) ≤ value w i (widthMove X 1 2 t i)
  · right
    have hc : Complete (widthMove X 1 2 t) :=
      width_move_complete h.complete (by decide : (1 : Agent) ≠ 2) ht
    have he : LiteralEFX w (widthMove X 1 2 t) :=
      width_move_literalEFX h.nonnegative_modified h.efx
        (by decide : (1 : Agent) ≠ 2) t hguard (width_keep_donor h hnative.le)
    refine ⟨t,ht,by simp [htP,hP],by simp [Finset.card_erase_of_mem ht,hQ],?_,?_⟩
    · rwa [heq] at hc
    · rwa [heq] at he
  · push_neg at hguard
    obtain ⟨i,r,hr,hdebt⟩ := hguard
    left
    fin_cases i
    · change value w 0 Y < value w 0 ((insert t P).erase r) at hdebt
      rw [h.value_majority 0 (by decide),h.value_majority 0 (by decide)] at hdebt
      exact width_recut_A h hP ht hr hnative.le hdebt
    · have hh := value_erase_le w h.nonnegative_modified 1 (insert t P) r hr
      exact False.elim ((not_lt_of_ge hh) (by simpa [widthMove,X] using hdebt))
    · change value w 2 (Q.erase t) < value w 2 ((insert t P).erase r) at hdebt
      rw [h.value_majority 2 (by decide),h.value_majority 2 (by decide)] at hdebt
      obtain ⟨t',ht',hmin'⟩ := Finset.exists_min_image Q (v 0) hne
      obtain ⟨a,ha,hAold⟩ := h.nativeHeadA
      have hA : v 0 x < value v 0 (Q.erase t') :=
        hAold.trans_le (width_max_head ht' hmin' a ha)
      obtain ⟨r',hr',hF⟩ := width_replace_donation h ht ht' hr (hmin t' ht')
      have hC : v 2 x < value v 2 ((insert t' P).erase r') :=
        hnative.trans (hdebt.trans_le hF)
      apply width_recut_C h hP ht' hr' hA.le hC.le
      intro g hg
      have hs : (Q.erase t').erase g ⊆ Q.erase g := by
        intro a ha
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ha).1,
          Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha)⟩
      exact (width_value_mono v h.nonnegative 2 hs).trans
        ((width_max_head ht hmin g (Finset.mem_of_mem_erase hg)).trans
          (hdebt.le.trans hF))
    · have hxR : x ∉ insert t P := by
        have hxt : x ≠ t := fun he => h.x_not_Q (he.symm ▸ ht)
        simp [hxt,h.x_not_P]
      have hxF : x ∉ (insert t P).erase r :=
        fun he => hxR (Finset.mem_of_mem_erase he)
      change value w 3 ({x} : Finset Good) <
        value w 3 ((insert t P).erase r) at hdebt
      rw [h.value_other _ hxF] at hdebt
      have hD : v 3 y < value v 3 ((insert t P).erase r) := by
        simpa [value,h.raised] using hdebt
      exact width_recut_D h hP ht hr hnative.le hD

end Pro31ThreeAgainstOne
